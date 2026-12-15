import IxCCAiur.Compression.CompressWrapPure
import IxCCAiur.Compression.FastLookup

/-!
# Additional indexed lookup and fused implementations for the compression verifiers

Provides equation theorems for helpers in `CompressWrapPure` and `StarkWire`:

1. `CompressWrapPure.optAffListLookup` via a skew-binary random-access list (`OptAffSkew`),
   matching `NodeSkew` in `FastLookup`.
2. `CompressWrapPure.pairInList` via a depth-10 (1024-bucket) radix-2 trie (`PairTrie`),
   extracting 5 low bits of each coordinate through `StarkWire.byteOf` (`UInt8.ofNat`) so
   arbitrary-precision `Nat` inputs lower via O(1) `klimbs_low_u8` and keep trie keys bounded.
3. `CompressWrapPure.natInList` via a depth-8 (256-bucket) radix-2 trie (`NatSetTrie`),
   keyed by `StarkWire.byteOf` so every trie step stays within `divmod_u8`.
4. `CompressWrapPure.bucketUpdate{1,2,3}pt` via lockstep `roFold{1,2,3}ptChecked`, checking list
   length agreement during the fold instead of pre-walking `px` and `pz*`.
5. `StarkWire.v6MerkleLeafHashChecked` via `v6MerkleLeafHashCheckedFused`, checking Goldilocks
   canonicity inside `takeU64WordsChecked` and using row/list tails as structural fuel instead of
   pre-walking `rows` with `rowsCheckCount`.
6. `CompressWrapPure.verifyBatchWithFloor` via `verifyBatchWithFloorFused`, fusing the per-circuit
   VK admission passes (`lookupsCountOk`, `circuitCallPullsOk`, `circuitRowWeights`,
   `assertNoForbiddenMemseg`, `systemRomWidths`, `assertUnsegmentedRomShardsOk`) into a single pass
   so `buildAffs`, `buildBoolFactsLite`, and `buildBoolFacts` execute at most once per circuit.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure

namespace CompressionFastLookupExtra

/-! ### Skew-binary random-access list for `OptAffList` -/

private theorem getD_app_left {α : Type} {l l' : List α} {i : Nat} {d : α} (h : i < l.length) :
    (l ++ l').getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

private theorem getD_app_right {α : Type} {l l' : List α} {i : Nat} {d : α} (h : l.length ≤ i) :
    (l ++ l').getD i d = l'.getD (i - l.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

inductive OptAffTree where
  | tip
  | node (v : OptAff) (l r : OptAffTree)

/-- Element `i` of a perfect tree of `w` elements in preorder (root, then the left subtree, then
the right subtree, each of `w / 2` elements). -/
@[circuit_noinline]
def OptAffTree.get : Nat → OptAffTree → Nat → OptAff
  | _, .tip, _ => .none
  | _, .node v _ _, 0 => v
  | w, .node _ l r, i + 1 =>
    let c := w / 2
    if i < c then OptAffTree.get c l i else OptAffTree.get c r (i - c)
termination_by structural _ t => t

inductive OptAffSkew where
  | nil
  | cons (w : Nat) (t : OptAffTree) (rest : OptAffSkew)

@[circuit_noinline]
def OptAffSkew.get : OptAffSkew → Nat → OptAff
  | .nil, _ => .none
  | .cons w t rest, i => if i < w then OptAffTree.get w t i else OptAffSkew.get rest (i - w)

/-- Merges the two leading trees under `x` when they have equal size, else starts a new
one-element tree; either way at most one tree node and one spine cell are allocated. -/
def OptAffSkew.push (x : OptAff) (s : OptAffSkew) : OptAffSkew :=
  match s with
  | .cons w1 t1 (.cons w2 t2 rest) =>
    if w1 == w2 then .cons (w1 + w2 + 1) (.node x t1 t2) rest
    else .cons 1 (.node x .tip .tip) s
  | _ => .cons 1 (.node x .tip .tip) s

@[circuit_noinline]
def OptAffSkew.ofList : OptAffList → OptAffSkew
  | .nil => .nil
  | .cons x xs => OptAffSkew.push x (OptAffSkew.ofList xs)

def OptAffTree.elems : OptAffTree → List OptAff
  | .tip => []
  | .node v l r => v :: (l.elems ++ r.elems)

def OptAffTree.Perfect : OptAffTree → Nat → Prop
  | .tip, w => w = 0
  | .node _ l r, w => ∃ c, w = c + c + 1 ∧ l.Perfect c ∧ r.Perfect c

theorem OptAffTree.length_elems : ∀ (t : OptAffTree) (w : Nat), t.Perfect w → t.elems.length = w
  | .tip, _, h => by simp_all [OptAffTree.Perfect, OptAffTree.elems]
  | .node _ l r, _, ⟨c, hw, hl, hr⟩ => by
    simp [OptAffTree.elems, l.length_elems c hl, r.length_elems c hr, hw]

theorem OptAffTree.get_eq : ∀ (t : OptAffTree) (w i : Nat), t.Perfect w → i < w →
    OptAffTree.get w t i = t.elems.getD i .none
  | .tip, _, _, h, hi => by simp [OptAffTree.Perfect] at h; omega
  | .node v _ _, _, 0, _, _ => by simp [OptAffTree.get, OptAffTree.elems]
  | .node _ l r, w, i + 1, ⟨c, hw, hl, hr⟩, hi => by
    have hc : w / 2 = c := by omega
    have hll := l.length_elems c hl
    simp only [OptAffTree.get, hc, OptAffTree.elems, List.getD_cons_succ]
    by_cases h : i < c
    · simp only [h, ↓reduceIte]
      rw [l.get_eq c i hl h, getD_app_left (by omega)]
    · simp only [h, ↓reduceIte]
      rw [r.get_eq c (i - c) hr (by omega), getD_app_right (by omega), hll]

def OptAffSkew.elems : OptAffSkew → List OptAff
  | .nil => []
  | .cons _ t rest => t.elems ++ rest.elems

def OptAffSkew.Wf : OptAffSkew → Prop
  | .nil => True
  | .cons w t rest => t.Perfect w ∧ rest.Wf

theorem OptAffSkew.get_eq : ∀ (s : OptAffSkew) (i : Nat), s.Wf → s.get i = s.elems.getD i .none
  | .nil, _, _ => by simp [OptAffSkew.get, OptAffSkew.elems]
  | .cons w t rest, i, ⟨ht, hr⟩ => by
    have hl := t.length_elems w ht
    simp only [OptAffSkew.get, OptAffSkew.elems]
    by_cases h : i < w
    · simp only [h, ↓reduceIte]
      rw [t.get_eq w i ht h, getD_app_left (by omega)]
    · simp only [h, ↓reduceIte]
      rw [rest.get_eq (i - w) hr, getD_app_right (by omega), hl]

theorem OptAffSkew.push_spec (x : OptAff) (s : OptAffSkew) (h : s.Wf) :
    (OptAffSkew.push x s).Wf ∧ (OptAffSkew.push x s).elems = x :: s.elems := by
  have leaf : (OptAffTree.node x .tip .tip).Perfect 1 := ⟨0, rfl, rfl, rfl⟩
  unfold OptAffSkew.push
  split
  · rename_i w1 t1 w2 t2 rest
    obtain ⟨h1, h2, hr⟩ := h
    by_cases he : w1 = w2
    · subst he
      simp only [beq_self_eq_true, ite_true]
      exact ⟨⟨⟨w1, rfl, h1, h2⟩, hr⟩, by simp [OptAffSkew.elems, OptAffTree.elems]⟩
    · have hb : (w1 == w2) = false := by simp [he]
      simp only [hb]
      exact ⟨⟨leaf, h1, h2, hr⟩, by simp [OptAffSkew.elems, OptAffTree.elems]⟩
  · exact ⟨⟨leaf, h⟩, by simp [OptAffSkew.elems, OptAffTree.elems]⟩

def OptAffSkew.model : OptAffList → List OptAff
  | .nil => []
  | .cons x xs => x :: OptAffSkew.model xs

theorem OptAffSkew.ofList_spec (xs : OptAffList) :
    (OptAffSkew.ofList xs).Wf ∧ (OptAffSkew.ofList xs).elems = OptAffSkew.model xs := by
  induction xs with
  | nil => exact ⟨trivial, rfl⟩
  | cons x xs ih =>
    have h := OptAffSkew.push_spec x _ ih.1
    exact ⟨h.1, by rw [OptAffSkew.ofList, h.2, ih.2]; rfl⟩

theorem OptAffSkew.get_ofList (xs : OptAffList) (i : Nat) :
    (OptAffSkew.ofList xs).get i = CompressWrapPure.optAffListLookup xs i := by
  rw [OptAffSkew.get_eq _ _ (OptAffSkew.ofList_spec xs).1, (OptAffSkew.ofList_spec xs).2]
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => simp only [OptAffSkew.model, List.getD_cons_zero, CompressWrapPure.optAffListLookup]
    | succ k => simp only [OptAffSkew.model, List.getD_cons_succ, ih, CompressWrapPure.optAffListLookup]

theorem optAffListLookup_eq_trie (xs : OptAffList) (i : Nat) :
    CompressWrapPure.optAffListLookup xs i = (OptAffSkew.ofList xs).get i :=
  (OptAffSkew.get_ofList xs i).symm

/-! ### Shared radix-2 bucket predicate -/

/-- Whether two keys reach the same bucket below `depth` binary levels. -/
def sameBucket : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | d + 1, k, k' => Nat.beq (k % 2) (k' % 2) && sameBucket d (k / 2) (k' / 2)

theorem sameBucket_refl (d k : Nat) : sameBucket d k k = true := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => simp [sameBucket, ih]

private theorem mod2_cases (k : Nat) : k % 2 = 0 ∨ k % 2 = 1 := by omega

/-! ### Bucketed pair-membership lookup (`FieldPairList`) -/

inductive PairTrie where
  | leaf (bucket : FieldPairList)
  | node (l r : PairTrie)

/-- 10-bit bucket key taking 5 low bits from each coordinate via `byteOf` (`UInt8.ofNat`), so
even arbitrary-precision `Nat` operands extract their low byte in O(1) (`klimbs_low_u8`) and
keep the trie key statically bounded. -/
def pairKey (a b : Nat) : Nat :=
  byteOf a % 32 + 32 * (byteOf b % 32)

/-- The bucket of `key` below `depth` levels. A leaf above the bottom stands for the same bucket
at every key beneath it. -/
@[circuit_noinline]
def PairTrie.get (t : PairTrie) (depth key : Nat) : FieldPairList :=
  match t with
  | .leaf bucket => bucket
  | .node l r =>
    match depth with
    | 0 => .nil
    | d + 1 =>
      match Nat.beq (key % 2) 0 with
      | true => PairTrie.get l d (key / 2)
      | false => PairTrie.get r d (key / 2)

/-- Prepend `p` to the bucket of `key`. -/
@[circuit_noinline]
def PairTrie.ins (p : FieldPair) (t : PairTrie) (depth key : Nat) : PairTrie :=
  match depth with
  | 0 =>
    match t with
    | .leaf bucket => .leaf (.cons p bucket)
    | .node _ _ => .leaf (.cons p .nil)
  | d + 1 =>
    match t with
    | .leaf bucket =>
      match Nat.beq (key % 2) 0 with
      | true => .node (PairTrie.ins p (.leaf bucket) d (key / 2)) (.leaf bucket)
      | false => .node (.leaf bucket) (PairTrie.ins p (.leaf bucket) d (key / 2))
    | .node l r =>
      match Nat.beq (key % 2) 0 with
      | true => .node (PairTrie.ins p l d (key / 2)) r
      | false => .node l (PairTrie.ins p r d (key / 2))

@[circuit_noinline]
def PairTrie.ofList : FieldPairList → PairTrie
  | .nil => .leaf .nil
  | .cons p rest => PairTrie.ins p (PairTrie.ofList rest) 10 (pairKey p.fst p.snd)

/-- `pairInList` with its test negated so that it has a distinct content address and compiles as
its own linear bucket scan. -/
@[circuit_noinline]
def pairBucketScan (ps : FieldPairList) (a b : Nat) : Nat :=
  match ps with
  | .nil => 0
  | .cons p rest =>
    if p.fst != a || p.snd != b then pairBucketScan rest a b
    else 1
termination_by structural ps

theorem pairBucketScan_eq (ps : FieldPairList) (a b : Nat) :
    pairBucketScan ps a b = CompressWrapPure.pairInList ps a b := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    by_cases ha : p.fst = a <;> by_cases hb : p.snd = b <;>
      simp [pairBucketScan, CompressWrapPure.pairInList, ha, hb, ih]

theorem PairTrie.get_ins (p : FieldPair) (t : PairTrie) (d k k' : Nat) :
    (PairTrie.ins p t d k).get d k' =
      if sameBucket d k k' then .cons p (t.get d k') else t.get d k' := by
  induction d generalizing t k k' with
  | zero => cases t <;> rfl
  | succ d ih =>
    rcases mod2_cases k with hk | hk <;> rcases mod2_cases k' with hk' | hk' <;>
      cases t <;> simp [PairTrie.ins, PairTrie.get, sameBucket, hk, hk', ih]

/-- The entries of `ps` sharing `key`'s bucket, in list order. -/
def pairBucketOf (key : Nat) : FieldPairList → FieldPairList
  | .nil => .nil
  | .cons p rest =>
    if sameBucket 10 (pairKey p.fst p.snd) key then .cons p (pairBucketOf key rest)
    else pairBucketOf key rest

theorem PairTrie.get_ofList (ps : FieldPairList) (key : Nat) :
    (PairTrie.ofList ps).get 10 key = pairBucketOf key ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    show (PairTrie.ins p (PairTrie.ofList rest) 10 (pairKey p.fst p.snd)).get 10 key = _
    rw [PairTrie.get_ins, ih]
    rfl

theorem pairInList_bucketOf (ps : FieldPairList) (a b : Nat) :
    CompressWrapPure.pairInList (pairBucketOf (pairKey a b) ps) a b =
      CompressWrapPure.pairInList ps a b := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    by_cases hs : sameBucket 10 (pairKey p.fst p.snd) (pairKey a b) = true
    · simp only [pairBucketOf, hs, ↓reduceIte]
      by_cases ha : p.fst = a <;> by_cases hb : p.snd = b <;>
        simp [CompressWrapPure.pairInList, ha, hb, ih]
    · simp only [pairBucketOf, hs]
      have hne : ¬ (p.fst = a ∧ p.snd = b) := fun ⟨ha, hb⟩ => by
        rw [ha, hb, sameBucket_refl] at hs
        exact hs rfl
      by_cases ha : p.fst = a
      · have hb : p.snd ≠ b := fun hb => hne ⟨ha, hb⟩
        simp [CompressWrapPure.pairInList, ha, hb, ih]
      · simp [CompressWrapPure.pairInList, ha, ih]

theorem pairInList_eq_trie (ps : FieldPairList) (a b : Nat) :
    CompressWrapPure.pairInList ps a b =
      pairBucketScan ((PairTrie.ofList ps).get 10 (pairKey a b)) a b := by
  rw [pairBucketScan_eq, PairTrie.get_ofList, pairInList_bucketOf]

/-! ### Bucketed `Nat` membership lookup (`NatList`) -/

inductive NatSetTrie where
  | leaf (bucket : NatList)
  | node (l r : NatSetTrie)

/-- 8-bit bucket key extracted via `byteOf` (`UInt8.ofNat`), so arbitrary-precision `Nat` inputs
extract their low byte in O(1) (`klimbs_low_u8`) and keep every trie step in `divmod_u8`. -/
def natKey (x : Nat) : Nat :=
  byteOf x

/-- The bucket of `key` below `depth` levels. A leaf above the bottom stands for the same bucket
at every key beneath it. -/
@[circuit_noinline]
def NatSetTrie.get (t : NatSetTrie) (depth key : Nat) : NatList :=
  match t with
  | .leaf bucket => bucket
  | .node l r =>
    match depth with
    | 0 => .nil
    | d + 1 =>
      match Nat.beq (key % 2) 0 with
      | true => NatSetTrie.get l d (key / 2)
      | false => NatSetTrie.get r d (key / 2)

/-- Prepend `x` to the bucket of `key`. -/
@[circuit_noinline]
def NatSetTrie.ins (x : Nat) (t : NatSetTrie) (depth key : Nat) : NatSetTrie :=
  match depth with
  | 0 =>
    match t with
    | .leaf bucket => .leaf (.cons x bucket)
    | .node _ _ => .leaf (.cons x .nil)
  | d + 1 =>
    match t with
    | .leaf bucket =>
      match Nat.beq (key % 2) 0 with
      | true => .node (NatSetTrie.ins x (.leaf bucket) d (key / 2)) (.leaf bucket)
      | false => .node (.leaf bucket) (NatSetTrie.ins x (.leaf bucket) d (key / 2))
    | .node l r =>
      match Nat.beq (key % 2) 0 with
      | true => .node (NatSetTrie.ins x l d (key / 2)) r
      | false => .node l (NatSetTrie.ins x r d (key / 2))

@[circuit_noinline]
def NatSetTrie.ofList : NatList → NatSetTrie
  | .nil => .leaf .nil
  | .cons x rest => NatSetTrie.ins x (NatSetTrie.ofList rest) 8 (natKey x)

/-- `natInList` with its test negated so that it has a distinct content address and compiles as
its own linear bucket scan. -/
@[circuit_noinline]
def natBucketScan (xs : NatList) (target : Nat) : Nat :=
  match xs with
  | .nil => 0
  | .cons x rest =>
    if x != target then natBucketScan rest target
    else 1
termination_by structural xs

theorem natBucketScan_eq (xs : NatList) (target : Nat) :
    natBucketScan xs target = CompressWrapPure.natInList xs target := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases h : x = target <;>
      simp [natBucketScan, CompressWrapPure.natInList, h, ih]

theorem NatSetTrie.get_ins (x : Nat) (t : NatSetTrie) (d k k' : Nat) :
    (NatSetTrie.ins x t d k).get d k' =
      if sameBucket d k k' then .cons x (t.get d k') else t.get d k' := by
  induction d generalizing t k k' with
  | zero => cases t <;> rfl
  | succ d ih =>
    rcases mod2_cases k with hk | hk <;> rcases mod2_cases k' with hk' | hk' <;>
      cases t <;> simp [NatSetTrie.ins, NatSetTrie.get, sameBucket, hk, hk', ih]

/-- The entries of `xs` sharing `key`'s bucket, in list order. -/
def natBucketOf (key : Nat) : NatList → NatList
  | .nil => .nil
  | .cons x rest =>
    if sameBucket 8 (natKey x) key then .cons x (natBucketOf key rest)
    else natBucketOf key rest

theorem NatSetTrie.get_ofList (xs : NatList) (key : Nat) :
    (NatSetTrie.ofList xs).get 8 key = natBucketOf key xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    show (NatSetTrie.ins x (NatSetTrie.ofList rest) 8 (natKey x)).get 8 key = _
    rw [NatSetTrie.get_ins, ih]
    rfl

theorem natInList_bucketOf (xs : NatList) (target : Nat) :
    CompressWrapPure.natInList (natBucketOf (natKey target) xs) target =
      CompressWrapPure.natInList xs target := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hs : sameBucket 8 (natKey x) (natKey target) = true
    · simp only [natBucketOf, hs, ↓reduceIte]
      by_cases h : x = target <;>
        simp [CompressWrapPure.natInList, h, ih]
    · simp only [natBucketOf, hs]
      have h : x ≠ target := fun h => by
        rw [h, sameBucket_refl] at hs
        exact hs rfl
      simp [CompressWrapPure.natInList, h, ih]

theorem natInList_eq_trie (xs : NatList) (target : Nat) :
    CompressWrapPure.natInList xs target =
      natBucketScan ((NatSetTrie.ofList xs).get 8 (natKey target)) target := by
  rw [natBucketScan_eq, NatSetTrie.get_ofList, natInList_bucketOf]

/-! ### Fused column-batched reduced openings (`bucketUpdate{1,2,3}pt`) -/

private theorem beq_succ_add (a b : Nat) : ((1 + a) == (1 + b)) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have h1 : 1 + a ≠ 1 + b := by omega
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h1]

private theorem beq_zero_succ_add (a : Nat) : (0 == 1 + a) = false :=
  beq_eq_false_iff_ne.mpr (by omega)

private theorem beq_succ_add_zero (a : Nat) : (1 + a == 0) = false :=
  beq_eq_false_iff_ne.mpr (by omega)

structure RoFold1Out where
  ok : Bool
  e0 : ExtGl
  deriving BEq, DecidableEq, Repr

/-- Lockstep `roFold1pt` checking `u64ListLen px == extGlListLen pz` during the fold. -/
@[circuit_noinline]
def roFold1ptChecked (px : U64List) (pz colWs : ExtGlList) : RoFold1Out :=
  match px with
  | .nil =>
    match pz with
    | .nil => { ok := true, e0 := extZero }
    | .cons _ _ => { ok := false, e0 := extZero }
  | .cons lane pxr =>
    match pz with
    | .nil => { ok := false, e0 := extZero }
    | .cons z pzr =>
      match colWs with
      | .nil =>
        let s := roFold1ptChecked pxr pzr .nil
        { ok := s.ok, e0 := extZero }
      | .cons w wr =>
        let s := roFold1ptChecked pxr pzr wr
        let v := glValBytes lane
        { ok := s.ok
          e0 := extAdd (extMul w { c0 := glSub z.c0 v, c1 := z.c1, c2 := z.c2 }) s.e0 }
termination_by structural px

theorem roFold1ptChecked_spec (px : U64List) (pz colWs : ExtGlList) :
    (roFold1ptChecked px pz colWs).ok = (u64ListLen px == extGlListLen pz) ∧
    (roFold1ptChecked px pz colWs).e0 = roFold1pt px pz colWs := by
  induction px generalizing pz colWs with
  | nil =>
    cases pz <;> simp [roFold1ptChecked, roFold1pt, u64ListLen, extGlListLen, beq_zero_succ_add]
  | cons lane pxr ih =>
    cases pz with
    | nil => simp [roFold1ptChecked, roFold1pt, u64ListLen, extGlListLen, beq_succ_add_zero]
    | cons z pzr =>
      cases colWs with
      | nil =>
        have h := ih pzr .nil
        simp [roFold1ptChecked, roFold1pt, u64ListLen, extGlListLen, beq_succ_add, h.1]
      | cons w wr =>
        have h := ih pzr wr
        simp [roFold1ptChecked, roFold1pt, u64ListLen, extGlListLen, beq_succ_add, h.1, h.2]

theorem bucketUpdate1pt_eq_fused (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 colWs : ExtGlList) :
    CompressWrapPure.bucketUpdate1pt buckets lh px pz0 colWs =
      match buckets with
      | .nil => { ok := 0, buckets := .nil }
      | .cons b rest =>
        if b.height == lh then
          match b.openWs with
          | .nil => { ok := 0, buckets := .nil }
          | .cons w0 ow1 =>
            let folded := roFold1ptChecked px pz0 colWs
            match folded.ok with
            | true =>
              let b' : Bucket :=
                { height := b.height
                  openWs := ow1
                  ro0 := extAdd b.ro0 (extMul w0 folded.e0)
                  ro1 := b.ro1
                  ro2 := b.ro2 }
              { ok := 1, buckets := .cons b' rest }
            | false => { ok := 0, buckets := .nil }
        else
          let r := CompressWrapPure.bucketUpdate1pt rest lh px pz0 colWs
          { ok := r.ok, buckets := .cons b r.buckets } := by
  cases buckets with
  | nil => rfl
  | cons b rest =>
    rw [CompressWrapPure.bucketUpdate1pt]
    by_cases hh : (b.height == lh) = true
    · simp only [hh, ↓reduceIte]
      cases b.openWs with
      | nil => rfl
      | cons w0 ow1 =>
        have ⟨hok, he0⟩ := roFold1ptChecked_spec px pz0 colWs
        simp only [bne, hok, he0]
        by_cases h0 : (u64ListLen px == extGlListLen pz0) = true <;> simp [h0]
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]

structure RoFold2Out where
  ok : Bool
  e0 : ExtGl
  e1 : ExtGl
  deriving BEq, DecidableEq, Repr

/-- Lockstep `roFold2pt` checking `u64ListLen px == extGlListLen pz0` and `extGlListLen pz1`
during the fold. -/
@[circuit_noinline, circuit_intrinsic "goldilocks.ro_fold2pt"]
def roFold2ptChecked (px : U64List) (pz0 pz1 colWs : ExtGlList) : RoFold2Out :=
  match px with
  | .nil =>
    match pz0 with
    | .nil =>
      match pz1 with
      | .nil => { ok := true, e0 := extZero, e1 := extZero }
      | .cons _ _ => { ok := false, e0 := extZero, e1 := extZero }
    | .cons _ _ => { ok := false, e0 := extZero, e1 := extZero }
  | .cons lane pxr =>
    match pz0 with
    | .nil => { ok := false, e0 := extZero, e1 := extZero }
    | .cons z0 r0 =>
      match pz1 with
      | .nil => { ok := false, e0 := extZero, e1 := extZero }
      | .cons z1 r1 =>
        match colWs with
        | .nil => roFold2ptChecked pxr r0 r1 .nil
        | .cons w wr =>
          let s := roFold2ptChecked pxr r0 r1 wr
          match s.ok with
          | true =>
            let v := glValBytes lane
            { ok := true
              e0 := extAdd (extMul w { c0 := glSub z0.c0 v, c1 := z0.c1, c2 := z0.c2 }) s.e0
              e1 := extAdd (extMul w { c0 := glSub z1.c0 v, c1 := z1.c1, c2 := z1.c2 }) s.e1 }
          | false => { ok := false, e0 := extZero, e1 := extZero }
termination_by structural px

theorem roFold2ptChecked_spec (px : U64List) (pz0 pz1 colWs : ExtGlList) :
    (roFold2ptChecked px pz0 pz1 colWs).ok =
      ((u64ListLen px == extGlListLen pz0) && (u64ListLen px == extGlListLen pz1)) ∧
    ((roFold2ptChecked px pz0 pz1 colWs).ok = true →
      (roFold2ptChecked px pz0 pz1 colWs).e0 = (roFold2pt px pz0 pz1 colWs).e0 ∧
      (roFold2ptChecked px pz0 pz1 colWs).e1 = (roFold2pt px pz0 pz1 colWs).e1) := by
  induction px generalizing pz0 pz1 colWs with
  | nil =>
    cases pz0 <;> cases pz1 <;>
      simp [roFold2ptChecked, roFold2pt, u64ListLen, extGlListLen, beq_zero_succ_add]
  | cons lane pxr ih =>
    cases pz0 with
    | nil => simp [roFold2ptChecked, roFold2pt, u64ListLen, extGlListLen, beq_succ_add_zero]
    | cons z0 r0 =>
      cases pz1 with
      | nil => simp [roFold2ptChecked, roFold2pt, u64ListLen, extGlListLen, beq_succ_add_zero]
      | cons z1 r1 =>
        cases colWs with
        | nil =>
          have h := ih r0 r1 .nil
          have h0 : roFold2pt pxr r0 r1 .nil = { e0 := extZero, e1 := extZero } := by
            cases pxr <;> cases r0 <;> cases r1 <;> rfl
          refine ⟨by simp [roFold2ptChecked, u64ListLen, extGlListLen, beq_succ_add, h.1], fun hok => ?_⟩
          have ⟨he0, he1⟩ := h.2 hok
          simp [roFold2ptChecked, roFold2pt, he0, he1, h0]
        | cons w wr =>
          have h := ih r0 r1 wr
          unfold roFold2ptChecked roFold2pt
          cases hs : (roFold2ptChecked pxr r0 r1 wr).ok
          · simp [hs, u64ListLen, extGlListLen, beq_succ_add, ← h.1]
          · obtain ⟨he0, he1⟩ := h.2 hs
            simp [hs, u64ListLen, extGlListLen, beq_succ_add, ← h.1, he0, he1]

theorem bucketUpdate2pt_eq_fused (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 colWs : ExtGlList) :
    CompressWrapPure.bucketUpdate2pt buckets lh px pz0 pz1 colWs =
      match buckets with
      | .nil => { ok := 0, buckets := .nil }
      | .cons b rest =>
        if b.height == lh then
          match b.openWs with
          | .nil => { ok := 0, buckets := .nil }
          | .cons w0 ow1 =>
            match ow1 with
            | .nil => { ok := 0, buckets := .nil }
            | .cons w1 ow2 =>
              let folded := roFold2ptChecked px pz0 pz1 colWs
              match folded.ok with
              | true =>
                let b' : Bucket :=
                  { height := b.height
                    openWs := ow2
                    ro0 := extAdd b.ro0 (extMul w0 folded.e0)
                    ro1 := extAdd b.ro1 (extMul w1 folded.e1)
                    ro2 := b.ro2 }
                { ok := 1, buckets := .cons b' rest }
              | false => { ok := 0, buckets := .nil }
        else
          let r := CompressWrapPure.bucketUpdate2pt rest lh px pz0 pz1 colWs
          { ok := r.ok, buckets := .cons b r.buckets } := by
  cases buckets with
  | nil => rfl
  | cons b rest =>
    rw [CompressWrapPure.bucketUpdate2pt]
    by_cases hh : (b.height == lh) = true
    · simp only [hh, ↓reduceIte]
      cases b.openWs with
      | nil => rfl
      | cons w0 ow1 =>
        cases ow1 with
        | nil => rfl
        | cons w1 ow2 =>
          have ⟨hok, he⟩ := roFold2ptChecked_spec px pz0 pz1 colWs
          dsimp only
          cases hfold : (roFold2ptChecked px pz0 pz1 colWs).ok
          · rw [hfold] at hok
            cases h0 : (u64ListLen px == extGlListLen pz0) <;>
              cases h1 : (u64ListLen px == extGlListLen pz1) <;>
              simp [bne, h0, h1] at hok ⊢
          · obtain ⟨he0, he1⟩ := he hfold
            rw [hfold] at hok
            cases h0 : (u64ListLen px == extGlListLen pz0) <;>
              cases h1 : (u64ListLen px == extGlListLen pz1) <;>
              simp [bne, h0, h1, he0, he1] at hok ⊢
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]

structure RoFold3Out where
  ok : Bool
  e0 : ExtGl
  e1 : ExtGl
  e2 : ExtGl
  deriving BEq, DecidableEq, Repr

/-- Lockstep `roFold3pt` checking `u64ListLen px == extGlListLen pz{0,1,2}` during the fold. -/
@[circuit_noinline, circuit_intrinsic "goldilocks.ro_fold3pt"]
def roFold3ptChecked (px : U64List) (pz0 pz1 pz2 colWs : ExtGlList) : RoFold3Out :=
  match px with
  | .nil =>
    match pz0 with
    | .nil =>
      match pz1 with
      | .nil =>
        match pz2 with
        | .nil => { ok := true, e0 := extZero, e1 := extZero, e2 := extZero }
        | .cons _ _ => { ok := false, e0 := extZero, e1 := extZero, e2 := extZero }
      | .cons _ _ => { ok := false, e0 := extZero, e1 := extZero, e2 := extZero }
    | .cons _ _ => { ok := false, e0 := extZero, e1 := extZero, e2 := extZero }
  | .cons lane pxr =>
    match pz0 with
    | .nil => { ok := false, e0 := extZero, e1 := extZero, e2 := extZero }
    | .cons z0 r0 =>
      match pz1 with
      | .nil => { ok := false, e0 := extZero, e1 := extZero, e2 := extZero }
      | .cons z1 r1 =>
        match pz2 with
        | .nil => { ok := false, e0 := extZero, e1 := extZero, e2 := extZero }
        | .cons z2 r2 =>
          match colWs with
          | .nil => roFold3ptChecked pxr r0 r1 r2 .nil
          | .cons w wr =>
            let s := roFold3ptChecked pxr r0 r1 r2 wr
            match s.ok with
            | true =>
              let v := glValBytes lane
              { ok := true
                e0 := extAdd (extMul w { c0 := glSub z0.c0 v, c1 := z0.c1, c2 := z0.c2 }) s.e0
                e1 := extAdd (extMul w { c0 := glSub z1.c0 v, c1 := z1.c1, c2 := z1.c2 }) s.e1
                e2 := extAdd (extMul w { c0 := glSub z2.c0 v, c1 := z2.c1, c2 := z2.c2 }) s.e2 }
            | false => { ok := false, e0 := extZero, e1 := extZero, e2 := extZero }
termination_by structural px

theorem roFold3ptChecked_spec (px : U64List) (pz0 pz1 pz2 colWs : ExtGlList) :
    (roFold3ptChecked px pz0 pz1 pz2 colWs).ok =
      ((u64ListLen px == extGlListLen pz0) && (u64ListLen px == extGlListLen pz1) &&
        (u64ListLen px == extGlListLen pz2)) ∧
    ((roFold3ptChecked px pz0 pz1 pz2 colWs).ok = true →
      (roFold3ptChecked px pz0 pz1 pz2 colWs).e0 = (roFold3pt px pz0 pz1 pz2 colWs).e0 ∧
      (roFold3ptChecked px pz0 pz1 pz2 colWs).e1 = (roFold3pt px pz0 pz1 pz2 colWs).e1 ∧
      (roFold3ptChecked px pz0 pz1 pz2 colWs).e2 = (roFold3pt px pz0 pz1 pz2 colWs).e2) := by
  induction px generalizing pz0 pz1 pz2 colWs with
  | nil =>
    cases pz0 <;> cases pz1 <;> cases pz2 <;>
      simp [roFold3ptChecked, roFold3pt, u64ListLen, extGlListLen, beq_zero_succ_add]
  | cons lane pxr ih =>
    cases pz0 with
    | nil => simp [roFold3ptChecked, roFold3pt, u64ListLen, extGlListLen, beq_succ_add_zero]
    | cons z0 r0 =>
      cases pz1 with
      | nil => simp [roFold3ptChecked, roFold3pt, u64ListLen, extGlListLen, beq_succ_add_zero]
      | cons z1 r1 =>
        cases pz2 with
        | nil => simp [roFold3ptChecked, roFold3pt, u64ListLen, extGlListLen, beq_succ_add_zero]
        | cons z2 r2 =>
          cases colWs with
          | nil =>
            have h := ih r0 r1 r2 .nil
            have h0 : roFold3pt pxr r0 r1 r2 .nil = { e0 := extZero, e1 := extZero, e2 := extZero } := by
              cases pxr <;> cases r0 <;> cases r1 <;> cases r2 <;> rfl
            refine ⟨by simp [roFold3ptChecked, u64ListLen, extGlListLen, beq_succ_add, h.1], fun hok => ?_⟩
            have ⟨he0, he1, he2⟩ := h.2 hok
            simp [roFold3ptChecked, roFold3pt, he0, he1, he2, h0]
          | cons w wr =>
            have h := ih r0 r1 r2 wr
            unfold roFold3ptChecked roFold3pt
            cases hs : (roFold3ptChecked pxr r0 r1 r2 wr).ok
            · simp [hs, u64ListLen, extGlListLen, beq_succ_add, ← h.1]
            · obtain ⟨he0, he1, he2⟩ := h.2 hs
              simp [hs, u64ListLen, extGlListLen, beq_succ_add, ← h.1, he0, he1, he2]

theorem bucketUpdate3pt_eq_fused (buckets : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 pz2 colWs : ExtGlList) :
    CompressWrapPure.bucketUpdate3pt buckets lh px pz0 pz1 pz2 colWs =
      match buckets with
      | .nil => { ok := 0, buckets := .nil }
      | .cons b rest =>
        if b.height == lh then
          match b.openWs with
          | .nil => { ok := 0, buckets := .nil }
          | .cons w0 ow1 =>
            match ow1 with
            | .nil => { ok := 0, buckets := .nil }
            | .cons w1 ow2 =>
              match ow2 with
              | .nil => { ok := 0, buckets := .nil }
              | .cons w2 ow3 =>
                let folded := roFold3ptChecked px pz0 pz1 pz2 colWs
                match folded.ok with
                | true =>
                  let b' : Bucket :=
                    { height := b.height
                      openWs := ow3
                      ro0 := extAdd b.ro0 (extMul w0 folded.e0)
                      ro1 := extAdd b.ro1 (extMul w1 folded.e1)
                      ro2 := extAdd b.ro2 (extMul w2 folded.e2) }
                  { ok := 1, buckets := .cons b' rest }
                | false => { ok := 0, buckets := .nil }
        else
          let r := CompressWrapPure.bucketUpdate3pt rest lh px pz0 pz1 pz2 colWs
          { ok := r.ok, buckets := .cons b r.buckets } := by
  cases buckets with
  | nil => rfl
  | cons b rest =>
    rw [CompressWrapPure.bucketUpdate3pt]
    by_cases hh : (b.height == lh) = true
    · simp only [hh, ↓reduceIte]
      cases b.openWs with
      | nil => rfl
      | cons w0 ow1 =>
        cases ow1 with
        | nil => rfl
        | cons w1 ow2 =>
          cases ow2 with
          | nil => rfl
          | cons w2 ow3 =>
            have ⟨hok, he⟩ := roFold3ptChecked_spec px pz0 pz1 pz2 colWs
            dsimp only
            cases hfold : (roFold3ptChecked px pz0 pz1 pz2 colWs).ok
            · rw [hfold] at hok
              cases h0 : (u64ListLen px == extGlListLen pz0) <;>
                cases h1 : (u64ListLen px == extGlListLen pz1) <;>
                cases h2 : (u64ListLen px == extGlListLen pz2) <;>
                simp [bne, h0, h1, h2] at hok ⊢
            · obtain ⟨he0, he1, he2⟩ := he hfold
              rw [hfold] at hok
              cases h0 : (u64ListLen px == extGlListLen pz0) <;>
                cases h1 : (u64ListLen px == extGlListLen pz1) <;>
                cases h2 : (u64ListLen px == extGlListLen pz2) <;>
                simp [bne, h0, h1, h2, he0, he1, he2] at hok ⊢
    · simp only [hh, Bool.false_eq_true, ↓reduceIte]

/-! ### Fused word-level MMCS leaf hash (`v6MerkleLeafHashChecked`) -/

/-- Two little-endian message words of the cursor's `u64`, its `< p_GL` check, byte count, and
next cursor. -/
structure U64WordsCheckedOut where
  ok : Bool
  lo : UInt32
  hi : UInt32
  got : Nat
  next : CompressionFastLookup.U64Cursor
  deriving BEq, DecidableEq, Repr

private theorem byteOf_eq_mod (x : Nat) : StarkWire.byteOf x = x % 256 :=
  UInt8.toNat_ofNat'

private theorem byteWord4_byteOf_lt (b0 b1 b2 b3 : Nat) :
    StarkWire.byteOf b0 + StarkWire.byteOf b1 * 256 +
      StarkWire.byteOf b2 * 65536 + StarkWire.byteOf b3 * 16777216 < 4294967296 := by
  simp only [byteOf_eq_mod]
  exact byteWord4_lt b0 b1 b2 b3

/-- Read one `u64` as two LE `UInt32` words while checking `glLtPBytes`. Using `StarkWire.byteOf`
gives `< 256` shape bounds so word recombination stays statically below `2^32`. -/
@[circuit_noinline]
def takeU64WordsChecked (c : CompressionFastLookup.U64Cursor) : U64WordsCheckedOut :=
  if c.found == 1 then
    { ok := glLtPBytes c.x == 1
      lo := u32OfNatSmall
          (StarkWire.byteOf c.x.b0 + StarkWire.byteOf c.x.b1 * 256 +
            StarkWire.byteOf c.x.b2 * 65536 + StarkWire.byteOf c.x.b3 * 16777216)
          (byteWord4_byteOf_lt c.x.b0 c.x.b1 c.x.b2 c.x.b3)
      hi := u32OfNatSmall
          (StarkWire.byteOf c.x.b4 + StarkWire.byteOf c.x.b5 * 256 +
            StarkWire.byteOf c.x.b6 * 65536 + StarkWire.byteOf c.x.b7 * 16777216)
          (byteWord4_byteOf_lt c.x.b4 c.x.b5 c.x.b6 c.x.b7)
      got := 8
      next := CompressionFastLookup.u64CursorStep c.row c.rows }
  else
    { ok := true, lo := u32Lit 0, hi := u32Lit 0, got := 0, next := c }

/-- Result of reading and range-checking up to eight `u64`s into one `Block16`. -/
structure U64BlockCheckedOut where
  ok : Bool
  block : Block16
  len : Nat
  rest : CompressionFastLookup.U64Cursor
  deriving BEq, DecidableEq, Repr

@[circuit_noinline]
def takeU64BlockChecked (c : CompressionFastLookup.U64Cursor) : U64BlockCheckedOut :=
  let t0 := takeU64WordsChecked c;       let t1 := takeU64WordsChecked t0.next
  let t2 := takeU64WordsChecked t1.next; let t3 := takeU64WordsChecked t2.next
  let t4 := takeU64WordsChecked t3.next; let t5 := takeU64WordsChecked t4.next
  let t6 := takeU64WordsChecked t5.next; let t7 := takeU64WordsChecked t6.next
  { ok := t0.ok && t1.ok && t2.ok && t3.ok && t4.ok && t5.ok && t6.ok && t7.ok
    block :=
      { m0 := t0.lo, m1 := t0.hi, m2 := t1.lo, m3 := t1.hi
        m4 := t2.lo, m5 := t2.hi, m6 := t3.lo, m7 := t3.hi
        m8 := t4.lo, m9 := t4.hi, m10 := t5.lo, m11 := t5.hi
        m12 := t6.lo, m13 := t6.hi, m14 := t7.lo, m15 := t7.hi }
    len := t0.got + t1.got + t2.got + t3.got + t4.got + t5.got + t6.got + t7.got
    rest := t7.next }

/-- Intermediate state of the row-fueled BLAKE3 word loop. -/
inductive U64HashState where
  | done (ok : Bool) (layer : LayerStack)
  | cont (ok : Bool) (input : CompressionFastLookup.U64Cursor) (blockNo : Nat)
      (ctrLo ctrHi : UInt32) (cv : Digest32) (layer : LayerStack)
  deriving BEq, DecidableEq, Repr

/-- Final accumulated canonicity flag and chunk-digest layer stack. -/
structure U64HashOut where
  ok : Bool
  layer : LayerStack
  deriving BEq, DecidableEq, Repr

/-- Hash blocks from `input` while checking `< p_GL`, using `fuelRow` as structural fuel so each
block drops one cons until the stream ends or `fuelRow` hits `.nil`. -/
@[circuit_noinline]
def blake3U64RowLoop (keyCv : Digest32) (baseFlag : UInt32) :
    U64List → CompressionFastLookup.U64Cursor → Nat → UInt32 → UInt32 →
    Digest32 → LayerStack → Bool → U64HashState
  | .nil, input, blockNo, ctrLo, ctrHi, cv, layer, ok =>
    .cont ok input blockNo ctrLo ctrHi cv layer
  | .cons _ restFuel, input, blockNo, ctrLo, ctrHi, cv, layer, ok =>
    let taken := takeU64BlockChecked input
    let ok' := ok && taken.ok
    let empty := if taken.rest.found == 1 then 0 else 1
    let at15 := if blockNo == 15 then 1 else 0
    let startFlag := if blockNo == 0 then 1 else 0
    let endFlag := if empty == 1 || at15 == 1 then 2 else 0
    let isChunk0 := if ctrLo.toNat == 0 && ctrHi.toNat == 0 then 1 else 0
    let rootFlag := if empty == 1 && isChunk0 == 1 then 8 else 0
    let flags := u32AddFast baseFlag (u32OfNatMod (startFlag + endFlag + rootFlag))
    let digest := blake3Compress cv taken.block ctrLo ctrHi (u32OfNatMod taken.len) flags
    if empty == 1 then
      .done ok' (.push layer digest)
    else if at15 == 1 then
      let nextLo := u32AddFast ctrLo (u32Lit 1)
      let nextHi := if nextLo.toNat == 0 then u32AddFast ctrHi (u32Lit 1) else ctrHi
      blake3U64RowLoop keyCv baseFlag restFuel taken.rest 0 nextLo nextHi keyCv
        (.push layer digest) ok'
    else
      blake3U64RowLoop keyCv baseFlag restFuel taken.rest (blockNo + 1) ctrLo ctrHi
        digest layer ok'
termination_by structural fuelRow => fuelRow

/-- Outer row-list loop replenishing `fuelRow` from `.cons rest.x rest.row` whenever a block
sequence crosses out of the previous row tail. -/
@[circuit_noinline]
def blake3U64RowsLoop (keyCv : Digest32) (baseFlag : UInt32) :
    U64ListList → U64List → CompressionFastLookup.U64Cursor → Nat → UInt32 → UInt32 →
    Digest32 → LayerStack → Bool → U64HashOut
  | .nil, _, _, _, _, _, _, layer, ok => { ok := ok, layer := layer }
  | .cons _ restRows, fuelRow, input, blockNo, ctrLo, ctrHi, cv, layer, ok =>
    match blake3U64RowLoop keyCv baseFlag fuelRow input blockNo ctrLo ctrHi cv layer ok with
    | .done ok' layer' => { ok := ok', layer := layer' }
    | .cont ok' rest bn' lo' hi' cv' layer' =>
      blake3U64RowsLoop keyCv baseFlag restRows (.cons rest.x rest.row) rest bn' lo' hi'
        cv' layer' ok'
termination_by structural fuelRows => fuelRows

/-- Fused single-pass `v6MerkleLeafHashChecked`: checks `< p_GL` inside `takeU64WordsChecked`
without pre-walking `rows` via `rowsCheckCount`. -/
def v6MerkleLeafHashCheckedFused (rows : U64ListList) : LeafHashResult :=
  let c0 := CompressionFastLookup.u64CursorNext .nil rows
  let res := blake3U64RowsLoop v6MerkleLeafCv (u32Lit 64) (.cons .nil c0.rows)
    (.cons c0.x c0.row) c0 0 (u32Lit 0) (u32Lit 0) v6MerkleLeafCv .nil true
  { ok := match res.ok with | true => 1 | false => 0
    digest := digest32ToDigestBytes
      (blake3CompressLayerFuel v6MerkleLeafCv (u32Lit 64) (layerStackDepth res.layer + 1)
        res.layer) }

private def rowOk : U64List → Bool
  | .nil => true
  | .cons x rest => (glLtPBytes x == 1) && rowOk rest

private def rowsOk : U64ListList → Bool
  | .nil => true
  | .cons r rest => rowOk r && rowsOk rest

private def cursorOk (c : CompressionFastLookup.U64Cursor) : Bool :=
  if c.found == 1 then (glLtPBytes c.x == 1) && rowOk c.row && rowsOk c.rows
  else true

private theorem rowCheckCount_ok (row : U64List) :
    (CompressionFastLookup.rowCheckCount row).ok = if rowOk row then 1 else 0 := by
  induction row with
  | nil => rfl
  | cons x rest ih =>
    simp only [CompressionFastLookup.rowCheckCount, rowOk, ih]
    by_cases hx : (glLtPBytes x == 1) = true <;>
      by_cases hr : rowOk rest = true <;> simp [hx, hr]

private theorem rowsCheckCount_ok (rows : U64ListList) :
    (CompressionFastLookup.rowsCheckCount rows).ok = if rowsOk rows then 1 else 0 := by
  induction rows with
  | nil => rfl
  | cons r rest ih =>
    simp only [CompressionFastLookup.rowsCheckCount, rowsOk, rowCheckCount_ok, ih]
    by_cases hr : rowOk r = true <;>
      by_cases ht : rowsOk rest = true <;> simp [hr, ht]

private theorem cursorOk_next (row : U64List) (rows : U64ListList) :
    cursorOk (CompressionFastLookup.u64CursorNext row rows) = (rowOk row && rowsOk rows) := by
  induction rows generalizing row with
  | nil =>
    cases row with
    | nil => rfl
    | cons x rest => simp [CompressionFastLookup.u64CursorNext, cursorOk, rowOk, rowsOk]
  | cons r rest ih =>
    cases row with
    | nil =>
      simp only [CompressionFastLookup.u64CursorNext, ih, rowOk, rowsOk, Bool.true_and]
    | cons x xs =>
      simp [CompressionFastLookup.u64CursorNext, cursorOk, rowOk, Bool.and_assoc]

private theorem takeU64WordsChecked_lo (c : CompressionFastLookup.U64Cursor) :
    (takeU64WordsChecked c).lo = (CompressionFastLookup.takeU64Words c).lo := by
  unfold takeU64WordsChecked CompressionFastLookup.takeU64Words
  split
  · apply UInt32.toNat_inj.mp
    simp [u32OfNatSmall, UInt32.toNat_ofNatLT]
  · rfl

private theorem takeU64WordsChecked_hi (c : CompressionFastLookup.U64Cursor) :
    (takeU64WordsChecked c).hi = (CompressionFastLookup.takeU64Words c).hi := by
  unfold takeU64WordsChecked CompressionFastLookup.takeU64Words
  split
  · apply UInt32.toNat_inj.mp
    simp [u32OfNatSmall, UInt32.toNat_ofNatLT]
  · rfl

private theorem takeU64WordsChecked_got (c : CompressionFastLookup.U64Cursor) :
    (takeU64WordsChecked c).got = (CompressionFastLookup.takeU64Words c).got := by
  unfold takeU64WordsChecked CompressionFastLookup.takeU64Words; split <;> rfl

private theorem takeU64WordsChecked_next (c : CompressionFastLookup.U64Cursor) :
    (takeU64WordsChecked c).next = (CompressionFastLookup.takeU64Words c).next := by
  unfold takeU64WordsChecked CompressionFastLookup.takeU64Words; split <;> rfl

private theorem takeU64WordsChecked_ok (c : CompressionFastLookup.U64Cursor) :
    ((takeU64WordsChecked c).ok && cursorOk (takeU64WordsChecked c).next) = cursorOk c := by
  unfold takeU64WordsChecked
  by_cases h : (c.found == 1) = true
  · simp only [h, ↓reduceIte, CompressionFastLookup.u64CursorStep_eq, cursorOk_next]
    unfold cursorOk
    simp [h, Bool.and_assoc]
  · simp [h]

private theorem takeU64BlockChecked_block (c : CompressionFastLookup.U64Cursor) :
    (takeU64BlockChecked c).block = (CompressionFastLookup.takeU64Block c).block := by
  simp only [takeU64BlockChecked, CompressionFastLookup.takeU64Block,
    takeU64WordsChecked_lo, takeU64WordsChecked_hi, takeU64WordsChecked_next]

private theorem takeU64BlockChecked_len (c : CompressionFastLookup.U64Cursor) :
    (takeU64BlockChecked c).len = (CompressionFastLookup.takeU64Block c).len := by
  simp only [takeU64BlockChecked, CompressionFastLookup.takeU64Block,
    takeU64WordsChecked_got, takeU64WordsChecked_next]

private theorem takeU64BlockChecked_rest (c : CompressionFastLookup.U64Cursor) :
    (takeU64BlockChecked c).rest = (CompressionFastLookup.takeU64Block c).rest := by
  simp only [takeU64BlockChecked, CompressionFastLookup.takeU64Block, takeU64WordsChecked_next]

private theorem takeU64BlockChecked_ok (c : CompressionFastLookup.U64Cursor) :
    ((takeU64BlockChecked c).ok && cursorOk (takeU64BlockChecked c).rest) = cursorOk c := by
  simp only [takeU64BlockChecked, Bool.and_assoc, takeU64WordsChecked_ok]

private def cursorLexLe (c : CompressionFastLookup.U64Cursor) (nRows nRow : Nat) : Prop :=
  u64ListListLen c.rows < nRows ∨
    (u64ListListLen c.rows = nRows ∧ u64ListLen c.row ≤ nRow)

private def cursorLexLt (c : CompressionFastLookup.U64Cursor) (nRows nRow : Nat) : Prop :=
  u64ListListLen c.rows < nRows ∨
    (u64ListListLen c.rows = nRows ∧ u64ListLen c.row < nRow)

private theorem cursorLexLt_of_lt_le {c d : CompressionFastLookup.U64Cursor} {nRows nRow : Nat}
    (h1 : cursorLexLt d (u64ListListLen c.rows) (u64ListLen c.row))
    (h2 : cursorLexLe c nRows nRow) : cursorLexLt d nRows nRow := by
  rcases h1 with h1 | ⟨h1r, h1c⟩ <;> rcases h2 with h2 | ⟨h2r, h2c⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem cursorLexLt_trans {c d e : CompressionFastLookup.U64Cursor}
    (h1 : cursorLexLt e (u64ListListLen d.rows) (u64ListLen d.row))
    (h2 : cursorLexLt d (u64ListListLen c.rows) (u64ListLen c.row)) :
    cursorLexLt e (u64ListListLen c.rows) (u64ListLen c.row) := by
  rcases h1 with h1 | ⟨h1r, h1c⟩ <;> rcases h2 with h2 | ⟨h2r, h2c⟩
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by omega, by omega⟩

private theorem u64CursorNext_rows_le (row : U64List) (rows : U64ListList) :
    u64ListListLen (CompressionFastLookup.u64CursorNext row rows).rows ≤ u64ListListLen rows := by
  induction rows generalizing row with
  | nil =>
    cases row <;> simp [CompressionFastLookup.u64CursorNext, u64ListListLen]
  | cons r rest ih =>
    cases row with
    | nil =>
      simp only [CompressionFastLookup.u64CursorNext, u64ListListLen]
      have h := ih r
      omega
    | cons x xs =>
      simp [CompressionFastLookup.u64CursorNext]

private theorem u64CursorNext_nil_rows_lt (rows : U64ListList)
    (h : (CompressionFastLookup.u64CursorNext .nil rows).found == 1) :
    u64ListListLen (CompressionFastLookup.u64CursorNext .nil rows).rows < u64ListListLen rows := by
  cases rows with
  | nil => simp [CompressionFastLookup.u64CursorNext] at h
  | cons r rest =>
    simp only [CompressionFastLookup.u64CursorNext, u64ListListLen]
    have hle := u64CursorNext_rows_le r rest
    omega

private theorem takeU64Words_next_lex (c : CompressionFastLookup.U64Cursor)
    (h : (CompressionFastLookup.takeU64Words c).next.found == 1) :
    (c.found == 1) = true ∧
    cursorLexLt (CompressionFastLookup.takeU64Words c).next
      (u64ListListLen c.rows) (u64ListLen c.row) := by
  unfold CompressionFastLookup.takeU64Words at h ⊢
  by_cases hc : (c.found == 1) = true
  · simp only [hc, ↓reduceIte, CompressionFastLookup.u64CursorStep_eq] at h
    refine ⟨hc, ?_⟩
    simp only [hc, ↓reduceIte, CompressionFastLookup.u64CursorStep_eq]
    cases hr : c.row with
    | nil =>
      rw [hr] at h
      exact Or.inl (u64CursorNext_nil_rows_lt c.rows h)
    | cons x xs =>
      simp only [CompressionFastLookup.u64CursorNext, u64ListLen]
      exact Or.inr ⟨rfl, by dsimp only; omega⟩
  · simp only [hc] at h
    exact absurd h hc

private theorem takeU64Block_rest_lex (c : CompressionFastLookup.U64Cursor)
    (h : (CompressionFastLookup.takeU64Block c).rest.found == 1) :
    cursorLexLt (CompressionFastLookup.takeU64Block c).rest
      (u64ListListLen c.rows) (u64ListLen c.row) := by
  simp only [CompressionFastLookup.takeU64Block] at h ⊢
  have ⟨hf6, h7⟩ := takeU64Words_next_lex _ h
  have ⟨hf5, h6⟩ := takeU64Words_next_lex _ hf6
  have ⟨hf4, h5⟩ := takeU64Words_next_lex _ hf5
  have ⟨hf3, h4⟩ := takeU64Words_next_lex _ hf4
  have ⟨hf2, h3⟩ := takeU64Words_next_lex _ hf3
  have ⟨hf1, h2⟩ := takeU64Words_next_lex _ hf2
  have ⟨hf0, h1⟩ := takeU64Words_next_lex _ hf1
  have ⟨_, h0⟩ := takeU64Words_next_lex _ hf0
  exact cursorLexLt_trans h7 (cursorLexLt_trans h6 (cursorLexLt_trans h5
    (cursorLexLt_trans h4 (cursorLexLt_trans h3 (cursorLexLt_trans h2
      (cursorLexLt_trans h1 h0))))))

private def rowLoopPost (keyCv : Digest32) (baseFlag : UInt32)
    (c : CompressionFastLookup.U64Cursor) (blockNo : Nat) (ctrLo ctrHi : UInt32)
    (cv : Digest32) (layer : LayerStack) (ok : Bool) (nRows f : Nat) : U64HashState → Prop
  | .done ok' layer' =>
    ok' = (ok && cursorOk c) ∧
    layer' = CompressionFastLookup.blake3HashU64Blocks keyCv baseFlag f c blockNo
      ctrLo ctrHi cv layer
  | .cont ok' rest bn' lo' hi' cv' layer' =>
    u64ListListLen rest.rows < nRows ∧
    (ok' && cursorOk rest) = (ok && cursorOk c) ∧
    ∃ f', byteListLen (CompressionFastLookup.cursorBytes rest) < 8 * f' ∧
      CompressionFastLookup.blake3HashU64Blocks keyCv baseFlag f c blockNo
        ctrLo ctrHi cv layer =
      CompressionFastLookup.blake3HashU64Blocks keyCv baseFlag f' rest bn' lo' hi'
        cv' layer'

private theorem rowLoopPost_ok_eq {keyCv : Digest32} {baseFlag : UInt32}
    {c : CompressionFastLookup.U64Cursor} {blockNo : Nat} {ctrLo ctrHi : UInt32}
    {cv : Digest32} {layer : LayerStack} {ok : Bool} {nRows f : Nat}
    {c' : CompressionFastLookup.U64Cursor} {blockNo' : Nat} {ctrLo' ctrHi' : UInt32}
    {cv' : Digest32} {layer' : LayerStack} {ok' : Bool} {f' : Nat} {st : U64HashState}
    (hok : (ok' && cursorOk c') = (ok && cursorOk c))
    (hblk : CompressionFastLookup.blake3HashU64Blocks keyCv baseFlag f c blockNo
        ctrLo ctrHi cv layer =
      CompressionFastLookup.blake3HashU64Blocks keyCv baseFlag f' c' blockNo'
        ctrLo' ctrHi' cv' layer')
    (h : rowLoopPost keyCv baseFlag c' blockNo' ctrLo' ctrHi' cv' layer' ok' nRows f' st) :
    rowLoopPost keyCv baseFlag c blockNo ctrLo ctrHi cv layer ok nRows f st := by
  cases st with
  | done o l =>
    simp only [rowLoopPost] at h ⊢
    exact ⟨by rw [h.1, hok], by rw [h.2, ← hblk]⟩
  | cont o r b lo hi v l =>
    simp only [rowLoopPost] at h ⊢
    obtain ⟨hr, ho, f'', hf'', hl⟩ := h
    exact ⟨hr, by rw [ho, hok], f'', hf'', by rw [hblk, hl]⟩

private theorem blake3U64RowLoop_spec (keyCv : Digest32) (baseFlag : UInt32) :
    ∀ (fuelRow : U64List) (c : CompressionFastLookup.U64Cursor) (blockNo : Nat)
      (ctrLo ctrHi : UInt32) (cv : Digest32) (layer : LayerStack) (ok : Bool)
      (nRows f : Nat) {st : U64HashState},
      cursorLexLt c nRows (u64ListLen fuelRow) →
      byteListLen (CompressionFastLookup.cursorBytes c) < 8 * f →
      st = blake3U64RowLoop keyCv baseFlag fuelRow c blockNo ctrLo ctrHi cv layer ok →
      rowLoopPost keyCv baseFlag c blockNo ctrLo ctrHi cv layer ok nRows f st := by
  have hbeq01 : ((0 : Nat) == 1) = false := rfl
  have hbeq11 : ((1 : Nat) == 1) = true := rfl
  intro fuelRow
  induction fuelRow with
  | nil =>
    intro c blockNo ctrLo ctrHi cv layer ok nRows f st hlex hf hst
    rw [blake3U64RowLoop.eq_1] at hst
    subst hst
    have hrows : u64ListListLen c.rows < nRows := by
      rcases hlex with h1 | ⟨_, h2⟩
      · exact h1
      · simp [u64ListLen] at h2
    exact ⟨hrows, rfl, f, hf, rfl⟩
  | cons _ restFuel ih =>
    intro c blockNo ctrLo ctrHi cv layer ok nRows f st hlex hf hst
    cases f with
    | zero => exact False.elim (Nat.not_lt_zero _ hf)
    | succ f0 =>
      rw [blake3U64RowLoop.eq_2] at hst
      by_cases hr : ((CompressionFastLookup.takeU64Block c).rest.found == 1) = true
      · have hlen := CompressionFastLookup.takeU64Block_rest_len c hr
        have hf0 : byteListLen (CompressionFastLookup.cursorBytes
            (CompressionFastLookup.takeU64Block c).rest) < 8 * f0 := by omega
        have hlt := takeU64Block_rest_lex c hr
        have hle : cursorLexLe c nRows (u64ListLen restFuel) := by
          rcases hlex with h1 | ⟨h1, h2⟩
          · exact Or.inl h1
          · simp only [u64ListLen] at h2
            exact Or.inr ⟨h1, by omega⟩
        have hlt' := cursorLexLt_of_lt_le hlt hle
        have hok : ((ok && (takeU64BlockChecked c).ok) &&
            cursorOk (CompressionFastLookup.takeU64Block c).rest) = (ok && cursorOk c) := by
          rw [Bool.and_assoc, ← takeU64BlockChecked_rest, takeU64BlockChecked_ok]
        have hblk2 : CompressionFastLookup.blake3HashU64Blocks keyCv baseFlag (f0 + 1) c blockNo
            ctrLo ctrHi cv layer = _ :=
          CompressionFastLookup.blake3HashU64Blocks.eq_2 keyCv baseFlag c blockNo ctrLo ctrHi cv
            layer f0
        by_cases ha : (blockNo == 15) = true
        · simp only [takeU64BlockChecked_block, takeU64BlockChecked_len, takeU64BlockChecked_rest,
            hr, ha, ↓reduceIte, hbeq01, hbeq11, Bool.false_eq_true] at hst
          simp only [hr, ha, ↓reduceIte, hbeq01, hbeq11, Bool.false_eq_true] at hblk2
          exact rowLoopPost_ok_eq hok hblk2 (ih _ _ _ _ _ _ _ nRows f0 hlt' hf0 hst)
        · simp only [takeU64BlockChecked_block, takeU64BlockChecked_len, takeU64BlockChecked_rest,
            hr, ha, ↓reduceIte, hbeq01, Bool.false_eq_true] at hst
          simp only [hr, ha, ↓reduceIte, hbeq01, Bool.false_eq_true] at hblk2
          exact rowLoopPost_ok_eq hok hblk2 (ih _ _ _ _ _ _ _ nRows f0 hlt' hf0 hst)
      · have hcur : cursorOk (CompressionFastLookup.takeU64Block c).rest = true := by
          simp [cursorOk, hr]
        have hok : (ok && (takeU64BlockChecked c).ok) = (ok && cursorOk c) := by
          have h1 := takeU64BlockChecked_ok c
          rw [takeU64BlockChecked_rest, hcur, Bool.and_true] at h1
          rw [h1]
        simp only [takeU64BlockChecked_block, takeU64BlockChecked_len, takeU64BlockChecked_rest,
          hr, ↓reduceIte, hbeq11, Bool.false_eq_true] at hst
        subst hst
        simp only [rowLoopPost]
        rw [CompressionFastLookup.blake3HashU64Blocks.eq_2]
        simp only [hr, ↓reduceIte, hbeq11, Bool.false_eq_true]
        exact ⟨hok, trivial⟩

private theorem blake3U64RowsLoop_spec (keyCv : Digest32) (baseFlag : UInt32) :
    ∀ (fuelRows : U64ListList) (fuelRow : U64List) (c : CompressionFastLookup.U64Cursor)
      (blockNo : Nat) (ctrLo ctrHi : UInt32) (cv : Digest32) (layer : LayerStack)
      (ok : Bool) (f : Nat),
      u64ListListLen c.rows < u64ListListLen fuelRows →
      u64ListLen c.row < u64ListLen fuelRow →
      byteListLen (CompressionFastLookup.cursorBytes c) < 8 * f →
      (blake3U64RowsLoop keyCv baseFlag fuelRows fuelRow c blockNo ctrLo ctrHi cv layer ok).ok =
        (ok && cursorOk c) ∧
      (blake3U64RowsLoop keyCv baseFlag fuelRows fuelRow c blockNo ctrLo ctrHi cv layer ok).layer =
        CompressionFastLookup.blake3HashU64Blocks keyCv baseFlag f c blockNo
          ctrLo ctrHi cv layer := by
  intro fuelRows
  induction fuelRows with
  | nil =>
    intro _ c _ _ _ _ _ _ _ hrows _ _
    simp [u64ListListLen] at hrows
  | cons _ restRows ih =>
    intro fuelRow c blockNo ctrLo ctrHi cv layer ok f hrows hrow hf
    simp only [u64ListListLen] at hrows
    have hlt : cursorLexLt c (u64ListListLen restRows) (u64ListLen fuelRow) := by
      by_cases hlt' : u64ListListLen c.rows < u64ListListLen restRows
      · exact Or.inl hlt'
      · exact Or.inr ⟨by omega, hrow⟩
    rw [blake3U64RowsLoop.eq_2]
    have hstep := blake3U64RowLoop_spec keyCv baseFlag fuelRow c blockNo ctrLo ctrHi
      cv layer ok (u64ListListLen restRows) f hlt hf rfl
    cases hrl : blake3U64RowLoop keyCv baseFlag fuelRow c blockNo ctrLo ctrHi cv layer ok with
    | done ok' layer' =>
      rw [hrl] at hstep
      exact hstep
    | cont ok' rest bn' lo' hi' cv' layer' =>
      rw [hrl] at hstep
      obtain ⟨hrows', hok, f', hf', hlayer⟩ := hstep
      have hrow' : u64ListLen rest.row < u64ListLen (.cons rest.x rest.row) := by
        simp only [u64ListLen]; omega
      have hrec := ih (.cons rest.x rest.row) rest bn' lo' hi' cv' layer' ok' f' hrows' hrow' hf'
      exact ⟨by rw [hrec.1, hok], by rw [hrec.2, ← hlayer]⟩

/-- The equation through which `v6MerkleLeafHashChecked` compiles to `v6MerkleLeafHashCheckedFused`. -/
theorem v6MerkleLeafHashChecked_eq_fused (rows : U64ListList) :
    StarkWire.v6MerkleLeafHashChecked rows = v6MerkleLeafHashCheckedFused rows := by
  rw [CompressionFastLookup.v6MerkleLeafHashChecked_eq_words]
  unfold v6MerkleLeafHashCheckedFused
  have hstart : CompressionFastLookup.cursorBytes (CompressionFastLookup.u64CursorNext .nil rows) =
      (flattenRowsChecked rows).bytes := by
    rw [CompressionFastLookup.cursorBytes_next]; rfl
  have hlen := CompressionFastLookup.byteListLen_flattenRowsChecked rows
  have hf : byteListLen (CompressionFastLookup.cursorBytes
      (CompressionFastLookup.u64CursorNext .nil rows)) <
      8 * ((CompressionFastLookup.rowsCheckCount rows).count + 1) := by
    rw [hstart, hlen]; omega
  have hrows : u64ListListLen (CompressionFastLookup.u64CursorNext .nil rows).rows <
      u64ListListLen (.cons .nil (CompressionFastLookup.u64CursorNext .nil rows).rows) := by
    simp only [u64ListListLen]; omega
  have hrow : u64ListLen (CompressionFastLookup.u64CursorNext .nil rows).row <
      u64ListLen (.cons (CompressionFastLookup.u64CursorNext .nil rows).x
        (CompressionFastLookup.u64CursorNext .nil rows).row) := by
    simp only [u64ListLen]; omega
  have hspec := blake3U64RowsLoop_spec v6MerkleLeafCv (u32Lit 64)
    (.cons .nil (CompressionFastLookup.u64CursorNext .nil rows).rows)
    (.cons (CompressionFastLookup.u64CursorNext .nil rows).x
      (CompressionFastLookup.u64CursorNext .nil rows).row)
    (CompressionFastLookup.u64CursorNext .nil rows) 0 (u32Lit 0) (u32Lit 0) v6MerkleLeafCv .nil
    true ((CompressionFastLookup.rowsCheckCount rows).count + 1) hrows hrow hf
  have hok : (blake3U64RowsLoop v6MerkleLeafCv (u32Lit 64)
      (.cons .nil (CompressionFastLookup.u64CursorNext .nil rows).rows)
      (.cons (CompressionFastLookup.u64CursorNext .nil rows).x
        (CompressionFastLookup.u64CursorNext .nil rows).row)
      (CompressionFastLookup.u64CursorNext .nil rows) 0 (u32Lit 0) (u32Lit 0) v6MerkleLeafCv .nil
      true).ok = rowsOk rows := by
    rw [hspec.1, Bool.true_and, cursorOk_next]; rfl
  simp only [hok, hspec.2, rowsCheckCount_ok]
  cases rowsOk rows <;> rfl

/-! ### Single-pass VK admission for `verifyBatchWithFloor` -/

structure FactsCache where
  hasLite : Nat
  lite : BoolFacts
  hasFull : Nat
  full : BoolFacts
  deriving BEq, DecidableEq, Repr

structure NatPairCacheOut where
  res : NatPair
  fc : FactsCache
  deriving BEq, DecidableEq, Repr

structure NatCacheOut where
  res : Nat
  fc : FactsCache
  deriving BEq, DecidableEq, Repr

structure OneCircuitRes where
  lookupsOk : Bool
  callPullOk : Bool
  weight : Nat
  hasCanon : Bool
  romWidth : Nat
  forbidStatic : Bool
  forbidDyn : Bool
  hasUnseg : Bool
  deriving BEq, DecidableEq, Repr

structure VkAdmissionRes where
  lookupsOk : Bool
  callPullsOk : Bool
  weights : NatList
  hasCanon : Bool
  forbidStatic : Bool
  forbidDyn : Bool
  romWidths : NatList
  hasUnseg : Bool
  deriving BEq, DecidableEq, Repr

@[circuit_inline]
def getLiteFacts (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (fc : FactsCache) : FactsCache :=
  if fc.hasLite == 1 then fc
  else { fc with hasLite := 1, lite := buildBoolFactsLite nodes nc zeros affsRev }

@[circuit_inline]
def getFullFacts (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (fc : FactsCache) : FactsCache :=
  if fc.hasFull == 1 then fc
  else { fc with hasFull := 1, full := buildBoolFacts nodes nc zeros affsRev }

@[circuit_noinline]
def circuitLanePullsLoopCached (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList)
    (hasF : Nat) (facts : BoolFacts) (fc : FactsCache) (pulls sendSum : Nat) :
    NatPairCacheOut :=
  match lks with
  | .nil => { res := { fst := pulls, snd := sendSum }, fc := fc }
  | .cons lk rest =>
    let mc := affAsConst (priorAff affsRev nc lk.multNode)
    if mc.fst == 1 && glIsZero mc.snd == 1 then
      circuitLanePullsLoopCached nodes nc zeros affsRev rest hasF facts fc pulls sendSum
    else
      let skipCh := match lk.args with
        | .cons a0 _ =>
          let c0 := affAsConst (priorAff affsRev nc a0)
          c0.fst == 1 && glEq c0.snd 1 == 0 && glEq c0.snd 2 == 0
        | .nil => false
      if skipCh then
        circuitLanePullsLoopCached nodes nc zeros affsRev rest hasF facts fc pulls sendSum
      else if mc.fst == 1 && glEq mc.snd 1 == 1 then
        circuitLanePullsLoopCached nodes nc zeros affsRev rest hasF facts fc pulls (sendSum + 1)
      else if nodeIsNegMainCur nodes lk.multNode == 1 then
        circuitLanePullsLoopCached nodes nc zeros affsRev rest hasF facts fc (pulls + 1) sendSum
      else
        let fc1 := if hasF == 1 then fc else getLiteFacts nodes nc zeros affsRev fc
        let lite : NatPair :=
          if hasF == 1 then { fst := 0, snd := 0 }
          else
            let nnL := nodeNonnegUb nodes nc affsRev fc1.lite lk.multNode 32
            { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
        if lite.fst == 1 then
          circuitLanePullsLoopCached nodes nc zeros affsRev rest 0 facts fc1 pulls
            (sendSum + lite.snd)
        else
          let fc2 := if hasF == 1 then fc1 else getFullFacts nodes nc zeros affsRev fc1
          let f2 := if hasF == 1 then facts else fc2.full
          let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
          if nn.fst == 1 then
            circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 pulls (sendSum + nn.snd)
          else
            circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 (pulls + 1) sendSum
termination_by structural lks

@[circuit_noinline]
def circuitUnsegRomLoopCached (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList)
    (hasW curW hasF : Nat) (facts : BoolFacts) (fc : FactsCache) : NatPairCacheOut :=
  match lks with
  | .nil => { res := { fst := hasW, snd := if hasW == 1 then curW else 0 }, fc := fc }
  | .cons lk rest =>
    let hdr : NatPair := match lk.args with
      | .cons a0 (.cons a1 (.cons _ r3)) =>
        let r0 := affAsConst (priorAff affsRev nc a0)
        let r1 := affAsConst (priorAff affsRev nc a1)
        let len := 3 + natListLen r3
        if r0.fst == 1 && r1.fst == 1 && glEq r0.snd 2 == 1 &&
           glEq (glAdd r1.snd 3) len == 1 then { fst := 1, snd := r1.snd }
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 }
    if hdr.fst == 0 || (hasW == 1 && hdr.snd != curW) then
      { res := { fst := 0, snd := 0 }, fc := fc }
    else
      let mc := affAsConst (priorAff affsRev nc lk.multNode)
      if mc.fst == 1 && (glIsZero mc.snd == 1 || glEq mc.snd 1 == 1) then
        { res := { fst := 0, snd := 0 }, fc := fc }
      else if nodeIsNegMainCur nodes lk.multNode == 1 then
        circuitUnsegRomLoopCached nodes nc zeros affsRev rest 1 hdr.snd hasF facts fc
      else
        let fc1 := if hasF == 1 then fc else getLiteFacts nodes nc zeros affsRev fc
        let liteOk : Nat :=
          if hasF == 1 then 0
          else (nodeNonnegUb nodes nc affsRev fc1.lite lk.multNode 32).fst
        if liteOk == 1 then { res := { fst := 0, snd := 0 }, fc := fc1 }
        else
          let fc2 := if hasF == 1 then fc1 else getFullFacts nodes nc zeros affsRev fc1
          let f2 := if hasF == 1 then facts else fc2.full
          let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
          if nn.fst == 1 then { res := { fst := 0, snd := 0 }, fc := fc2 }
          else circuitUnsegRomLoopCached nodes nc zeros affsRev rest 1 hdr.snd 1 f2 fc2
termination_by structural lks

@[circuit_noinline]
def circuitForbiddenMemsegLoopCached (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList)
    (checkDyn hasF : Nat) (facts : BoolFacts) (fc : FactsCache) : NatCacheOut :=
  match lks with
  | .nil => { res := 0, fc := fc }
  | .cons lk rest =>
    let mc := affAsConst (priorAff affsRev nc lk.multNode)
    if mc.fst == 1 && glIsZero mc.snd == 1 then
      circuitForbiddenMemsegLoopCached nodes nc zeros affsRev rest checkDyn hasF facts fc
    else
      match lk.args with
      | .nil => { res := 1, fc := fc }
      | .cons a0 _ =>
        let c0 := affAsConst (priorAff affsRev nc a0)
        if c0.fst == 1 then
          if glEq c0.snd 16 == 1 then { res := 1, fc := fc }
          else circuitForbiddenMemsegLoopCached nodes nc zeros affsRev rest checkDyn hasF facts fc
        else if checkDyn == 0 then
          circuitForbiddenMemsegLoopCached nodes nc zeros affsRev rest checkDyn hasF facts fc
        else
          let fc1 := if hasF == 1 then fc else getFullFacts nodes nc zeros affsRev fc
          let f2 := if hasF == 1 then facts else fc1.full
          let ch := nodeNonnegUb nodes nc affsRev f2 a0 32
          if ch.fst == 1 && fieldLt16 ch.snd == 1 then
            circuitForbiddenMemsegLoopCached nodes nc zeros affsRev rest checkDyn 1 f2 fc1
          else { res := 1, fc := fc1 }
termination_by structural lks

@[circuit_noinline]
def circuitUnsegRomLksLoopCached (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList)
    (hasF : Nat) (facts : BoolFacts) (fc : FactsCache) (romSendSum : Nat) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    match lk.args with
    | .nil => 1
    | .cons a0 _ =>
      let mc := affAsConst (priorAff affsRev nc lk.multNode)
      if mc.fst == 1 && glIsZero mc.snd == 1 then
        circuitUnsegRomLksLoopCached nodes nc zeros affsRev rest hasF facts fc romSendSum
      else
        let chAff := priorAff affsRev nc a0
        let c0 := affAsConst chAff
        if c0.fst == 1 && glEq c0.snd 2 == 0 then
          circuitUnsegRomLksLoopCached nodes nc zeros affsRev rest hasF facts fc romSendSum
        else if mc.fst == 1 && glEq mc.snd 1 == 1 then
          let s1 := romSendSum + 1
          if fieldLeU24 s1 == 1 then
            circuitUnsegRomLksLoopCached nodes nc zeros affsRev rest hasF facts fc s1
          else 1
        else
          let fc1 :=
            if hasF == 0 && c0.fst == 1 then getLiteFacts nodes nc zeros affsRev fc else fc
          let lite : NatPair :=
            if hasF == 0 && c0.fst == 1 then
              let nnL := nodeNonnegUb nodes nc affsRev fc1.lite lk.multNode 32
              let s1L := romSendSum + nnL.snd
              { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
            else { fst := 0, snd := 0 }
          if lite.fst == 1 then
            circuitUnsegRomLksLoopCached nodes nc zeros affsRev rest 0 facts fc1 lite.snd
          else
            let fc2 := if hasF == 1 then fc1 else getFullFacts nodes nc zeros affsRev fc1
            let f2 := if hasF == 1 then facts else fc2.full
            let chIsBool :=
              if c0.fst == 1 then false
              else match chAff with
                | .some cc ct =>
                  let b := affNonnegUb f2 cc ct
                  b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                | .none => false
            if chIsBool then
              circuitUnsegRomLksLoopCached nodes nc zeros affsRev rest 1 f2 fc2 romSendSum
            else
              let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
              let s1 := romSendSum + nn.snd
              if nn.fst == 1 && fieldLeU24 s1 == 1 then
                circuitUnsegRomLksLoopCached nodes nc zeros affsRev rest 1 f2 fc2 s1
              else 1
termination_by structural lks

@[circuit_noinline]
def analyzeOneVkCircuit (c : SysCircuit) (checkUnseg : Bool) : OneCircuitRes :=
  let lOk : Bool := if sysLookupListLen c.lookups < 16777216 then true else false
  match c.lookups with
  | .nil =>
    { lookupsOk := lOk, callPullOk := true, weight := 1,
      hasCanon := false, romWidth := 0,
      forbidStatic := false, forbidDyn := false, hasUnseg := false }
  | .cons _ _ =>
    let affsRev := buildAffs c.nodes .nil 0
    let mw := circuitMemsegWidth c affsRev
    if mw.fst == 1 then
      let k := romLanesOf mw.snd
      let wt :=
        if sysLookupListLen c.lookups == k + 2 && c.mainWidth == 1 + k * (mw.snd + 2) then k else 1
      { lookupsOk := lOk, callPullOk := true, weight := wt,
        hasCanon := true, romWidth := mw.snd,
        forbidStatic := false, forbidDyn := false, hasUnseg := false }
    else
      let fc0 : FactsCache :=
        { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts }
      let lpOut := circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros affsRev c.lookups
        0 emptyBoolFacts fc0 0 0
      let raw := lpOut.res.fst + overflowWeightOf lpOut.res.snd
      let wFn := callPullWeight raw
      let cpOk := wFn != 0
      let urOut : NatPairCacheOut :=
        if c.prepHeight == 0 then
          circuitUnsegRomLoopCached c.nodes c.nodeCount c.zeros affsRev c.lookups
            0 0 0 emptyBoolFacts lpOut.fc
        else { res := { fst := 0, snd := 0 }, fc := lpOut.fc }
      let wt :=
        if c.prepHeight == 0 && urOut.res.fst == 1 then
          let k := romLanesOf urOut.res.snd
          if sysLookupListLen c.lookups == k && c.mainWidth == 1 + k * (urOut.res.snd + 2) then
            if k < wFn then wFn else k
          else wFn
        else wFn
      let fms0 :=
        circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros affsRev c.lookups 0 0 emptyBoolFacts
      let fms1 :=
        circuitForbiddenMemsegLoopCached c.nodes c.nodeCount c.zeros affsRev c.lookups
          1 0 emptyBoolFacts urOut.fc
      let unseg :=
        if checkUnseg then
          let prepMain :=
            if c.prepHeight == 0 then 0
            else lookupsRefMainArg (buildRefsMain c.nodes .nil 0) c.nodeCount c.lookups
          if prepMain == 1 then true
          else if fms1.res == 1 then true
          else circuitUnsegRomLksLoopCached c.nodes c.nodeCount c.zeros affsRev c.lookups
            0 emptyBoolFacts fms1.fc 0 == 1
        else false
      { lookupsOk := lOk, callPullOk := cpOk, weight := wt,
        hasCanon := false, romWidth := 0,
        forbidStatic := fms0 == 1, forbidDyn := fms1.res == 1, hasUnseg := unseg }

@[circuit_noinline]
def analyzeVkCircuits (circuits : SysCircuitList) (checkUnseg : Bool) : VkAdmissionRes :=
  match circuits with
  | .nil =>
    { lookupsOk := true, callPullsOk := true, weights := .nil,
      hasCanon := false, forbidStatic := false, forbidDyn := false,
      romWidths := .nil, hasUnseg := false }
  | .cons c rest =>
    let tail := analyzeVkCircuits rest checkUnseg
    let one := analyzeOneVkCircuit c checkUnseg
    let rw :=
      if one.hasCanon then
        if natInList tail.romWidths one.romWidth == 1 then tail.romWidths
        else .cons one.romWidth tail.romWidths
      else tail.romWidths
    { lookupsOk := one.lookupsOk && tail.lookupsOk
      callPullsOk := one.callPullOk && tail.callPullsOk
      weights := .cons one.weight tail.weights
      hasCanon := one.hasCanon || tail.hasCanon
      forbidStatic := one.forbidStatic || tail.forbidStatic
      forbidDyn := one.forbidDyn || tail.forbidDyn
      romWidths := rw
      hasUnseg := one.hasUnseg || tail.hasUnseg }
termination_by structural circuits

@[circuit_noinline]
def verifyBatchWithFloorFused (enforceFloor : Nat) (sys : SysKey) (batch : BatchProof) :
    VerifyBatchOut :=
  let bad : VerifyBatchOut := { ok := 0, claims := .nil }
  let numShards := shardHeaderListLen batch.headers
  if numShards == 0 || numShards > 65536 then bad
  else if shardProofListLen batch.proofs != numShards then bad
  else
    let adm := analyzeVkCircuits sys.circuits (numShards != 1)
    if !adm.lookupsOk then bad
    else if !adm.callPullsOk then bad
    else if batchRowsOk adm.weights batch.headers 0 == 0 then bad
    else if rowBudgetOkWithFloor enforceFloor sys batch.headers == 0 then bad
    else if assertClosurePairs batch.messages u64Zero u64Zero 0 == 0 then bad
    else if (if adm.hasCanon then adm.forbidDyn else adm.forbidStatic) then bad
    else
      let cw := assertClosureWidthsLoop batch.messages adm.romWidths 0
      if cw.fst == 0 || cw.snd > numShards * natListLen adm.romWidths then bad
      else if adm.hasUnseg then bad
      else
        let bch := batchChallenges sys batch.headers batch.messages batch.pinned
        if bch.ok == 0 then bad
        else
          let mAcc := messagesAcc extZero batch.messages bch.lch bch.fch
          if mAcc.ok == 0 then bad
          else
            let total := verifyShardsWithFloor enforceFloor sys batch.headers batch.proofs
              batch.pinned 0 bch.input bch.lch bch.fch bch.z0 mAcc.lastAcc
            if total.ok == 0 || extIsZero total.lastAcc == 0 then bad
            else { ok := 1, claims := batchClaims batch.headers }

private def FactsCacheOk (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (fc : FactsCache) : Prop :=
  (fc.hasLite == 1 → fc.lite = buildBoolFactsLite nodes nc zeros affsRev) ∧
  (fc.hasFull == 1 → fc.full = buildBoolFacts nodes nc zeros affsRev)

private theorem getLiteFacts_spec (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (fc : FactsCache)
    (hfc : FactsCacheOk nodes nc zeros affsRev fc) :
    (getLiteFacts nodes nc zeros affsRev fc).lite = buildBoolFactsLite nodes nc zeros affsRev ∧
    FactsCacheOk nodes nc zeros affsRev (getLiteFacts nodes nc zeros affsRev fc) := by
  unfold getLiteFacts
  split
  · rename_i h
    exact ⟨hfc.1 h, hfc⟩
  · exact ⟨rfl, ⟨fun _ => rfl, hfc.2⟩⟩

private theorem getFullFacts_spec (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (fc : FactsCache)
    (hfc : FactsCacheOk nodes nc zeros affsRev fc) :
    (getFullFacts nodes nc zeros affsRev fc).full = buildBoolFacts nodes nc zeros affsRev ∧
    FactsCacheOk nodes nc zeros affsRev (getFullFacts nodes nc zeros affsRev fc) := by
  unfold getFullFacts
  split
  · rename_i h
    exact ⟨hfc.2 h, hfc⟩
  · exact ⟨rfl, ⟨hfc.1, fun _ => rfl⟩⟩

private theorem circuitLanePullsLoopCached_spec
    (nodes : SysNodeList) (nc : Nat) (zeros : NatList) (affsRev : OptAffList)
    (lks : SysLookupList) :
    ∀ (hasF : Nat) (facts : BoolFacts) (fc : FactsCache) (pulls sendSum : Nat),
      FactsCacheOk nodes nc zeros affsRev fc →
      (circuitLanePullsLoopCached nodes nc zeros affsRev lks hasF facts fc pulls sendSum).res =
        circuitLanePullsLoop nodes nc zeros affsRev lks hasF facts pulls sendSum ∧
      FactsCacheOk nodes nc zeros affsRev
        (circuitLanePullsLoopCached nodes nc zeros affsRev lks hasF facts fc pulls sendSum).fc := by
  have h01 : ((0 : Nat) == 1) = false := rfl
  induction lks with
  | nil =>
    intro _ _ _ _ _ hfc
    exact ⟨rfl, hfc⟩
  | cons lk rest ih =>
    intro hasF facts fc pulls sendSum hfc
    rw [circuitLanePullsLoopCached.eq_2, circuitLanePullsLoop.eq_2]
    dsimp only
    by_cases h1 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
        glIsZero (affAsConst (priorAff affsRev nc lk.multNode)).snd == 1) = true
    · simp only [h1, ↓reduceIte]; exact ih _ _ _ _ _ hfc
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have finishNoSkip :
          (if ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
                glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true then
             circuitLanePullsLoopCached nodes nc zeros affsRev rest hasF facts fc pulls (sendSum + 1)
           else if (nodeIsNegMainCur nodes lk.multNode == 1) = true then
             circuitLanePullsLoopCached nodes nc zeros affsRev rest hasF facts fc (pulls + 1) sendSum
           else
             let fc1 := if hasF == 1 then fc else getLiteFacts nodes nc zeros affsRev fc
             let lite : NatPair :=
               if hasF == 1 then { fst := 0, snd := 0 }
               else
                 let nnL := nodeNonnegUb nodes nc affsRev fc1.lite lk.multNode 32
                 { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
             if lite.fst == 1 then
               circuitLanePullsLoopCached nodes nc zeros affsRev rest 0 facts fc1 pulls
                 (sendSum + lite.snd)
             else
               let fc2 := if hasF == 1 then fc1 else getFullFacts nodes nc zeros affsRev fc1
               let f2 := if hasF == 1 then facts else fc2.full
               let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
               if nn.fst == 1 then
                 circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 pulls
                   (sendSum + nn.snd)
               else
                 circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 (pulls + 1)
                   sendSum).res =
          (if ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
                glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true then
             circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts pulls (sendSum + 1)
           else if (nodeIsNegMainCur nodes lk.multNode == 1) = true then
             circuitLanePullsLoop nodes nc zeros affsRev rest hasF facts (pulls + 1) sendSum
           else
             let lite : NatPair :=
               if hasF == 1 then { fst := 0, snd := 0 }
               else
                 let fl := buildBoolFactsLite nodes nc zeros affsRev
                 let nnL := nodeNonnegUb nodes nc affsRev fl lk.multNode 32
                 { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
             if lite.fst == 1 then
               circuitLanePullsLoop nodes nc zeros affsRev rest 0 facts pulls (sendSum + lite.snd)
             else
               let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
               let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
               if nn.fst == 1 then
                 circuitLanePullsLoop nodes nc zeros affsRev rest 1 f2 pulls (sendSum + nn.snd)
               else
                 circuitLanePullsLoop nodes nc zeros affsRev rest 1 f2 (pulls + 1) sendSum) ∧
          FactsCacheOk nodes nc zeros affsRev
            (if ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
                  glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true then
               circuitLanePullsLoopCached nodes nc zeros affsRev rest hasF facts fc pulls
                 (sendSum + 1)
             else if (nodeIsNegMainCur nodes lk.multNode == 1) = true then
               circuitLanePullsLoopCached nodes nc zeros affsRev rest hasF facts fc (pulls + 1)
                 sendSum
             else
               let fc1 := if hasF == 1 then fc else getLiteFacts nodes nc zeros affsRev fc
               let lite : NatPair :=
                 if hasF == 1 then { fst := 0, snd := 0 }
                 else
                   let nnL := nodeNonnegUb nodes nc affsRev fc1.lite lk.multNode 32
                   { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
               if lite.fst == 1 then
                 circuitLanePullsLoopCached nodes nc zeros affsRev rest 0 facts fc1 pulls
                   (sendSum + lite.snd)
               else
                 let fc2 := if hasF == 1 then fc1 else getFullFacts nodes nc zeros affsRev fc1
                 let f2 := if hasF == 1 then facts else fc2.full
                 let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
                 if nn.fst == 1 then
                   circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 pulls
                     (sendSum + nn.snd)
                 else
                   circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 (pulls + 1)
                     sendSum).fc := by
        dsimp only
        by_cases h3 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
            glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true
        · simp only [h3, ↓reduceIte]; exact ih _ _ _ _ _ hfc
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (nodeIsNegMainCur nodes lk.multNode == 1) = true
          · simp only [h4, ↓reduceIte]; exact ih _ _ _ _ _ hfc
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            by_cases hf : (hasF == 1) = true
            · simp only [hf, h01, Bool.false_eq_true, ↓reduceIte]
              by_cases hnn : ((nodeNonnegUb nodes nc affsRev facts lk.multNode 32).fst == 1) = true
              · simp only [hnn, ↓reduceIte]; exact ih _ _ _ _ _ hfc
              · simp only [hnn, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _ _ _ hfc
            · simp only [hf, Bool.false_eq_true, ↓reduceIte]
              have hlite := getLiteFacts_spec nodes nc zeros affsRev fc hfc
              rw [hlite.1]
              by_cases hlo :
                  ((nodeNonnegUb nodes nc affsRev (buildBoolFactsLite nodes nc zeros affsRev)
                      lk.multNode 32).fst *
                    fieldLeU24 (sendSum +
                      (nodeNonnegUb nodes nc affsRev (buildBoolFactsLite nodes nc zeros affsRev)
                        lk.multNode 32).snd) == 1) = true
              · simp only [hlo, ↓reduceIte]; exact ih _ _ _ _ _ hlite.2
              · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
                have hfull := getFullFacts_spec nodes nc zeros affsRev _ hlite.2
                rw [hfull.1]
                by_cases hnn :
                    ((nodeNonnegUb nodes nc affsRev (buildBoolFacts nodes nc zeros affsRev)
                        lk.multNode 32).fst == 1) = true
                · simp only [hnn, ↓reduceIte]; exact ih _ _ _ _ _ hfull.2
                · simp only [hnn, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _ _ _ hfull.2
      cases lk.args with
      | nil =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact finishNoSkip
      | cons a0 _ =>
        dsimp only
        by_cases hskip : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
            glEq (affAsConst (priorAff affsRev nc a0)).snd 1 == 0 &&
            glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = true
        · simp only [hskip, ↓reduceIte]; exact ih _ _ _ _ _ hfc
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]; exact finishNoSkip

private theorem circuitUnsegRomLoopCached_spec
    (nodes : SysNodeList) (nc : Nat) (zeros : NatList) (affsRev : OptAffList)
    (lks : SysLookupList) :
    ∀ (hasW curW hasF : Nat) (facts : BoolFacts) (fc : FactsCache),
      FactsCacheOk nodes nc zeros affsRev fc →
      (circuitUnsegRomLoopCached nodes nc zeros affsRev lks hasW curW hasF facts fc).res =
        circuitUnsegRomLoop nodes nc zeros affsRev lks hasW curW hasF facts ∧
      FactsCacheOk nodes nc zeros affsRev
        (circuitUnsegRomLoopCached nodes nc zeros affsRev lks hasW curW hasF facts fc).fc := by
  have h01 : ((0 : Nat) == 1) = false := rfl
  induction lks with
  | nil =>
    intro _ _ _ _ _ hfc
    exact ⟨rfl, hfc⟩
  | cons lk rest ih =>
    intro hasW curW hasF facts fc hfc
    rw [circuitUnsegRomLoopCached.eq_2, circuitUnsegRomLoop.eq_2]
    cases lk.args with
    | nil => exact ⟨rfl, hfc⟩
    | cons a0 r1 =>
      cases r1 with
      | nil => exact ⟨rfl, hfc⟩
      | cons a1 r2 =>
        cases r2 with
        | nil => exact ⟨rfl, hfc⟩
        | cons a2 r3 =>
          dsimp only
          by_cases hhdr :
              ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
                (affAsConst (priorAff affsRev nc a1)).fst == 1 &&
                glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 1 &&
                glEq (glAdd (affAsConst (priorAff affsRev nc a1)).snd 3) (3 + natListLen r3) == 1)
                = true
          · simp only [hhdr, ↓reduceIte]
            by_cases h1 : ((1 : Nat) == 0 || (hasW == 1 &&
                (affAsConst (priorAff affsRev nc a1)).snd != curW)) = true
            · simp only [h1, ↓reduceIte]; exact ⟨trivial, hfc⟩
            · simp only [h1, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
                  (glIsZero (affAsConst (priorAff affsRev nc lk.multNode)).snd == 1 ||
                    glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1)) = true
              · simp only [h2, ↓reduceIte]; exact ⟨trivial, hfc⟩
              · simp only [h2, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : (nodeIsNegMainCur nodes lk.multNode == 1) = true
                · simp only [h3, ↓reduceIte]; exact ih _ _ _ _ _ hfc
                · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                  by_cases hf : (hasF == 1) = true
                  · simp only [hf, h01, Bool.false_eq_true, ↓reduceIte]
                    by_cases hnn :
                        ((nodeNonnegUb nodes nc affsRev facts lk.multNode 32).fst == 1) = true
                    · simp only [hnn, ↓reduceIte]; exact ⟨trivial, hfc⟩
                    · simp only [hnn, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _ _ _ hfc
                  · simp only [hf, Bool.false_eq_true, ↓reduceIte]
                    have hlite := getLiteFacts_spec nodes nc zeros affsRev fc hfc
                    rw [hlite.1]
                    by_cases hlo :
                        ((nodeNonnegUb nodes nc affsRev
                            (buildBoolFactsLite nodes nc zeros affsRev) lk.multNode 32).fst == 1)
                          = true
                    · simp only [hlo, ↓reduceIte]; exact ⟨trivial, hlite.2⟩
                    · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
                      have hfull := getFullFacts_spec nodes nc zeros affsRev _ hlite.2
                      rw [hfull.1]
                      by_cases hnn :
                          ((nodeNonnegUb nodes nc affsRev (buildBoolFacts nodes nc zeros affsRev)
                              lk.multNode 32).fst == 1) = true
                      · simp only [hnn, ↓reduceIte]; exact ⟨trivial, hfull.2⟩
                      · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
                        exact ih _ _ _ _ _ hfull.2
          · simp only [hhdr, Bool.false_eq_true, ↓reduceIte]
            exact ⟨rfl, hfc⟩

private theorem circuitForbiddenMemsegLoopCached_spec
    (nodes : SysNodeList) (nc : Nat) (zeros : NatList) (affsRev : OptAffList)
    (lks : SysLookupList) :
    ∀ (checkDyn hasF : Nat) (facts : BoolFacts) (fc : FactsCache),
      FactsCacheOk nodes nc zeros affsRev fc →
      (circuitForbiddenMemsegLoopCached nodes nc zeros affsRev lks checkDyn hasF facts fc).res =
        circuitForbiddenMemsegLoop nodes nc zeros affsRev lks checkDyn hasF facts ∧
      FactsCacheOk nodes nc zeros affsRev
        (circuitForbiddenMemsegLoopCached nodes nc zeros affsRev lks checkDyn hasF facts fc).fc := by
  induction lks with
  | nil =>
    intro _ _ _ _ hfc
    exact ⟨rfl, hfc⟩
  | cons lk rest ih =>
    intro checkDyn hasF facts fc hfc
    rw [circuitForbiddenMemsegLoopCached.eq_2, circuitForbiddenMemsegLoop.eq_2]
    dsimp only
    split
    · exact ih _ _ _ _ hfc
    · cases lk.args with
      | nil => exact ⟨rfl, hfc⟩
      | cons a0 _ =>
        dsimp only
        split
        · split
          · exact ⟨rfl, hfc⟩
          · exact ih _ _ _ _ hfc
        · split
          · exact ih _ _ _ _ hfc
          · by_cases hf : (hasF == 1) = true
            · simp only [hf, ↓reduceIte]
              split
              · exact ih _ _ _ _ hfc
              · exact ⟨rfl, hfc⟩
            · simp only [hf, Bool.false_eq_true, ↓reduceIte]
              have hfull := getFullFacts_spec nodes nc zeros affsRev fc hfc
              rw [hfull.1]
              split
              · exact ih _ _ _ _ hfull.2
              · exact ⟨rfl, hfull.2⟩

private theorem circuitUnsegRomLksLoopCached_spec
    (nodes : SysNodeList) (nc : Nat) (zeros : NatList) (affsRev : OptAffList)
    (lks : SysLookupList) :
    ∀ (hasF : Nat) (facts : BoolFacts) (fc : FactsCache) (romSendSum : Nat),
      FactsCacheOk nodes nc zeros affsRev fc →
      circuitUnsegRomLksLoopCached nodes nc zeros affsRev lks hasF facts fc romSendSum =
        circuitUnsegRomLksLoop nodes nc zeros affsRev lks hasF facts romSendSum := by
  have h01 : ((0 : Nat) == 1) = false := rfl
  induction lks with
  | nil =>
    intro _ _ _ _ _
    rfl
  | cons lk rest ih =>
    intro hasF facts fc romSendSum hfc
    rw [circuitUnsegRomLksLoopCached.eq_2, circuitUnsegRomLksLoop.eq_2]
    cases lk.args with
    | nil => rfl
    | cons a0 _ =>
      dsimp only
      by_cases h1 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk.multNode)).snd == 1) = true
      · simp only [h1, ↓reduceIte]; exact ih _ _ _ _ hfc
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
            glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = true
        · simp only [h2, ↓reduceIte]; exact ih _ _ _ _ hfc
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
              glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true
          · simp only [h3, ↓reduceIte]
            by_cases h3b : (fieldLeU24 (romSendSum + 1) == 1) = true
            · simp only [h3b, ↓reduceIte]; exact ih _ _ _ _ hfc
            · simp only [h3b, Bool.false_eq_true, ↓reduceIte]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            have finishFull : ∀ (fc1 : FactsCache),
                FactsCacheOk nodes nc zeros affsRev fc1 →
                (let fc2 := if hasF == 1 then fc1 else getFullFacts nodes nc zeros affsRev fc1
                 let f2 := if hasF == 1 then facts else fc2.full
                 let chIsBool :=
                   if (affAsConst (priorAff affsRev nc a0)).fst == 1 then false
                   else match priorAff affsRev nc a0 with
                     | .some cc ct =>
                       let b := affNonnegUb f2 cc ct
                       b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                     | .none => false
                 if chIsBool then
                   circuitUnsegRomLksLoopCached nodes nc zeros affsRev rest 1 f2 fc2 romSendSum
                 else
                   let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
                   let s1 := romSendSum + nn.snd
                   if nn.fst == 1 && fieldLeU24 s1 == 1 then
                     circuitUnsegRomLksLoopCached nodes nc zeros affsRev rest 1 f2 fc2 s1
                   else 1) =
                (let f2 := if hasF == 1 then facts else buildBoolFacts nodes nc zeros affsRev
                 let chIsBool :=
                   if (affAsConst (priorAff affsRev nc a0)).fst == 1 then false
                   else match priorAff affsRev nc a0 with
                     | .some cc ct =>
                       let b := affNonnegUb f2 cc ct
                       b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                     | .none => false
                 if chIsBool then
                   circuitUnsegRomLksLoop nodes nc zeros affsRev rest 1 f2 romSendSum
                 else
                   let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
                   let s1 := romSendSum + nn.snd
                   if nn.fst == 1 && fieldLeU24 s1 == 1 then
                     circuitUnsegRomLksLoop nodes nc zeros affsRev rest 1 f2 s1
                   else 1) := by
              intro fc1 hfc1
              dsimp only
              by_cases hf : (hasF == 1) = true
              · simp only [hf, ↓reduceIte]
                by_cases hcb : (if (affAsConst (priorAff affsRev nc a0)).fst == 1 then false
                    else match priorAff affsRev nc a0 with
                      | .some cc ct =>
                        let b := affNonnegUb facts cc ct
                        b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                      | .none => false) = true
                · simp only [hcb, ↓reduceIte]; exact ih _ _ _ _ hfc1
                · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
                  by_cases hnn :
                      ((nodeNonnegUb nodes nc affsRev facts lk.multNode 32).fst == 1 &&
                        fieldLeU24 (romSendSum +
                          (nodeNonnegUb nodes nc affsRev facts lk.multNode 32).snd) == 1) = true
                  · simp only [hnn, ↓reduceIte]; exact ih _ _ _ _ hfc1
                  · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
              · simp only [hf, Bool.false_eq_true, ↓reduceIte]
                have hfull := getFullFacts_spec nodes nc zeros affsRev fc1 hfc1
                rw [hfull.1]
                by_cases hcb : (if (affAsConst (priorAff affsRev nc a0)).fst == 1 then false
                    else match priorAff affsRev nc a0 with
                      | .some cc ct =>
                        let b := affNonnegUb (buildBoolFacts nodes nc zeros affsRev) cc ct
                        b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                      | .none => false) = true
                · simp only [hcb, ↓reduceIte]; exact ih _ _ _ _ hfull.2
                · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
                  by_cases hnn :
                      ((nodeNonnegUb nodes nc affsRev (buildBoolFacts nodes nc zeros affsRev)
                          lk.multNode 32).fst == 1 &&
                        fieldLeU24 (romSendSum +
                          (nodeNonnegUb nodes nc affsRev (buildBoolFacts nodes nc zeros affsRev)
                            lk.multNode 32).snd) == 1) = true
                  · simp only [hnn, ↓reduceIte]; exact ih _ _ _ _ hfull.2
                  · simp only [hnn, Bool.false_eq_true, ↓reduceIte]
            by_cases hcond : ((hasF == 0) && ((affAsConst (priorAff affsRev nc a0)).fst == 1)) = true
            · simp only [hcond, ↓reduceIte]
              have hlite := getLiteFacts_spec nodes nc zeros affsRev fc hfc
              rw [hlite.1]
              by_cases hlo :
                  ((nodeNonnegUb nodes nc affsRev (buildBoolFactsLite nodes nc zeros affsRev)
                      lk.multNode 32).fst *
                    fieldLeU24 (romSendSum +
                      (nodeNonnegUb nodes nc affsRev (buildBoolFactsLite nodes nc zeros affsRev)
                        lk.multNode 32).snd) == 1) = true
              · simp only [hlo, ↓reduceIte]; exact ih _ _ _ _ hlite.2
              · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
                exact finishFull _ hlite.2
            · simp only [hcond, h01, Bool.false_eq_true, ↓reduceIte]
              exact finishFull fc hfc

private theorem analyzeVkCircuits_spec (circuits : SysCircuitList) (checkUnseg : Bool) :
    let adm := analyzeVkCircuits circuits checkUnseg
    lookupsCountOk circuits = (if adm.lookupsOk then 1 else 0) ∧
    circuitCallPullsOk circuits = (if adm.callPullsOk then 1 else 0) ∧
    circuitRowWeights circuits = adm.weights ∧
    sysHasCanonRom circuits = (if adm.hasCanon then 1 else 0) ∧
    sysHasForbiddenMemsegLoop circuits 0 = (if adm.forbidStatic then 1 else 0) ∧
    sysHasForbiddenMemsegLoop circuits 1 = (if adm.forbidDyn then 1 else 0) ∧
    systemRomWidths circuits = adm.romWidths ∧
    (checkUnseg && sysHasUnsegmentedRom circuits) = adm.hasUnseg := by
  induction circuits with
  | nil =>
    simp [analyzeVkCircuits, lookupsCountOk, circuitCallPullsOk, circuitRowWeights,
      sysHasCanonRom, sysHasForbiddenMemsegLoop, systemRomWidths, sysHasUnsegmentedRom]
  | cons c rest ih =>
    obtain ⟨hlk, hcp, hwt, hcan, hfs, hfd, hrw, hun⟩ := ih
    rw [analyzeVkCircuits.eq_2, lookupsCountOk.eq_2, circuitCallPullsOk.eq_2,
      circuitRowWeights.eq_2, sysHasCanonRom.eq_2, sysHasForbiddenMemsegLoop.eq_2,
      sysHasForbiddenMemsegLoop.eq_2, systemRomWidths.eq_2, sysHasUnsegmentedRom.eq_2]
    dsimp only
    rw [hlk, hcp, hwt, hcan, hfs, hfd, hrw]
    unfold analyzeOneVkCircuit circuitHasUnsegmentedRom
    cases hcl : c.lookups with
    | nil =>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hlen : sysLookupListLen .nil < 16777216 <;> simp [hlen]
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp only [Bool.false_or]; exact hun
    | cons lk0 lkr =>
      by_cases hmw : ((circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst == 1) = true
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · by_cases hlen : sysLookupListLen (.cons lk0 lkr) < 16777216
          · simp [hmw, hlen]
          · simp [hmw, hlen]
        · simp [hmw]
        · simp [hmw]
        · simp [hmw]
        · simp [hmw]
        · simp [hmw]
        · simp [hmw]
        · simp only [hmw, ↓reduceIte, Bool.false_or]; exact hun
      · simp only [hmw, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
        have hfc0 : FactsCacheOk c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
            { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts } :=
          ⟨by simp, by simp⟩
        have hlp := circuitLanePullsLoopCached_spec c.nodes c.nodeCount c.zeros
          (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 emptyBoolFacts _ 0 0 hfc0
        rw [hlp.1]
        have hurFc : FactsCacheOk c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
            (if c.prepHeight == 0 then
              circuitUnsegRomLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 0 0 emptyBoolFacts
                (circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                  (.cons lk0 lkr) 0 emptyBoolFacts
                  { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts }
                  0 0).fc
             else
              { res := { fst := 0, snd := 0 },
                fc := (circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros
                  (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 emptyBoolFacts
                  { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts }
                  0 0).fc }).fc := by
          split
          · exact (circuitUnsegRomLoopCached_spec c.nodes c.nodeCount c.zeros
              (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 0 0 emptyBoolFacts _ hlp.2).2
          · exact hlp.2
        have hurRes :
            (if c.prepHeight == 0 then
              circuitUnsegRomLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 0 0 emptyBoolFacts
                (circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                  (.cons lk0 lkr) 0 emptyBoolFacts
                  { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts }
                  0 0).fc
             else
              { res := { fst := 0, snd := 0 },
                fc := (circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros
                  (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 emptyBoolFacts
                  { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts }
                  0 0).fc }).res =
            (if c.prepHeight == 0 then
              circuitUnsegRomLoop c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 0 0 emptyBoolFacts
             else { fst := 0, snd := 0 }) := by
          split
          · exact (circuitUnsegRomLoopCached_spec c.nodes c.nodeCount c.zeros
              (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 0 0 emptyBoolFacts _ hlp.2).1
          · rfl
        have hfms1 := circuitForbiddenMemsegLoopCached_spec c.nodes c.nodeCount c.zeros
          (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 1 0 emptyBoolFacts _ hurFc
        rw [hfms1.1]
        have hul := circuitUnsegRomLksLoopCached_spec c.nodes c.nodeCount c.zeros
          (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 emptyBoolFacts _ 0 hfms1.2
        rw [hul]
        refine ⟨?_, ?_, ?_, trivial, ?_, ?_, trivial, ?_⟩
        · by_cases hlen : sysLookupListLen (.cons lk0 lkr) < 16777216 <;> simp [hlen]
        · cases hcz : (callPullWeight ((circuitLanePullsLoop c.nodes c.nodeCount c.zeros
              (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 emptyBoolFacts 0 0).fst +
              overflowWeightOf (circuitLanePullsLoop c.nodes c.nodeCount c.zeros
                (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 emptyBoolFacts 0 0).snd) == 0) <;>
            simp [bne, hcz]
        · congr 1
          rw [hurRes]
          by_cases hph : (c.prepHeight == 0) = true
          · simp only [hph, Bool.true_and, ↓reduceIte]
          · simp only [hph, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        · cases (circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros
              (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 0 emptyBoolFacts == 1) <;> simp
        · cases (circuitForbiddenMemsegLoop c.nodes c.nodeCount c.zeros
              (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 1 0 emptyBoolFacts == 1) <;> simp
        · cases checkUnseg
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            exact hun
          · simp only [Bool.true_and, ↓reduceIte]
            rw [← hun]
            simp only [Bool.true_and]

/-- The equation through which `verifyBatchWithFloor` compiles to `verifyBatchWithFloorFused`. -/
theorem verifyBatchWithFloor_eq_fused (enforceFloor : Nat) (sys : SysKey) (batch : BatchProof) :
    CompressWrapPure.verifyBatchWithFloor enforceFloor sys batch =
      verifyBatchWithFloorFused enforceFloor sys batch := by
  unfold CompressWrapPure.verifyBatchWithFloor verifyBatchWithFloorFused
  dsimp only
  let numShards := shardHeaderListLen batch.headers
  obtain ⟨hlk, hcp, hwt, hcan, hfs, hfd, hrw, hun⟩ :=
    analyzeVkCircuits_spec sys.circuits (numShards != 1)
  let adm := analyzeVkCircuits sys.circuits (numShards != 1)
  have hNoForb :
      (assertNoForbiddenMemseg sys.circuits == 0) =
      (if adm.hasCanon then adm.forbidDyn else adm.forbidStatic) := by
    change ((if sysHasForbiddenMemsegLoop sys.circuits (sysHasCanonRom sys.circuits) == 0 then 1 else 0) == 0) = (if adm.hasCanon then adm.forbidDyn else adm.forbidStatic)
    rw [hcan]
    cases adm.hasCanon
    · simp only [Bool.false_eq_true, ↓reduceIte, hfs]
      cases adm.forbidStatic <;> rfl
    · simp only [↓reduceIte, hfd]
      cases adm.forbidDyn <;> rfl
  have hUnseg :
      (assertUnsegmentedRomShardsOk sys.circuits batch.headers == 0) = adm.hasUnseg := by
    change ((if numShards == 1 then 1 else if sysHasUnsegmentedRom sys.circuits then 0 else 1) == 0) = adm.hasUnseg
    rw [← hun]
    cases h1 : (numShards == 1)
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, bne, Bool.not_false, Bool.true_and]
      cases sysHasUnsegmentedRom sys.circuits <;> rfl
    · simp [bne, h1]
  have hlk0 : (lookupsCountOk sys.circuits == 0) = !adm.lookupsOk := by
    rw [hlk]; cases adm.lookupsOk <;> rfl
  have hcp0 : (circuitCallPullsOk sys.circuits == 0) = !adm.callPullsOk := by
    rw [hcp]; cases adm.callPullsOk <;> rfl
  rw [hlk0, hcp0, hwt, hrw, hNoForb, hUnseg]

/-! ### Addition-free `readU64LE` and 4-word unrolled `readU64VecN` -/

/-- Read 8 canonical LE bytes without summing `bi / 256` (avoiding 7 `Nat.add` / `check_u56` calls
per word). -/
@[circuit_noinline]
def readU64LEFast (s : ByteList) : ParseU64 :=
  match s with
  | .cons b0 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 (.cons b7 rest))))))) =>
    if b0 / 256 == 0 then
      if b1 / 256 == 0 then
        if b2 / 256 == 0 then
          if b3 / 256 == 0 then
            if b4 / 256 == 0 then
              if b5 / 256 == 0 then
                if b6 / 256 == 0 then
                  if b7 / 256 == 0 then
                    { ok := 1
                      val := { b0 := b0, b1 := b1, b2 := b2, b3 := b3,
                               b4 := b4, b5 := b5, b6 := b6, b7 := b7 }
                      rest := rest }
                  else { ok := 0, val := u64Zero, rest := .nil }
                else { ok := 0, val := u64Zero, rest := .nil }
              else { ok := 0, val := u64Zero, rest := .nil }
            else { ok := 0, val := u64Zero, rest := .nil }
          else { ok := 0, val := u64Zero, rest := .nil }
        else { ok := 0, val := u64Zero, rest := .nil }
      else { ok := 0, val := u64Zero, rest := .nil }
    else { ok := 0, val := u64Zero, rest := .nil }
  | _ => { ok := 0, val := u64Zero, rest := .nil }

/-- Equation override for `StarkWire.readU64LE`. -/
theorem readU64LE_eq_fast (s : ByteList) :
    StarkWire.readU64LE s = readU64LEFast s := by
  cases s with
  | nil => rfl
  | cons b0 s1 =>
  cases s1 with
  | nil => rfl
  | cons b1 s2 =>
  cases s2 with
  | nil => rfl
  | cons b2 s3 =>
  cases s3 with
  | nil => rfl
  | cons b3 s4 =>
  cases s4 with
  | nil => rfl
  | cons b4 s5 =>
  cases s5 with
  | nil => rfl
  | cons b5 s6 =>
  cases s6 with
  | nil => rfl
  | cons b6 s7 =>
  cases s7 with
  | nil => rfl
  | cons b7 rest =>
    unfold StarkWire.readU64LE readU64LEFast
    dsimp only
    by_cases h0 : b0 / 256 = 0
    · by_cases h1 : b1 / 256 = 0
      · by_cases h2 : b2 / 256 = 0
        · by_cases h3 : b3 / 256 = 0
          · by_cases h4 : b4 / 256 = 0
            · by_cases h5 : b5 / 256 = 0
              · by_cases h6 : b6 / 256 = 0
                · by_cases h7 : b7 / 256 = 0 <;>
                    simp [h0, h1, h2, h3, h4, h5, h6, h7]
                · simp [h0, h1, h2, h3, h4, h5, h6]
              · simp [h0, h1, h2, h3, h4, h5]
            · simp [h0, h1, h2, h3, h4]
          · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2]
      · simp [h0, h1]
    · simp [h0]

/-- 4-word unrolled `StarkWire.readU64VecN`, preserving exact partial-list failure results. -/
@[circuit_noinline]
def readU64VecNUnroll4 (s : ByteList) : Nat → ParseU64List
  | 0 => { ok := 1, val := .nil, rest := s }
  | 1 =>
    let r0 := readU64LE s
    if r0.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else { ok := 1, val := .cons r0.val .nil, rest := r0.rest }
  | 2 =>
    let r0 := readU64LE s
    if r0.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let r1 := readU64LE r0.rest
      if r1.ok == 0 then { ok := 0, val := .cons r0.val .nil, rest := .nil }
      else { ok := 1, val := .cons r0.val (.cons r1.val .nil), rest := r1.rest }
  | 3 =>
    let r0 := readU64LE s
    if r0.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let r1 := readU64LE r0.rest
      if r1.ok == 0 then { ok := 0, val := .cons r0.val .nil, rest := .nil }
      else
        let r2 := readU64LE r1.rest
        if r2.ok == 0 then { ok := 0, val := .cons r0.val (.cons r1.val .nil), rest := .nil }
        else { ok := 1, val := .cons r0.val (.cons r1.val (.cons r2.val .nil)), rest := r2.rest }
  | n + 4 =>
    let r0 := readU64LE s
    if r0.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let r1 := readU64LE r0.rest
      if r1.ok == 0 then { ok := 0, val := .cons r0.val .nil, rest := .nil }
      else
        let r2 := readU64LE r1.rest
        if r2.ok == 0 then { ok := 0, val := .cons r0.val (.cons r1.val .nil), rest := .nil }
        else
          let r3 := readU64LE r2.rest
          if r3.ok == 0 then
            { ok := 0, val := .cons r0.val (.cons r1.val (.cons r2.val .nil)), rest := .nil }
          else
            let t := readU64VecNUnroll4 r3.rest n
            { ok := t.ok
              val := .cons r0.val (.cons r1.val (.cons r2.val (.cons r3.val t.val)))
              rest := t.rest }
termination_by structural n => n

/-- Equation override for `StarkWire.readU64VecN`. -/
theorem readU64VecN_eq_unroll4 (s : ByteList) (n : Nat) :
    StarkWire.readU64VecN s n = readU64VecNUnroll4 s n := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => simp only [StarkWire.readU64VecN, readU64VecNUnroll4]
    | 2 =>
      simp only [StarkWire.readU64VecN, readU64VecNUnroll4]
      split
      · rfl
      · split <;> rfl
    | 3 =>
      simp only [StarkWire.readU64VecN, readU64VecNUnroll4]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    | m + 4 =>
      simp only [StarkWire.readU64VecN, readU64VecNUnroll4]
      split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rw [ih m (by omega)]

/-- info: 'CompressionFastLookupExtra.readU64LE_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readU64LE_eq_fast

/-- info: 'CompressionFastLookupExtra.readU64VecN_eq_unroll4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms readU64VecN_eq_unroll4

/-- `(definition, equation theorem)` pairs for the `equations` list of an
`ix-compile --equations-out` sidecar. -/
def equationOverrides : List (String × String) :=
  [("CompressWrapPure.optAffListLookup", "CompressionFastLookupExtra.optAffListLookup_eq_trie"),
   ("CompressWrapPure.pairInList", "CompressionFastLookupExtra.pairInList_eq_trie"),
   ("CompressWrapPure.natInList", "CompressionFastLookupExtra.natInList_eq_trie"),
   ("CompressWrapPure.bucketUpdate1pt", "CompressionFastLookupExtra.bucketUpdate1pt_eq_fused"),
   ("CompressWrapPure.bucketUpdate2pt", "CompressionFastLookupExtra.bucketUpdate2pt_eq_fused"),
   ("CompressWrapPure.bucketUpdate3pt", "CompressionFastLookupExtra.bucketUpdate3pt_eq_fused"),
   ("StarkWire.v6MerkleLeafHashChecked", "CompressionFastLookupExtra.v6MerkleLeafHashChecked_eq_fused"),
   ("CompressWrapPure.verifyBatchWithFloor", "CompressionFastLookupExtra.verifyBatchWithFloor_eq_fused"),
   ("StarkWire.readU64LE", "CompressionFastLookupExtra.readU64LE_eq_fast"),
   ("StarkWire.readU64VecN", "CompressionFastLookupExtra.readU64VecN_eq_unroll4")]

end CompressionFastLookupExtra
