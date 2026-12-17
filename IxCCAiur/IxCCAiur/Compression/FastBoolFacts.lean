import IxCCAiur.Compression.FastLookupExtra
import IxCCAiur.Compression.AggregatePure

/-!
# Indexed boolean-fact extraction and shared-VK verification for the compression verifiers

Provides equation theorems accelerating the quadratic loops in `CompressWrapPure.buildBoolFacts`,
downstream `allDisjWith` / `affNonnegUb` queries during VK admission, and shared-VK pair joins:

1. `CompressWrapPure.zwoClose` via `zwoCloseFast`: indexes `zwo` by `fst` in an 8-bit `U8`-keyed
   radix-2 trie, maintains an incremental 16-bit 2D `U8`-keyed `PairAcc` set across rounds, and
   exits early as soon as a round adds no new pair.
2. `CompressWrapPure.liftTags` via `liftTagsFast`: pre-filters `tags` against a `NatSetTrie` of
   `vbool`, indexes remaining tags by `xCol` in an 8-bit `TagTrie` with O(1) head-popping so each
   tag only scans suffix entries sharing `byteOf xCol`, and maintains an incremental `PairAcc` for
   `disj`.
3. `CompressWrapPure.liftLeSums` via `liftLeSumsFast`: indexes `vbool`, `facts.vbool`, filtered
   `facts.zwo` by `snd`, `facts.disj`, and output `disj` once upfront, and precomputes ancestor
   lists for `vbool` once across all `leSums` entries.
4. `CompressWrapPure.addPairsWith`, `addCliquePairs`, `addCrossPairs`, and `addZwoList` via
   incremental `PairAcc` updates.
5. `CompressWrapPure.verifyBatchWithFloor` via `verifyBatchWithFloorFusedV2`: builds `FactsIdx`
   (`zvarsTrie`, `vboolTrie`, `zwoOuter`, `disjOuter`, `revZwo`) at most once per circuit and
   threads it through `nodeNonnegUbIdx`, `affNonnegUbIdx`, `insertCliqueIdx`,
   `placeNegInBucketsIdx`, and `allPairsDisjointIdx`.
6. `AggregatePure.verifyChildBatchWithFloor` via `verifyChildBatchFast`: omits redundant
   self-compared `computeStatementDigest` and duplicate `readClaims` calls.
7. `AggregatePure.verifyShapePairStructural` via `verifyShapePairStructuralSharedVk`: checks
   8-byte-chunked `byteListEq8` on identical child VKs to run `blake3HashBytes`, `readSystem`,
   and `analyzeVkCircuitsV2` once across both children.

All trie keys are extracted via `StarkWire.byteOf` (`< 256`), keeping every trie branch inside
`divmod_u8` with zero BigNat lowering.
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure CompressionFastLookupExtra AggregatePure

namespace FastBoolFacts

private theorem mod2_cases (k : Nat) : k % 2 = 0 ∨ k % 2 = 1 := by omega

/-! ### 8-bit `U8`-keyed `FieldPairList` trie (`PairInner`) -/

/-- Radix-2 trie over 8-bit `byteOf` keys storing `FieldPairList` buckets in list order. -/
inductive PairInner where
  | empty
  | leaf (bucket : FieldPairList)
  | node (l r : PairInner)

/-- Bucket of `key` below `depth` binary levels. -/
@[circuit_noinline]
def PairInner.get (t : PairInner) (depth key : Nat) : FieldPairList :=
  match t with
  | .empty => .nil
  | .leaf bucket => bucket
  | .node l r =>
    match depth with
    | 0 => .nil
    | d + 1 =>
      match Nat.beq (key % 2) 0 with
      | true => PairInner.get l d (key / 2)
      | false => PairInner.get r d (key / 2)
termination_by structural t

/-- Prepend `p` to the bucket of `key` below `depth` binary levels. -/
@[circuit_noinline]
def PairInner.ins (p : FieldPair) (t : PairInner) (depth key : Nat) : PairInner :=
  match depth with
  | 0 =>
    match t with
    | .empty => .leaf (.cons p .nil)
    | .leaf bucket => .leaf (.cons p bucket)
    | .node _ _ => .leaf (.cons p .nil)
  | d + 1 =>
    match t with
    | .empty =>
      match Nat.beq (key % 2) 0 with
      | true => .node (PairInner.ins p .empty d (key / 2)) .empty
      | false => .node .empty (PairInner.ins p .empty d (key / 2))
    | .leaf bucket =>
      match Nat.beq (key % 2) 0 with
      | true => .node (PairInner.ins p (.leaf bucket) d (key / 2)) (.leaf bucket)
      | false => .node (.leaf bucket) (PairInner.ins p (.leaf bucket) d (key / 2))
    | .node l r =>
      match Nat.beq (key % 2) 0 with
      | true => .node (PairInner.ins p l d (key / 2)) r
      | false => .node l (PairInner.ins p r d (key / 2))
termination_by structural depth

theorem PairInner.get_ins (p : FieldPair) (t : PairInner) (d k k' : Nat) :
    (PairInner.ins p t d k).get d k' =
      if sameBucket d k k' then .cons p (t.get d k') else t.get d k' := by
  induction d generalizing t k k' with
  | zero => cases t <;> rfl
  | succ d ih =>
    rcases mod2_cases k with hk | hk <;> rcases mod2_cases k' with hk' | hk' <;>
      cases t <;> simp [PairInner.ins, PairInner.get, sameBucket, hk, hk', ih]

/-! ### 16-bit 2D `U8`-keyed pair set (`PairOuter` and `PairAcc`) -/

/-- Two-level `(byteOf fst, byteOf snd)` radix-2 trie for `FieldPairList` membership. -/
inductive PairOuter where
  | empty
  | leaf (inner : PairInner)
  | node (l r : PairOuter)

/-- Inner `snd`-trie at outer `fst`-key `key` below `depth` binary levels. -/
@[circuit_noinline]
def PairOuter.get (t : PairOuter) (depth key : Nat) : PairInner :=
  match t with
  | .empty => .empty
  | .leaf inner => inner
  | .node l r =>
    match depth with
    | 0 => .empty
    | d + 1 =>
      match Nat.beq (key % 2) 0 with
      | true => PairOuter.get l d (key / 2)
      | false => PairOuter.get r d (key / 2)
termination_by structural t

/-- Prepend `p` to the 2D bucket `(k1, k2)` where `k1` is branched over `depth` bits and `k2`
over 8 bits inside `PairInner`. -/
@[circuit_noinline]
def PairOuter.ins (p : FieldPair) (t : PairOuter) (depth k1 k2 : Nat) : PairOuter :=
  match depth with
  | 0 =>
    match t with
    | .empty => .leaf (PairInner.ins p .empty 8 k2)
    | .leaf inner => .leaf (PairInner.ins p inner 8 k2)
    | .node _ _ => .leaf (PairInner.ins p .empty 8 k2)
  | d + 1 =>
    match t with
    | .empty =>
      match Nat.beq (k1 % 2) 0 with
      | true => .node (PairOuter.ins p .empty d (k1 / 2) k2) .empty
      | false => .node .empty (PairOuter.ins p .empty d (k1 / 2) k2)
    | .leaf inner =>
      match Nat.beq (k1 % 2) 0 with
      | true => .node (PairOuter.ins p (.leaf inner) d (k1 / 2) k2) (.leaf inner)
      | false => .node (.leaf inner) (PairOuter.ins p (.leaf inner) d (k1 / 2) k2)
    | .node l r =>
      match Nat.beq (k1 % 2) 0 with
      | true => .node (PairOuter.ins p l d (k1 / 2) k2) r
      | false => .node l (PairOuter.ins p r d (k1 / 2) k2)
termination_by structural depth

@[circuit_noinline]
def PairOuter.ofList : FieldPairList → PairOuter
  | .nil => .empty
  | .cons p rest => PairOuter.ins p (PairOuter.ofList rest) 8 (byteOf p.fst) (byteOf p.snd)

theorem PairOuter.get_ins (p : FieldPair) (t : PairOuter) (d k1 k1' k2 k2' : Nat) :
    ((PairOuter.ins p t d k1 k2).get d k1').get 8 k2' =
      if sameBucket d k1 k1' && sameBucket 8 k2 k2' then .cons p ((t.get d k1').get 8 k2')
      else (t.get d k1').get 8 k2' := by
  induction d generalizing t k1 k1' with
  | zero =>
    cases t <;> simp [PairOuter.ins, PairOuter.get, sameBucket, PairInner.get_ins]
  | succ d ih =>
    rcases mod2_cases k1 with hk1 | hk1 <;> rcases mod2_cases k1' with hk1' | hk1' <;>
      cases t <;> simp [PairOuter.ins, PairOuter.get, sameBucket, hk1, hk1', ih]

/-- Entries of `ps` sharing the 2D bucket `(k1, k2)`, in list order. -/
def pairBucket2Of (k1 k2 : Nat) : FieldPairList → FieldPairList
  | .nil => .nil
  | .cons p rest =>
    if sameBucket 8 (byteOf p.fst) k1 && sameBucket 8 (byteOf p.snd) k2 then
      .cons p (pairBucket2Of k1 k2 rest)
    else pairBucket2Of k1 k2 rest

theorem PairOuter.get_ofList (ps : FieldPairList) (k1 k2 : Nat) :
    ((PairOuter.ofList ps).get 8 k1).get 8 k2 = pairBucket2Of k1 k2 ps := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    show ((PairOuter.ins p (PairOuter.ofList rest) 8 (byteOf p.fst) (byteOf p.snd)).get 8 k1).get 8 k2 = _
    rw [PairOuter.get_ins, ih]
    rfl

theorem pairInList_bucket2Of (ps : FieldPairList) (a b : Nat) :
    CompressWrapPure.pairInList (pairBucket2Of (byteOf a) (byteOf b) ps) a b =
      CompressWrapPure.pairInList ps a b := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    by_cases hs : (sameBucket 8 (byteOf p.fst) (byteOf a) && sameBucket 8 (byteOf p.snd) (byteOf b)) = true
    · simp only [pairBucket2Of, hs, ↓reduceIte]
      by_cases ha : p.fst = a <;> by_cases hb : p.snd = b
      · simp [CompressWrapPure.pairInList, ha, hb]
      · simp only [CompressWrapPure.pairInList, ha, beq_self_eq_true, beq_false_of_ne hb,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [CompressWrapPure.pairInList, beq_false_of_ne ha, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [CompressWrapPure.pairInList, beq_false_of_ne ha, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, ih]
    · simp only [pairBucket2Of, hs, Bool.false_eq_true, ↓reduceIte]
      have hne : ¬ (p.fst = a ∧ p.snd = b) := fun ⟨ha, hb⟩ => by
        rw [ha, hb, sameBucket_refl, sameBucket_refl] at hs
        exact hs rfl
      by_cases ha : p.fst = a
      · have hb : p.snd ≠ b := fun hb => hne ⟨ha, hb⟩
        simp only [CompressWrapPure.pairInList, ha, beq_self_eq_true, beq_false_of_ne hb,
          Bool.true_and, Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [CompressWrapPure.pairInList, beq_false_of_ne ha, Bool.false_and,
          Bool.false_eq_true, ↓reduceIte, ih]

@[circuit_inline]
def pairOuterHas (t : PairOuter) (a b : Nat) : Nat :=
  pairBucketScan ((t.get 8 (byteOf a)).get 8 (byteOf b)) a b

theorem pairOuterHas_ofList (ps : FieldPairList) (a b : Nat) :
    pairOuterHas (PairOuter.ofList ps) a b = CompressWrapPure.pairInList ps a b := by
  rw [pairOuterHas, pairBucketScan_eq, PairOuter.get_ofList, pairInList_bucket2Of]

/-- Paired `FieldPairList` and synchronized 2D `PairOuter` index for O(1) `addPairUniq`. -/
structure PairAcc where
  list : FieldPairList
  trie : PairOuter

def PairAcc.Inv (acc : PairAcc) : Prop :=
  ∀ k1 k2, (acc.trie.get 8 k1).get 8 k2 = pairBucket2Of k1 k2 acc.list

@[circuit_inline]
def PairAcc.ofList (ps : FieldPairList) : PairAcc :=
  { list := ps, trie := PairOuter.ofList ps }

theorem PairAcc.inv_ofList (ps : FieldPairList) : (PairAcc.ofList ps).Inv :=
  PairOuter.get_ofList ps

theorem PairAcc.has_eq {acc : PairAcc} (h : acc.Inv) (a b : Nat) :
    pairOuterHas acc.trie a b = CompressWrapPure.pairInList acc.list a b := by
  rw [pairOuterHas, pairBucketScan_eq, h, pairInList_bucket2Of]

@[circuit_inline]
def pairAccAdd (acc : PairAcc) (a b : Nat) : PairAcc :=
  let k1 := byteOf a
  let k2 := byteOf b
  if pairBucketScan ((acc.trie.get 8 k1).get 8 k2) a b == 1 then acc
  else
    let p : FieldPair := { fst := a, snd := b }
    { list := .cons p acc.list, trie := PairOuter.ins p acc.trie 8 k1 k2 }

theorem pairAccAdd_spec {acc : PairAcc} (h : acc.Inv) (a b : Nat) :
    (pairAccAdd acc a b).Inv ∧ (pairAccAdd acc a b).list = addPairUniq acc.list a b := by
  have hhas : pairBucketScan ((acc.trie.get 8 (byteOf a)).get 8 (byteOf b)) a b =
      CompressWrapPure.pairInList acc.list a b := PairAcc.has_eq h a b
  unfold pairAccAdd addPairUniq
  dsimp only
  rw [hhas]
  split
  · exact ⟨h, rfl⟩
  · refine ⟨?_, rfl⟩
    intro k1 k2
    show ((PairOuter.ins { fst := a, snd := b } acc.trie 8 (byteOf a) (byteOf b)).get 8 k1).get 8 k2 = _
    rw [PairOuter.get_ins, h]
    rfl

/-- `PairAcc` paired with a dirty flag tracking whether any pair was inserted. -/
structure PairAccStep where
  acc : PairAcc
  changed : Bool

@[circuit_inline]
def pairAccAddFlag (st : PairAccStep) (a b : Nat) : PairAccStep :=
  let k1 := byteOf a
  let k2 := byteOf b
  if pairBucketScan ((st.acc.trie.get 8 k1).get 8 k2) a b == 1 then st
  else
    let p : FieldPair := { fst := a, snd := b }
    { acc := { list := .cons p st.acc.list, trie := PairOuter.ins p st.acc.trie 8 k1 k2 }
      changed := true }

theorem pairAccAddFlag_spec {st : PairAccStep} (h : st.acc.Inv) (a b : Nat) :
    (pairAccAddFlag st a b).acc.Inv ∧
    (pairAccAddFlag st a b).acc.list = addPairUniq st.acc.list a b ∧
    ((pairAccAddFlag st a b).changed = false →
      st.changed = false ∧ (pairAccAddFlag st a b).acc.list = st.acc.list) := by
  have hhas : pairBucketScan ((st.acc.trie.get 8 (byteOf a)).get 8 (byteOf b)) a b =
      CompressWrapPure.pairInList st.acc.list a b := PairAcc.has_eq h a b
  unfold pairAccAddFlag addPairUniq
  dsimp only
  rw [hhas]
  split
  · exact ⟨h, rfl, fun hc => ⟨hc, rfl⟩⟩
  · refine ⟨?_, rfl, fun hc => by cases hc⟩
    intro k1 k2
    show ((PairOuter.ins { fst := a, snd := b } st.acc.trie 8 (byteOf a) (byteOf b)).get 8 k1).get 8 k2 = _
    rw [PairOuter.get_ins, h]
    rfl

/-! ### Indexed transitive closure (`CompressWrapPure.zwoClose`) -/

/-- Index `zwo` by `byteOf pr.fst` in exact list order. -/
@[circuit_noinline]
def pairInnerOfFst : FieldPairList → PairInner
  | .nil => .empty
  | .cons pr rest => PairInner.ins pr (pairInnerOfFst rest) 8 (byteOf pr.fst)

def pairFstBucketOf (k : Nat) : FieldPairList → FieldPairList
  | .nil => .nil
  | .cons pr rest =>
    if sameBucket 8 (byteOf pr.fst) k then .cons pr (pairFstBucketOf k rest)
    else pairFstBucketOf k rest

theorem pairInnerOfFst_get (zwo : FieldPairList) (k : Nat) :
    (pairInnerOfFst zwo).get 8 k = pairFstBucketOf k zwo := by
  induction zwo with
  | nil => rfl
  | cons pr rest ih =>
    show (PairInner.ins pr (pairInnerOfFst rest) 8 (byteOf pr.fst)).get 8 k = _
    rw [PairInner.get_ins, ih]
    rfl

@[circuit_noinline]
def zwoStepInnerFast (bucket : FieldPairList) (s p : Nat) (st : PairAccStep) : PairAccStep :=
  match bucket with
  | .nil => st
  | .cons pr rest =>
    let st1 := if pr.fst == p && s != pr.snd then pairAccAddFlag st s pr.snd else st
    zwoStepInnerFast rest s p st1
termination_by structural bucket

theorem zwoStepInnerFast_spec (bucket : FieldPairList) (s p : Nat) {st : PairAccStep}
    (h : st.acc.Inv) :
    (zwoStepInnerFast bucket s p st).acc.Inv ∧
    (zwoStepInnerFast bucket s p st).acc.list = zwoStepInner bucket s p st.acc.list ∧
    ((zwoStepInnerFast bucket s p st).changed = false →
      st.changed = false ∧ (zwoStepInnerFast bucket s p st).acc.list = st.acc.list) := by
  induction bucket generalizing st with
  | nil => exact ⟨h, rfl, fun hc => ⟨hc, rfl⟩⟩
  | cons pr rest ih =>
    unfold zwoStepInnerFast zwoStepInner
    dsimp only
    by_cases hc : (pr.fst == p && s != pr.snd) = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, hl1, hf1⟩ := pairAccAddFlag_spec h s pr.snd
      obtain ⟨h2, hl2, hf2⟩ := ih h1
      refine ⟨h2, by rw [hl2, hl1], fun hcf => ?_⟩
      obtain ⟨hcf1, heq2⟩ := hf2 hcf
      obtain ⟨hcf0, heq1⟩ := hf1 hcf1
      exact ⟨hcf0, heq2.trans heq1⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ih h

theorem zwoStepInner_bucketOf (zwo : FieldPairList) (s p : Nat) (acc : FieldPairList) :
    zwoStepInner (pairFstBucketOf (byteOf p) zwo) s p acc = zwoStepInner zwo s p acc := by
  induction zwo generalizing acc with
  | nil => rfl
  | cons pr rest ih =>
    by_cases hs : sameBucket 8 (byteOf pr.fst) (byteOf p) = true
    · simp only [pairFstBucketOf, hs, ↓reduceIte, zwoStepInner, ih]
    · simp only [pairFstBucketOf, hs, Bool.false_eq_true, ↓reduceIte]
      have hne : pr.fst ≠ p := fun h => by
        rw [h, sameBucket_refl] at hs
        exact hs rfl
      have hbeq : (pr.fst == p) = false := beq_false_of_ne hne
      simp only [zwoStepInner, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]

@[circuit_noinline]
def zwoStepFast (rem : FieldPairList) (adj : PairInner) (st : PairAccStep) : PairAccStep :=
  match rem with
  | .nil => st
  | .cons pr rest =>
    zwoStepFast rest adj (zwoStepInnerFast (adj.get 8 (byteOf pr.snd)) pr.fst pr.snd st)
termination_by structural rem

theorem zwoStepFast_spec (rem zwoAll : FieldPairList) {st : PairAccStep} (h : st.acc.Inv) :
    (zwoStepFast rem (pairInnerOfFst zwoAll) st).acc.Inv ∧
    (zwoStepFast rem (pairInnerOfFst zwoAll) st).acc.list = zwoStep rem zwoAll st.acc.list ∧
    ((zwoStepFast rem (pairInnerOfFst zwoAll) st).changed = false →
      st.changed = false ∧ (zwoStepFast rem (pairInnerOfFst zwoAll) st).acc.list = st.acc.list) := by
  induction rem generalizing st with
  | nil => exact ⟨h, rfl, fun hc => ⟨hc, rfl⟩⟩
  | cons pr rest ih =>
    unfold zwoStepFast zwoStep
    rw [pairInnerOfFst_get]
    obtain ⟨h1, hl1, hf1⟩ := zwoStepInnerFast_spec (pairFstBucketOf (byteOf pr.snd) zwoAll) pr.fst pr.snd h
    rw [zwoStepInner_bucketOf] at hl1
    obtain ⟨h2, hl2, hf2⟩ := ih h1
    refine ⟨h2, by rw [hl2, hl1], fun hcf => ?_⟩
    obtain ⟨hcf1, heq2⟩ := hf2 hcf
    obtain ⟨hcf0, heq1⟩ := hf1 hcf1
    exact ⟨hcf0, heq2.trans heq1⟩

theorem zwoClose_fixed (zwo : FieldPairList) (rounds : Nat) (h : zwoStep zwo zwo zwo = zwo) :
    CompressWrapPure.zwoClose zwo rounds = zwo := by
  induction rounds with
  | zero => rfl
  | succ r ih => simp [CompressWrapPure.zwoClose, h, ih]

@[circuit_noinline]
def zwoCloseLoop (acc : PairAcc) : Nat → FieldPairList
  | 0 => acc.list
  | rounds + 1 =>
    let adj := pairInnerOfFst acc.list
    let st := zwoStepFast acc.list adj { acc := acc, changed := false }
    if !st.changed then st.acc.list
    else zwoCloseLoop st.acc rounds
termination_by structural rounds => rounds

theorem zwoCloseLoop_spec (rounds : Nat) {acc : PairAcc} (h : acc.Inv) :
    zwoCloseLoop acc rounds = CompressWrapPure.zwoClose acc.list rounds := by
  induction rounds generalizing acc with
  | zero => rfl
  | succ r ih =>
    unfold zwoCloseLoop CompressWrapPure.zwoClose
    dsimp only
    obtain ⟨h1, hl1, hf1⟩ := zwoStepFast_spec acc.list acc.list (st := { acc := acc, changed := false }) h
    cases hc : (zwoStepFast acc.list (pairInnerOfFst acc.list) { acc := acc, changed := false }).changed
    · simp only [Bool.not_false, ↓reduceIte]
      have hfix : zwoStep acc.list acc.list acc.list = acc.list := by
        rw [← hl1]
        exact (hf1 hc).2
      rw [hl1, hfix, zwoClose_fixed acc.list r hfix]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ih h1, hl1]

@[circuit_noinline]
def zwoCloseFast (zwo : FieldPairList) (rounds : Nat) : FieldPairList :=
  match rounds with
  | 0 => zwo
  | _ =>
    match zwo with
    | .nil => .nil
    | .cons _ _ => zwoCloseLoop (PairAcc.ofList zwo) rounds

theorem zwoClose_eq_fast (zwo : FieldPairList) (rounds : Nat) :
    CompressWrapPure.zwoClose zwo rounds = zwoCloseFast zwo rounds := by
  cases rounds with
  | zero => rfl
  | succ r =>
    cases zwo with
    | nil =>
      exact zwoClose_fixed .nil (r + 1) rfl
    | cons p rest =>
      exact (zwoCloseLoop_spec (r + 1) (PairAcc.inv_ofList (.cons p rest))).symm

/-! ### Indexed tag-disjointness lifting (`CompressWrapPure.liftTags`) -/

/-- 8-bit `U8`-keyed trie of `TagEqList` buckets with O(1) head-popping. -/
inductive TagTrie where
  | empty
  | leaf (bucket : TagEqList)
  | node (l r : TagTrie)

structure TagPopOut where
  tail : TagEqList
  trie : TagTrie

@[circuit_noinline]
def TagTrie.get (t : TagTrie) (depth key : Nat) : TagEqList :=
  match t with
  | .empty => .nil
  | .leaf bucket => bucket
  | .node l r =>
    match depth with
    | 0 => .nil
    | d + 1 =>
      match Nat.beq (key % 2) 0 with
      | true => TagTrie.get l d (key / 2)
      | false => TagTrie.get r d (key / 2)
termination_by structural t

@[circuit_noinline]
def TagTrie.ins (tg : TagEq) (t : TagTrie) (depth key : Nat) : TagTrie :=
  match depth with
  | 0 =>
    match t with
    | .empty => .leaf (.cons tg .nil)
    | .leaf bucket => .leaf (.cons tg bucket)
    | .node _ _ => .leaf (.cons tg .nil)
  | d + 1 =>
    match t with
    | .empty =>
      match Nat.beq (key % 2) 0 with
      | true => .node (TagTrie.ins tg .empty d (key / 2)) .empty
      | false => .node .empty (TagTrie.ins tg .empty d (key / 2))
    | .leaf bucket =>
      match Nat.beq (key % 2) 0 with
      | true => .node (TagTrie.ins tg (.leaf bucket) d (key / 2)) (.leaf bucket)
      | false => .node (.leaf bucket) (TagTrie.ins tg (.leaf bucket) d (key / 2))
    | .node l r =>
      match Nat.beq (key % 2) 0 with
      | true => .node (TagTrie.ins tg l d (key / 2)) r
      | false => .node l (TagTrie.ins tg r d (key / 2))
termination_by structural depth

/-- Pop the head entry from bucket `key` at depth `depth`, returning its tail and updated trie. -/
@[circuit_noinline]
def TagTrie.popTail (t : TagTrie) (depth key : Nat) : TagPopOut :=
  match t with
  | .empty => { tail := .nil, trie := .empty }
  | .leaf bucket =>
    match bucket with
    | .nil => { tail := .nil, trie := .empty }
    | .cons _ tl => { tail := tl, trie := .leaf tl }
  | .node l r =>
    match depth with
    | 0 => { tail := .nil, trie := .empty }
    | d + 1 =>
      match Nat.beq (key % 2) 0 with
      | true =>
        let res := TagTrie.popTail l d (key / 2)
        { tail := res.tail, trie := .node res.trie r }
      | false =>
        let res := TagTrie.popTail r d (key / 2)
        { tail := res.tail, trie := .node l res.trie }
termination_by structural t

@[circuit_noinline]
def TagTrie.ofList : TagEqList → TagTrie
  | .nil => .empty
  | .cons tg rest => TagTrie.ins tg (TagTrie.ofList rest) 8 (byteOf tg.xCol)

def TagTrie.AtDepth : Nat → TagTrie → Prop
  | 0, .empty => True
  | 0, .leaf _ => True
  | 0, .node _ _ => False
  | _ + 1, .empty => True
  | _ + 1, .leaf _ => False
  | d + 1, .node l r => TagTrie.AtDepth d l ∧ TagTrie.AtDepth d r

def tagListTail : TagEqList → TagEqList
  | .nil => .nil
  | .cons _ tl => tl

theorem TagTrie.atDepth_empty (d : Nat) : TagTrie.AtDepth d .empty := by
  cases d <;> trivial

theorem TagTrie.atDepth_ins (tg : TagEq) (t : TagTrie) (d k : Nat) (h : TagTrie.AtDepth d t) :
    TagTrie.AtDepth d (TagTrie.ins tg t d k) := by
  induction d generalizing t k with
  | zero => cases t <;> simp [TagTrie.ins, TagTrie.AtDepth]
  | succ d ih =>
    cases t with
    | empty =>
      rcases mod2_cases k with hk | hk <;>
        simp [TagTrie.ins, hk, TagTrie.AtDepth, ih _ _ (atDepth_empty d), atDepth_empty d]
    | leaf _ => exact False.elim h
    | node l r =>
      rcases mod2_cases k with hk | hk <;>
        simp [TagTrie.ins, hk, TagTrie.AtDepth, ih _ _ h.1, ih _ _ h.2, h.1, h.2]

theorem TagTrie.atDepth_ofList (tags : TagEqList) : TagTrie.AtDepth 8 (TagTrie.ofList tags) := by
  induction tags with
  | nil => exact atDepth_empty 8
  | cons tg rest ih => exact atDepth_ins tg _ 8 _ ih

theorem TagTrie.get_ins (tg : TagEq) (t : TagTrie) (d k k' : Nat) :
    (TagTrie.ins tg t d k).get d k' =
      if sameBucket d k k' then .cons tg (t.get d k') else t.get d k' := by
  induction d generalizing t k k' with
  | zero => cases t <;> rfl
  | succ d ih =>
    rcases mod2_cases k with hk | hk <;> rcases mod2_cases k' with hk' | hk' <;>
      cases t <;> simp [TagTrie.ins, TagTrie.get, sameBucket, hk, hk', ih]

theorem TagTrie.popTail_spec (t : TagTrie) (d k : Nat) (h : TagTrie.AtDepth d t) :
    TagTrie.AtDepth d (t.popTail d k).trie ∧
    (t.popTail d k).tail = tagListTail (t.get d k) ∧
    ∀ k', (t.popTail d k).trie.get d k' =
      if sameBucket d k k' then tagListTail (t.get d k') else t.get d k' := by
  induction d generalizing t k with
  | zero =>
    cases t with
    | empty =>
      refine ⟨trivial, rfl, fun k' => ?_⟩
      simp [TagTrie.popTail, TagTrie.get, tagListTail, sameBucket]
    | leaf bucket =>
      cases bucket with
      | nil =>
        refine ⟨trivial, rfl, fun k' => ?_⟩
        simp [TagTrie.popTail, TagTrie.get, tagListTail, sameBucket]
      | cons tg tl =>
        refine ⟨trivial, rfl, fun k' => ?_⟩
        simp [TagTrie.popTail, TagTrie.get, tagListTail, sameBucket]
    | node _ _ => exact False.elim h
  | succ d ih =>
    cases t with
    | empty =>
      refine ⟨trivial, rfl, fun k' => ?_⟩
      simp [TagTrie.popTail, TagTrie.get, tagListTail]
    | leaf _ => exact False.elim h
    | node l r =>
      rcases mod2_cases k with hk | hk
      · obtain ⟨hd', htl, hget⟩ := ih l (k / 2) h.1
        refine ⟨?_, ?_, fun k' => ?_⟩
        · simp [TagTrie.popTail, TagTrie.AtDepth, hk, hd', h.2]
        · simp [TagTrie.popTail, TagTrie.get, hk, htl]
        · rcases mod2_cases k' with hk' | hk' <;>
            simp [TagTrie.popTail, TagTrie.get, sameBucket, hk, hk', hget]
      · obtain ⟨hd', htl, hget⟩ := ih r (k / 2) h.2
        refine ⟨?_, ?_, fun k' => ?_⟩
        · simp [TagTrie.popTail, TagTrie.AtDepth, hk, hd', h.1]
        · simp [TagTrie.popTail, TagTrie.get, hk, htl]
        · rcases mod2_cases k' with hk' | hk' <;>
            simp [TagTrie.popTail, TagTrie.get, sameBucket, hk, hk', hget]

def tagBucketOf (k : Nat) : TagEqList → TagEqList
  | .nil => .nil
  | .cons tg rest =>
    if sameBucket 8 (byteOf tg.xCol) k then .cons tg (tagBucketOf k rest)
    else tagBucketOf k rest

theorem TagTrie.get_ofList (tags : TagEqList) (k : Nat) :
    (TagTrie.ofList tags).get 8 k = tagBucketOf k tags := by
  induction tags with
  | nil => rfl
  | cons tg rest ih =>
    show (TagTrie.ins tg (TagTrie.ofList rest) 8 (byteOf tg.xCol)).get 8 k = _
    rw [TagTrie.get_ins, ih]
    rfl

@[circuit_noinline]
def filterTagsVbool (tags : TagEqList) (vt : NatSetTrie) : TagEqList :=
  match tags with
  | .nil => .nil
  | .cons tg rest =>
    if natBucketScan (vt.get 8 (natKey tg.uCol)) tg.uCol == 1 then
      .cons tg (filterTagsVbool rest vt)
    else filterTagsVbool rest vt
termination_by structural tags

def allTagsInVbool (tags : TagEqList) (vbool : NatList) : Prop :=
  match tags with
  | .nil => True
  | .cons tg rest => CompressWrapPure.natInList vbool tg.uCol = 1 ∧ allTagsInVbool rest vbool

theorem natInTrie_eq (vbool : NatList) (x : Nat) :
    natBucketScan ((NatSetTrie.ofList vbool).get 8 (natKey x)) x =
      CompressWrapPure.natInList vbool x := by
  rw [natBucketScan_eq, NatSetTrie.get_ofList, natInList_bucketOf]

theorem filterTagsVbool_allIn (tags : TagEqList) (vbool : NatList) :
    allTagsInVbool (filterTagsVbool tags (NatSetTrie.ofList vbool)) vbool := by
  induction tags with
  | nil => trivial
  | cons tg rest ih =>
    unfold filterTagsVbool
    rw [natInTrie_eq]
    split
    · next h => exact ⟨beq_iff_eq.mp h, ih⟩
    · exact ih

theorem liftTagsInner_filter (x1 u1 v1 : Nat) (rest : TagEqList) (vbool : NatList)
    (disj : FieldPairList) :
    liftTagsInner x1 u1 v1 (filterTagsVbool rest (NatSetTrie.ofList vbool)) vbool disj =
      liftTagsInner x1 u1 v1 rest vbool disj := by
  induction rest generalizing disj with
  | nil => rfl
  | cons tg tail ih =>
    unfold filterTagsVbool
    rw [natInTrie_eq]
    by_cases hv : CompressWrapPure.natInList vbool tg.uCol = 1
    · simp only [hv, beq_self_eq_true, ↓reduceIte, liftTagsInner, ih]
    · have hvF : (CompressWrapPure.natInList vbool tg.uCol == 1) = false := beq_false_of_ne hv
      simp only [hvF, Bool.false_eq_true, ↓reduceIte]
      rw [ih disj]
      simp only [liftTagsInner, hvF, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

theorem liftTags_filter (tags : TagEqList) (vbool : NatList) (disj : FieldPairList) :
    CompressWrapPure.liftTags (filterTagsVbool tags (NatSetTrie.ofList vbool)) vbool disj =
      CompressWrapPure.liftTags tags vbool disj := by
  induction tags generalizing disj with
  | nil => rfl
  | cons tg rest ih =>
    unfold filterTagsVbool
    rw [natInTrie_eq]
    by_cases hv : CompressWrapPure.natInList vbool tg.uCol = 1
    · simp only [hv, beq_self_eq_true, ↓reduceIte, CompressWrapPure.liftTags, liftTagsInner_filter, ih]
    · have hvF : (CompressWrapPure.natInList vbool tg.uCol == 1) = false := beq_false_of_ne hv
      simp only [hvF, Bool.false_eq_true, ↓reduceIte]
      rw [ih disj]
      simp only [CompressWrapPure.liftTags, hvF, Bool.false_eq_true, ↓reduceIte]

@[circuit_noinline]
def liftTagsBucket (x1 u1 v1 : Nat) (bucket : TagEqList) (acc : PairAcc) : PairAcc :=
  match bucket with
  | .nil => acc
  | .cons tg tail =>
    let acc1 :=
      if x1 == tg.xCol && u1 != tg.uCol && glEq v1 tg.val == 0 then
        pairAccAdd acc u1 tg.uCol
      else acc
    liftTagsBucket x1 u1 v1 tail acc1
termination_by structural bucket

theorem allTagsInVbool_bucketOf (k : Nat) {tags : TagEqList} {vbool : NatList}
    (h : allTagsInVbool tags vbool) : allTagsInVbool (tagBucketOf k tags) vbool := by
  induction tags with
  | nil => trivial
  | cons tg rest ih =>
    unfold tagBucketOf
    split
    · exact ⟨h.1, ih h.2⟩
    · exact ih h.2

theorem liftTagsBucket_spec (x1 u1 v1 : Nat) (bucket : TagEqList) {vbool : NatList}
    (hall : allTagsInVbool bucket vbool) {acc : PairAcc} (hacc : acc.Inv) :
    (liftTagsBucket x1 u1 v1 bucket acc).Inv ∧
    (liftTagsBucket x1 u1 v1 bucket acc).list = liftTagsInner x1 u1 v1 bucket vbool acc.list := by
  induction bucket generalizing acc with
  | nil => exact ⟨hacc, rfl⟩
  | cons tg tail ih =>
    unfold liftTagsBucket liftTagsInner
    dsimp only
    have hv : (CompressWrapPure.natInList vbool tg.uCol == 1) = true := beq_iff_eq.mpr hall.1
    rw [hv, Bool.and_true]
    by_cases hc : (x1 == tg.xCol && u1 != tg.uCol && glEq v1 tg.val == 0) = true
    · simp only [hc, ↓reduceIte]
      obtain ⟨h1, hl1⟩ := pairAccAdd_spec hacc u1 tg.uCol
      obtain ⟨h2, hl2⟩ := ih hall.2 h1
      exact ⟨h2, by rw [hl2, hl1]⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ih hall.2 hacc

theorem liftTagsInner_bucketOf (x1 u1 v1 : Nat) (rest : TagEqList) (vbool : NatList)
    (disj : FieldPairList) :
    liftTagsInner x1 u1 v1 (tagBucketOf (byteOf x1) rest) vbool disj =
      liftTagsInner x1 u1 v1 rest vbool disj := by
  induction rest generalizing disj with
  | nil => rfl
  | cons tg tail ih =>
    by_cases hs : sameBucket 8 (byteOf tg.xCol) (byteOf x1) = true
    · simp only [tagBucketOf, hs, ↓reduceIte, liftTagsInner, ih]
    · simp only [tagBucketOf, hs, Bool.false_eq_true, ↓reduceIte]
      have hne : x1 ≠ tg.xCol := fun h => by
        rw [h, sameBucket_refl] at hs
        exact hs rfl
      have hbeq : (x1 == tg.xCol) = false := beq_false_of_ne hne
      simp only [liftTagsInner, hbeq, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ih]

@[circuit_noinline]
def liftTagsLoop (tags : TagEqList) (tt : TagTrie) (acc : PairAcc) : FieldPairList :=
  match tags with
  | .nil => acc.list
  | .cons tg rest =>
    let pop := TagTrie.popTail tt 8 (byteOf tg.xCol)
    let acc1 := liftTagsBucket tg.xCol tg.uCol tg.val pop.tail acc
    liftTagsLoop rest pop.trie acc1
termination_by structural tags

theorem liftTagsLoop_spec (tags : TagEqList) {vbool : NatList}
    (hall : allTagsInVbool tags vbool) {tt : TagTrie}
    (hd : TagTrie.AtDepth 8 tt) (htt : ∀ k, tt.get 8 k = tagBucketOf k tags)
    {acc : PairAcc} (hacc : acc.Inv) :
    liftTagsLoop tags tt acc = CompressWrapPure.liftTags tags vbool acc.list := by
  induction tags generalizing tt acc with
  | nil => rfl
  | cons tg rest ih =>
    unfold liftTagsLoop CompressWrapPure.liftTags
    dsimp only
    have hv : (CompressWrapPure.natInList vbool tg.uCol == 1) = true := beq_iff_eq.mpr hall.1
    rw [hv]
    simp only [↓reduceIte]
    obtain ⟨hd', htl, hget⟩ := TagTrie.popTail_spec tt 8 (byteOf tg.xCol) hd
    have htailEq : (tt.popTail 8 (byteOf tg.xCol)).tail = tagBucketOf (byteOf tg.xCol) rest := by
      rw [htl, htt (byteOf tg.xCol)]
      simp [tagBucketOf, sameBucket_refl, tagListTail]
    have hnextGet : ∀ k, (tt.popTail 8 (byteOf tg.xCol)).trie.get 8 k = tagBucketOf k rest := by
      intro k
      rw [hget k, htt k]
      by_cases hs : sameBucket 8 (byteOf tg.xCol) k = true
      · simp only [tagBucketOf, hs, ↓reduceIte, tagListTail]
      · simp only [tagBucketOf, hs, Bool.false_eq_true, ↓reduceIte]
    rw [htailEq]
    obtain ⟨h1, hl1⟩ :=
      liftTagsBucket_spec tg.xCol tg.uCol tg.val (tagBucketOf (byteOf tg.xCol) rest)
        (allTagsInVbool_bucketOf _ hall.2) hacc
    rw [liftTagsInner_bucketOf] at hl1
    rw [ih hall.2 hd' hnextGet h1, hl1]

@[circuit_noinline]
def liftTagsFast (tags : TagEqList) (vbool : NatList) (disj : FieldPairList) : FieldPairList :=
  match tags with
  | .nil => disj
  | .cons _ _ =>
    let vt := NatSetTrie.ofList vbool
    let ftags := filterTagsVbool tags vt
    match ftags with
    | .nil => disj
    | .cons _ _ => liftTagsLoop ftags (TagTrie.ofList ftags) (PairAcc.ofList disj)

theorem liftTags_eq_fast (tags : TagEqList) (vbool : NatList) (disj : FieldPairList) :
    CompressWrapPure.liftTags tags vbool disj = liftTagsFast tags vbool disj := by
  cases tags with
  | nil => rfl
  | cons tg rest =>
    unfold liftTagsFast
    dsimp only
    rw [← liftTags_filter (.cons tg rest) vbool disj]
    have hall := filterTagsVbool_allIn (.cons tg rest) vbool
    cases hf : filterTagsVbool (.cons tg rest) (NatSetTrie.ofList vbool) with
    | nil => rfl
    | cons tg' rest' =>
      rw [hf] at hall
      exact (liftTagsLoop_spec (.cons tg' rest') hall
        (TagTrie.atDepth_ofList _) (TagTrie.get_ofList _) (PairAcc.inv_ofList disj)).symm

/-! ### Indexed LE-sum lifting (`CompressWrapPure.liftLeSums`) -/

@[circuit_noinline]
def allInTrie (xs : NatList) (vt : NatSetTrie) : Nat :=
  match xs with
  | .nil => 1
  | .cons x rest =>
    if natBucketScan (vt.get 8 (natKey x)) x == 1 then allInTrie rest vt else 0
termination_by structural xs

theorem allInTrie_ofList (xs vbool : NatList) :
    allInTrie xs (NatSetTrie.ofList vbool) = CompressWrapPure.allInList xs vbool := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    unfold allInTrie CompressWrapPure.allInList
    rw [natInTrie_eq, ih]

/-- Index pairs `pr ∈ zwo` whose `fst ∈ vbool` by `byteOf pr.snd` in exact list order. -/
@[circuit_noinline]
def pairInnerOfSndFiltered (zwo : FieldPairList) (vt : NatSetTrie) : PairInner :=
  match zwo with
  | .nil => .empty
  | .cons pr rest =>
    let r := pairInnerOfSndFiltered rest vt
    if natBucketScan (vt.get 8 (natKey pr.fst)) pr.fst == 1 then
      PairInner.ins pr r 8 (byteOf pr.snd)
    else r
termination_by structural zwo

def revZwoBucketOf (k : Nat) (vbool : NatList) : FieldPairList → FieldPairList
  | .nil => .nil
  | .cons pr rest =>
    if CompressWrapPure.natInList vbool pr.fst == 1 && sameBucket 8 (byteOf pr.snd) k then
      .cons pr (revZwoBucketOf k vbool rest)
    else revZwoBucketOf k vbool rest

theorem pairInnerOfSndFiltered_get (zwo : FieldPairList) (vbool : NatList) (k : Nat) :
    (pairInnerOfSndFiltered zwo (NatSetTrie.ofList vbool)).get 8 k =
      revZwoBucketOf k vbool zwo := by
  induction zwo with
  | nil => rfl
  | cons pr rest ih =>
    unfold pairInnerOfSndFiltered revZwoBucketOf
    dsimp only
    rw [natInTrie_eq]
    by_cases hv : (CompressWrapPure.natInList vbool pr.fst == 1) = true
    · simp only [hv, ↓reduceIte, Bool.true_and, PairInner.get_ins, ih]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, Bool.false_and, ih]

/-- Collect `pr.fst` for matching `pr.snd == col` from a pre-filtered `snd`-bucket, preserving
exact `collectAncestors` order via linear dedup over the small ancestor list. -/
@[circuit_noinline]
def collectAncsBucket (ps : FieldPairList) (col : Nat) (acc : NatList) : NatList :=
  match ps with
  | .nil => acc
  | .cons pr rest =>
    let acc1 :=
      if pr.snd == col then
        if natBucketScan acc pr.fst == 1 then acc else .cons pr.fst acc
      else acc
    collectAncsBucket rest col acc1
termination_by structural ps

theorem collectAncsBucket_revZwo (zwo : FieldPairList) (vbool : NatList) (col : Nat)
    (acc : NatList) :
    collectAncsBucket (revZwoBucketOf (byteOf col) vbool zwo) col acc =
      CompressWrapPure.collectAncestors zwo vbool col acc := by
  induction zwo generalizing acc with
  | nil => rfl
  | cons pr rest ih =>
    unfold revZwoBucketOf CompressWrapPure.collectAncestors
    dsimp only
    by_cases hv : (CompressWrapPure.natInList vbool pr.fst == 1) = true
    · by_cases hs : sameBucket 8 (byteOf pr.snd) (byteOf col) = true
      · simp only [hv, hs, Bool.and_self, ↓reduceIte, collectAncsBucket, natBucketScan_eq,
          CompressWrapPure.addFieldUniq, Bool.and_true, ih]
      · have hne : pr.snd ≠ col := fun h => by
          rw [h, sameBucket_refl] at hs
          exact hs rfl
        have hbeq : (pr.snd == col) = false := beq_false_of_ne hne
        simp only [hv, hs, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hbeq, Bool.false_and, ih]
    · simp only [hv, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ih]

structure ColAncs where
  col : Nat
  ancs : NatList

inductive AncList where
  | nil
  | cons (hd : ColAncs) (tl : AncList)

@[circuit_noinline]
def buildAncList (xs : NatList) (revZwo : PairInner) : AncList :=
  match xs with
  | .nil => .nil
  | .cons x rest =>
    let ancs := collectAncsBucket (revZwo.get 8 (byteOf x)) x (.cons x .nil)
    .cons { col := x, ancs := ancs } (buildAncList rest revZwo)
termination_by structural xs

def AncList.Matches (zwo : FieldPairList) (vbool : NatList) : NatList → AncList → Prop
  | .nil, .nil => True
  | .cons x xs, .cons ca cas =>
    ca.col = x ∧
    ca.ancs = CompressWrapPure.collectAncestors zwo vbool x (.cons x .nil) ∧
    AncList.Matches zwo vbool xs cas
  | _, _ => False

theorem buildAncList_matches (xs : NatList) (zwo : FieldPairList) (vbool : NatList) :
    AncList.Matches zwo vbool xs (buildAncList xs (pairInnerOfSndFiltered zwo (NatSetTrie.ofList vbool))) := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    refine ⟨rfl, ?_, ih⟩
    rw [pairInnerOfSndFiltered_get, collectAncsBucket_revZwo]

@[circuit_noinline]
def ancDisjOneFast (a : Nat) (bs : NatList) (dt : PairOuter) : Nat :=
  match bs with
  | .nil => 0
  | .cons b rest =>
    if pairOuterHas dt a b == 1 || pairOuterHas dt b a == 1 then 1
    else ancDisjOneFast a rest dt
termination_by structural bs

theorem ancDisjOneFast_ofList (a : Nat) (bs : NatList) (disj : FieldPairList) :
    ancDisjOneFast a bs (PairOuter.ofList disj) = CompressWrapPure.ancDisjOne a bs disj := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold ancDisjOneFast CompressWrapPure.ancDisjOne
    rw [pairOuterHas_ofList, pairOuterHas_ofList, ih]

@[circuit_noinline]
def ancDisjListsFast (as_ bs : NatList) (dt : PairOuter) : Nat :=
  match as_ with
  | .nil => 0
  | .cons a rest =>
    if ancDisjOneFast a bs dt == 1 then 1 else ancDisjListsFast rest bs dt
termination_by structural as_

theorem ancDisjListsFast_ofList (as_ bs : NatList) (disj : FieldPairList) :
    ancDisjListsFast as_ bs (PairOuter.ofList disj) = CompressWrapPure.ancDisjLists as_ bs disj := by
  induction as_ with
  | nil => rfl
  | cons a rest ih =>
    unfold ancDisjListsFast CompressWrapPure.ancDisjLists
    rw [ancDisjOneFast_ofList, ih]

@[circuit_noinline]
def allDisjWithAncs (v : Nat) (av : NatList) (colAncs : AncList) (dt : PairOuter) : Nat :=
  match colAncs with
  | .nil => 1
  | .cons ca rest =>
    if v != ca.col && ancDisjListsFast av ca.ancs dt == 1 then
      allDisjWithAncs v av rest dt
    else 0
termination_by structural colAncs

theorem allDisjWithAncs_spec (facts : BoolFacts) (v : Nat) (cols : NatList) (colAncs : AncList)
    (hm : AncList.Matches facts.zwo facts.vbool cols colAncs) :
    allDisjWithAncs v (CompressWrapPure.collectAncestors facts.zwo facts.vbool v (.cons v .nil))
      colAncs (PairOuter.ofList facts.disj) =
      CompressWrapPure.allDisjWith facts v cols := by
  induction cols generalizing colAncs with
  | nil =>
    cases colAncs with
    | nil => rfl
    | cons _ _ => exact False.elim hm
  | cons c rest ih =>
    cases colAncs with
    | nil => exact False.elim hm
    | cons ca cas =>
      obtain ⟨hcol, hanc, hrest⟩ := hm
      unfold allDisjWithAncs CompressWrapPure.allDisjWith CompressWrapPure.varsDisjoint
      rw [hcol, hanc, ancDisjListsFast_ofList]
      by_cases hveq : v = c
      · simp [hveq]
      · have hne : (v != c) = true := bne_iff_ne.mpr hveq
        have hbeq : (v == c) = false := beq_false_of_ne hveq
        simp only [hne, hbeq, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hd : (CompressWrapPure.ancDisjLists
            (CompressWrapPure.collectAncestors facts.zwo facts.vbool v (.cons v .nil))
            (CompressWrapPure.collectAncestors facts.zwo facts.vbool c (.cons c .nil))
            facts.disj == 1) = true
        · simp only [hd, ↓reduceIte, ih cas hrest]
        · simp only [hd, Bool.false_eq_true, ↓reduceIte]

@[circuit_noinline]
def liftLeSumsInnerFast (u : Nat) (colAncs vsAncs : AncList) (dt : PairOuter)
    (acc : PairAcc) : PairAcc :=
  match vsAncs with
  | .nil => acc
  | .cons va rest =>
    let acc1 :=
      if u != va.col && allDisjWithAncs va.col va.ancs colAncs dt == 1 then
        pairAccAdd acc u va.col
      else acc
    liftLeSumsInnerFast u colAncs rest dt acc1
termination_by structural vsAncs

theorem liftLeSumsInnerFast_spec (u : Nat) (cols vs : NatList) (colAncs vsAncs : AncList)
    (facts : BoolFacts) (hcols : AncList.Matches facts.zwo facts.vbool cols colAncs)
    (hvs : AncList.Matches facts.zwo facts.vbool vs vsAncs)
    {acc : PairAcc} (hacc : acc.Inv) :
    (liftLeSumsInnerFast u colAncs vsAncs (PairOuter.ofList facts.disj) acc).Inv ∧
    (liftLeSumsInnerFast u colAncs vsAncs (PairOuter.ofList facts.disj) acc).list =
      liftLeSumsInner u cols vs facts acc.list := by
  induction vs generalizing vsAncs acc with
  | nil =>
    cases vsAncs with
    | nil => exact ⟨hacc, rfl⟩
    | cons _ _ => exact False.elim hvs
  | cons v rest ih =>
    cases vsAncs with
    | nil => exact False.elim hvs
    | cons va vas =>
      obtain ⟨hvcol, hvanc, hvrest⟩ := hvs
      unfold liftLeSumsInnerFast liftLeSumsInner
      dsimp only
      rw [hvcol, hvanc, allDisjWithAncs_spec facts v cols colAncs hcols]
      by_cases hc : (u != v && CompressWrapPure.allDisjWith facts v cols == 1) = true
      · simp only [hc, ↓reduceIte]
        obtain ⟨h1, hl1⟩ := pairAccAdd_spec hacc u v
        obtain ⟨h2, hl2⟩ := ih vas hvrest h1
        exact ⟨h2, by rw [hl2, hl1]⟩
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ih vas hvrest hacc

@[circuit_noinline]
def liftLeSumsLoop (leSums : ExclEdgeList) (vt : NatSetTrie) (revZwo : PairInner)
    (vboolAncs : AncList) (dt : PairOuter) (acc : PairAcc) : FieldPairList :=
  match leSums with
  | .nil => acc.list
  | .cons ls rest =>
    let acc1 :=
      if natBucketScan (vt.get 8 (natKey ls.uCol)) ls.uCol == 1 &&
         allInTrie ls.cols vt == 1 && fieldLe128 (natListLen ls.cols) == 1 then
        liftLeSumsInnerFast ls.uCol (buildAncList ls.cols revZwo) vboolAncs dt acc
      else acc
    liftLeSumsLoop rest vt revZwo vboolAncs dt acc1
termination_by structural leSums

theorem liftLeSumsLoop_spec (leSums : ExclEdgeList) (vbool : NatList) (facts : BoolFacts)
    (vboolAncs : AncList) (hvb : AncList.Matches facts.zwo facts.vbool vbool vboolAncs)
    {acc : PairAcc} (hacc : acc.Inv) :
    liftLeSumsLoop leSums (NatSetTrie.ofList vbool)
      (pairInnerOfSndFiltered facts.zwo (NatSetTrie.ofList facts.vbool))
      vboolAncs (PairOuter.ofList facts.disj) acc =
      CompressWrapPure.liftLeSums leSums vbool facts acc.list := by
  induction leSums generalizing acc with
  | nil => rfl
  | cons ls rest ih =>
    unfold liftLeSumsLoop CompressWrapPure.liftLeSums
    dsimp only
    rw [natInTrie_eq, allInTrie_ofList]
    by_cases hc : (CompressWrapPure.natInList vbool ls.uCol == 1 &&
        CompressWrapPure.allInList ls.cols vbool == 1 &&
        fieldLe128 (natListLen ls.cols) == 1) = true
    · simp only [hc, ↓reduceIte]
      have hcols := buildAncList_matches ls.cols facts.zwo facts.vbool
      obtain ⟨h1, hl1⟩ := liftLeSumsInnerFast_spec ls.uCol ls.cols vbool _ vboolAncs facts hcols hvb hacc
      rw [ih h1, hl1]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact ih hacc

@[circuit_noinline]
def liftLeSumsFast (leSums : ExclEdgeList) (vbool : NatList) (facts : BoolFacts)
    (disj : FieldPairList) : FieldPairList :=
  match leSums with
  | .nil => disj
  | .cons _ _ =>
    let vt := NatSetTrie.ofList vbool
    let fvt := NatSetTrie.ofList facts.vbool
    let revZwo := pairInnerOfSndFiltered facts.zwo fvt
    let vboolAncs := buildAncList vbool revZwo
    let dt := PairOuter.ofList facts.disj
    liftLeSumsLoop leSums vt revZwo vboolAncs dt (PairAcc.ofList disj)

theorem liftLeSums_eq_fast (leSums : ExclEdgeList) (vbool : NatList) (facts : BoolFacts)
    (disj : FieldPairList) :
    CompressWrapPure.liftLeSums leSums vbool facts disj =
      liftLeSumsFast leSums vbool facts disj := by
  cases leSums with
  | nil => rfl
  | cons ls rest =>
    exact (liftLeSumsLoop_spec (.cons ls rest) vbool facts _
      (buildAncList_matches vbool facts.zwo facts.vbool) (PairAcc.inv_ofList disj)).symm

/-! ### Incremental `PairAcc` batch-insert helpers (`addPairsWith`, `addCliquePairs`, `addCrossPairs`, `addZwoList`) -/

@[circuit_noinline]
def addPairsWithAcc (u : Nat) (vs : NatList) (acc : PairAcc) : PairAcc :=
  match vs with
  | .nil => acc
  | .cons v rest =>
    let acc1 := if u == v then acc else pairAccAdd acc u v
    addPairsWithAcc u rest acc1
termination_by structural vs

theorem addPairsWithAcc_spec (u : Nat) (vs : NatList) {acc : PairAcc} (h : acc.Inv) :
    (addPairsWithAcc u vs acc).Inv ∧
    (addPairsWithAcc u vs acc).list = CompressWrapPure.addPairsWith u vs acc.list := by
  induction vs generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons v rest ih =>
    unfold addPairsWithAcc CompressWrapPure.addPairsWith
    dsimp only
    by_cases heq : (u == v) = true
    · simp only [heq, ↓reduceIte]
      exact ih h
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, hl1⟩ := pairAccAdd_spec h u v
      obtain ⟨h2, hl2⟩ := ih h1
      exact ⟨h2, by rw [hl2, hl1]⟩

@[circuit_noinline]
def addPairsWithFast (u : Nat) (vs : NatList) (disj : FieldPairList) : FieldPairList :=
  match vs with
  | .nil => disj
  | .cons _ _ => (addPairsWithAcc u vs (PairAcc.ofList disj)).list

theorem addPairsWith_eq_fast (u : Nat) (vs : NatList) (disj : FieldPairList) :
    CompressWrapPure.addPairsWith u vs disj = addPairsWithFast u vs disj := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    exact (addPairsWithAcc_spec u (.cons v rest) (PairAcc.inv_ofList disj)).2.symm

@[circuit_noinline]
def addCliquePairsAcc (vs : NatList) (acc : PairAcc) : PairAcc :=
  match vs with
  | .nil => acc
  | .cons v rest => addCliquePairsAcc rest (addPairsWithAcc v rest acc)
termination_by structural vs

theorem addCliquePairsAcc_spec (vs : NatList) {acc : PairAcc} (h : acc.Inv) :
    (addCliquePairsAcc vs acc).Inv ∧
    (addCliquePairsAcc vs acc).list = CompressWrapPure.addCliquePairs vs acc.list := by
  induction vs generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons v rest ih =>
    unfold addCliquePairsAcc CompressWrapPure.addCliquePairs
    obtain ⟨h1, hl1⟩ := addPairsWithAcc_spec v rest h
    obtain ⟨h2, hl2⟩ := ih h1
    exact ⟨h2, by rw [hl2, hl1]⟩

@[circuit_noinline]
def addCliquePairsFast (vs : NatList) (disj : FieldPairList) : FieldPairList :=
  match vs with
  | .nil => disj
  | .cons _ .nil => disj
  | .cons _ _ => (addCliquePairsAcc vs (PairAcc.ofList disj)).list

theorem addCliquePairs_eq_fast (vs : NatList) (disj : FieldPairList) :
    CompressWrapPure.addCliquePairs vs disj = addCliquePairsFast vs disj := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    cases rest with
    | nil => rfl
    | cons v2 rest2 =>
      exact (addCliquePairsAcc_spec (.cons v (.cons v2 rest2)) (PairAcc.inv_ofList disj)).2.symm

@[circuit_noinline]
def addCrossPairsAcc (as_ bs : NatList) (acc : PairAcc) : PairAcc :=
  match as_ with
  | .nil => acc
  | .cons a rest => addCrossPairsAcc rest bs (addPairsWithAcc a bs acc)
termination_by structural as_

theorem addCrossPairsAcc_spec (as_ bs : NatList) {acc : PairAcc} (h : acc.Inv) :
    (addCrossPairsAcc as_ bs acc).Inv ∧
    (addCrossPairsAcc as_ bs acc).list = CompressWrapPure.addCrossPairs as_ bs acc.list := by
  induction as_ generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons a rest ih =>
    unfold addCrossPairsAcc CompressWrapPure.addCrossPairs
    obtain ⟨h1, hl1⟩ := addPairsWithAcc_spec a bs h
    obtain ⟨h2, hl2⟩ := ih h1
    exact ⟨h2, by rw [hl2, hl1]⟩

@[circuit_noinline]
def addCrossPairsFast (as_ bs : NatList) (disj : FieldPairList) : FieldPairList :=
  match as_, bs with
  | .cons _ _, .cons _ _ => (addCrossPairsAcc as_ bs (PairAcc.ofList disj)).list
  | _, _ => disj

theorem addCrossPairs_nil_right (as_ : NatList) (disj : FieldPairList) :
    CompressWrapPure.addCrossPairs as_ .nil disj = disj := by
  induction as_ generalizing disj with
  | nil => rfl
  | cons a rest ih => exact ih disj

theorem addCrossPairs_eq_fast (as_ bs : NatList) (disj : FieldPairList) :
    CompressWrapPure.addCrossPairs as_ bs disj = addCrossPairsFast as_ bs disj := by
  cases as_ with
  | nil => cases bs <;> rfl
  | cons a ra =>
    cases bs with
    | nil => exact addCrossPairs_nil_right (.cons a ra) disj
    | cons b rb =>
      exact (addCrossPairsAcc_spec (.cons a ra) (.cons b rb) (PairAcc.inv_ofList disj)).2.symm

@[circuit_noinline]
def addZwoListAcc (s : Nat) (vs : NatList) (acc : PairAcc) : PairAcc :=
  match vs with
  | .nil => acc
  | .cons v rest => addZwoListAcc s rest (pairAccAdd acc s v)
termination_by structural vs

theorem addZwoListAcc_spec (s : Nat) (vs : NatList) {acc : PairAcc} (h : acc.Inv) :
    (addZwoListAcc s vs acc).Inv ∧
    (addZwoListAcc s vs acc).list = CompressWrapPure.addZwoList s vs acc.list := by
  induction vs generalizing acc with
  | nil => exact ⟨h, rfl⟩
  | cons v rest ih =>
    unfold addZwoListAcc CompressWrapPure.addZwoList
    obtain ⟨h1, hl1⟩ := pairAccAdd_spec h s v
    obtain ⟨h2, hl2⟩ := ih h1
    exact ⟨h2, by rw [hl2, hl1]⟩

@[circuit_noinline]
def addZwoListFast (s : Nat) (vs : NatList) (zwo : FieldPairList) : FieldPairList :=
  match vs with
  | .nil => zwo
  | .cons _ _ => (addZwoListAcc s vs (PairAcc.ofList zwo)).list

theorem addZwoList_eq_fast (s : Nat) (vs : NatList) (zwo : FieldPairList) :
    CompressWrapPure.addZwoList s vs zwo = addZwoListFast s vs zwo := by
  cases vs with
  | nil => rfl
  | cons v rest =>
    exact (addZwoListAcc_spec s (.cons v rest) (PairAcc.inv_ofList zwo)).2.symm


/-! ### Indexed `BoolFacts` for `allDisjWith`, `affNonnegUb`, and single-pass VK admission -/

/-- Pre-indexed `BoolFacts` bundle built once per circuit when lite or full facts are computed. -/
structure FactsIdx where
  facts : BoolFacts
  zvarsTrie : NatSetTrie
  vboolTrie : NatSetTrie
  zwoOuter : PairOuter
  disjOuter : PairOuter
  revZwo : PairInner

def FactsIdx.Inv (idx : FactsIdx) : Prop :=
  idx.zvarsTrie = NatSetTrie.ofList idx.facts.zvars ∧
  idx.vboolTrie = NatSetTrie.ofList idx.facts.vbool ∧
  idx.zwoOuter = PairOuter.ofList idx.facts.zwo ∧
  idx.disjOuter = PairOuter.ofList idx.facts.disj ∧
  idx.revZwo = pairInnerOfSndFiltered idx.facts.zwo idx.vboolTrie

@[circuit_inline]
def FactsIdx.empty : FactsIdx :=
  { facts := emptyBoolFacts
    zvarsTrie := .leaf .nil
    vboolTrie := .leaf .nil
    zwoOuter := .empty
    disjOuter := .empty
    revZwo := .empty }

@[circuit_noinline]
def FactsIdx.ofLite (f : BoolFacts) : FactsIdx :=
  { facts := f
    zvarsTrie := NatSetTrie.ofList f.zvars
    vboolTrie := NatSetTrie.ofList f.vbool
    zwoOuter := .empty
    disjOuter := .empty
    revZwo := .empty }

@[circuit_noinline]
def FactsIdx.ofFull (f : BoolFacts) : FactsIdx :=
  let vt := NatSetTrie.ofList f.vbool
  { facts := f
    zvarsTrie := NatSetTrie.ofList f.zvars
    vboolTrie := vt
    zwoOuter := PairOuter.ofList f.zwo
    disjOuter := PairOuter.ofList f.disj
    revZwo := pairInnerOfSndFiltered f.zwo vt }

theorem FactsIdx.inv_ofLite (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) :
    (FactsIdx.ofLite (buildBoolFactsLite nodes nc zeros affsRev)).Inv := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;>
    simp [FactsIdx.ofLite, buildBoolFactsLite, PairOuter.ofList, pairInnerOfSndFiltered]

theorem FactsIdx.inv_ofFull (f : BoolFacts) : (FactsIdx.ofFull f).Inv :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

@[circuit_inline]
def collectAncsIdx (idx : FactsIdx) (col : Nat) : NatList :=
  collectAncsBucket (idx.revZwo.get 8 (byteOf col)) col (.cons col .nil)

theorem collectAncsIdx_eq {idx : FactsIdx} (h : idx.Inv) (col : Nat) :
    collectAncsIdx idx col =
      CompressWrapPure.collectAncestors idx.facts.zwo idx.facts.vbool col (.cons col .nil) := by
  unfold collectAncsIdx
  rw [h.2.2.2.2, h.2.1, pairInnerOfSndFiltered_get, collectAncsBucket_revZwo]

private theorem ancDisjOne_of_empty (a : Nat) (bs : NatList) {disj : FieldPairList}
    (h : PairOuter.ofList disj = .empty) :
    CompressWrapPure.ancDisjOne a bs disj = 0 := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    unfold CompressWrapPure.ancDisjOne
    have h1 : CompressWrapPure.pairInList disj a b = 0 := by
      rw [← pairOuterHas_ofList, h]; rfl
    have h2 : CompressWrapPure.pairInList disj b a = 0 := by
      rw [← pairOuterHas_ofList, h]; rfl
    simp [h1, h2, ih]

private theorem ancDisjLists_of_empty (as_ bs : NatList) {disj : FieldPairList}
    (h : PairOuter.ofList disj = .empty) :
    CompressWrapPure.ancDisjLists as_ bs disj = 0 := by
  induction as_ with
  | nil => rfl
  | cons a rest ih =>
    unfold CompressWrapPure.ancDisjLists
    rw [ancDisjOne_of_empty a bs h]
    exact ih

@[circuit_noinline]
def allDisjWithAncLoop (idx : FactsIdx) (col : Nat) (au : NatList) (cols : NatList) : Nat :=
  match cols with
  | .nil => 1
  | .cons c rest =>
    if col != c && ancDisjListsFast au (collectAncsIdx idx c) idx.disjOuter == 1 then
      allDisjWithAncLoop idx col au rest
    else 0
termination_by structural cols

theorem allDisjWithAncLoop_eq {idx : FactsIdx} (h : idx.Inv) (col : Nat) (cols : NatList) :
    allDisjWithAncLoop idx col (collectAncsIdx idx col) cols =
      CompressWrapPure.allDisjWith idx.facts col cols := by
  induction cols with
  | nil => rfl
  | cons c rest ih =>
    unfold allDisjWithAncLoop CompressWrapPure.allDisjWith CompressWrapPure.varsDisjoint
    have hancEq : ancDisjListsFast (collectAncsIdx idx col) (collectAncsIdx idx c) idx.disjOuter =
        CompressWrapPure.ancDisjLists
          (CompressWrapPure.collectAncestors idx.facts.zwo idx.facts.vbool col (.cons col .nil))
          (CompressWrapPure.collectAncestors idx.facts.zwo idx.facts.vbool c (.cons c .nil))
          idx.facts.disj := by
      rw [collectAncsIdx_eq h col, collectAncsIdx_eq h c, h.2.2.2.1, ancDisjListsFast_ofList]
    rw [hancEq]
    by_cases heq : col = c
    · simp [heq]
    · have hne : (col != c) = true := bne_iff_ne.mpr heq
      have hbeq : (col == c) = false := beq_false_of_ne heq
      simp only [hne, hbeq, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : (CompressWrapPure.ancDisjLists
          (CompressWrapPure.collectAncestors idx.facts.zwo idx.facts.vbool col (.cons col .nil))
          (CompressWrapPure.collectAncestors idx.facts.zwo idx.facts.vbool c (.cons c .nil))
          idx.facts.disj == 1) = true
      · simp only [hd, ↓reduceIte]; exact ih
      · simp only [hd, Bool.false_eq_true, ↓reduceIte]

@[circuit_inline]
def allDisjWithAncIdx (idx : FactsIdx) (col : Nat) (au : NatList) (cols : NatList) : Nat :=
  match cols with
  | .nil => 1
  | .cons _ _ =>
    match idx.disjOuter with
    | .empty => 0
    | _ => allDisjWithAncLoop idx col au cols

theorem allDisjWithAncIdx_eq {idx : FactsIdx} (h : idx.Inv) (col : Nat) (cols : NatList) :
    allDisjWithAncIdx idx col (collectAncsIdx idx col) cols =
      CompressWrapPure.allDisjWith idx.facts col cols := by
  cases cols with
  | nil => rfl
  | cons c rest =>
    unfold allDisjWithAncIdx
    cases hd : idx.disjOuter with
    | empty =>
      have hemp : PairOuter.ofList idx.facts.disj = .empty := h.2.2.2.1.symm.trans hd
      unfold CompressWrapPure.allDisjWith CompressWrapPure.varsDisjoint
      by_cases heq : col = c
      · simp [heq]
      · have hbeq : (col == c) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rw [ancDisjLists_of_empty _ _ hemp]
        rfl
    | leaf _ => exact allDisjWithAncLoop_eq h col (.cons c rest)
    | node _ _ => exact allDisjWithAncLoop_eq h col (.cons c rest)

@[circuit_noinline]
def affDropZerosIdx (ts : AffTermList) (zt : NatSetTrie) : AffTermList :=
  match ts with
  | .nil => .nil
  | .cons t rest =>
    if natBucketScan (zt.get 8 (natKey t.col)) t.col == 1 then affDropZerosIdx rest zt
    else .cons t (affDropZerosIdx rest zt)
termination_by structural ts

theorem affDropZerosIdx_eq (ts : AffTermList) (zvars : NatList) :
    affDropZerosIdx ts (NatSetTrie.ofList zvars) = CompressWrapPure.affDropZeros ts zvars := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    unfold affDropZerosIdx CompressWrapPure.affDropZeros
    rw [natInTrie_eq, ih]

@[circuit_noinline]
def partitionAffTermsIdx (ts : AffTermList) (vt : NatSetTrie) : PartitionAffOut :=
  match ts with
  | .nil => { ok := 1, posTerms := .nil, negCols := .nil, posSmall := 1 }
  | .cons t rest =>
    if natBucketScan (vt.get 8 (natKey t.col)) t.col == 0 then
      { ok := 0, posTerms := .nil, negCols := .nil, posSmall := 0 }
    else
      let r := partitionAffTermsIdx rest vt
      if r.ok == 0 then { ok := 0, posTerms := .nil, negCols := .nil, posSmall := 0 }
      else if glIsZero t.coeff == 0 && fieldLeU24 t.coeff == 1 then
        let sm := if fieldLe64 t.coeff == 1 && r.posSmall == 1 then 1 else 0
        { ok := 1, posTerms := .cons t r.posTerms, negCols := r.negCols, posSmall := sm }
      else
        let ng := fieldIsNegLe64 t.coeff
        if ng.fst == 1 then
          { ok := 1, posTerms := r.posTerms, negCols := pushCopies t.col ng.snd r.negCols
            posSmall := r.posSmall }
        else { ok := 0, posTerms := .nil, negCols := .nil, posSmall := 0 }
termination_by structural ts

theorem partitionAffTermsIdx_eq (ts : AffTermList) (vbool : NatList) :
    partitionAffTermsIdx ts (NatSetTrie.ofList vbool) =
      CompressWrapPure.partitionAffTerms ts vbool := by
  induction ts with
  | nil => rfl
  | cons t rest ih =>
    unfold partitionAffTermsIdx CompressWrapPure.partitionAffTerms
    rw [natInTrie_eq, ih]

@[circuit_noinline]
def insertCliqueAnc (idx : FactsIdx) (cliques : CliqueList) (col : Nat) (au : NatList)
    (coeff : Nat) : CliqueList :=
  match cliques with
  | .nil => .cons { cols := .cons col .nil, maxCoeff := coeff } .nil
  | .cons cl rest =>
    if allDisjWithAncIdx idx col au cl.cols == 1 then
      let mc := if cl.maxCoeff < coeff then coeff else cl.maxCoeff
      .cons { cols := .cons col cl.cols, maxCoeff := mc } rest
    else .cons cl (insertCliqueAnc idx rest col au coeff)
termination_by structural cliques

theorem insertCliqueAnc_eq {idx : FactsIdx} (h : idx.Inv) (cliques : CliqueList)
    (col coeff : Nat) :
    insertCliqueAnc idx cliques col (collectAncsIdx idx col) coeff =
      CompressWrapPure.insertClique idx.facts cliques col coeff := by
  induction cliques with
  | nil => rfl
  | cons cl rest ih =>
    unfold insertCliqueAnc CompressWrapPure.insertClique
    rw [allDisjWithAncIdx_eq h col cl.cols, ih]

@[circuit_noinline]
def buildCliquesIdx (idx : FactsIdx) (posTerms : AffTermList) (cliques : CliqueList) : CliqueList :=
  match posTerms with
  | .nil => cliques
  | .cons t rest =>
    let cliques1 :=
      match cliques with
      | .nil => .cons { cols := .cons t.col .nil, maxCoeff := t.coeff } .nil
      | .cons _ _ =>
        match idx.disjOuter with
        | .empty =>
          insertCliqueAnc idx cliques t.col (.cons t.col .nil) t.coeff
        | _ =>
          insertCliqueAnc idx cliques t.col (collectAncsIdx idx t.col) t.coeff
    buildCliquesIdx idx rest cliques1
termination_by structural posTerms

private theorem insertCliqueAnc_empty {idx : FactsIdx}
    (hemp : idx.disjOuter = .empty) (cliques : CliqueList) (col coeff : Nat) (au : NatList) :
    insertCliqueAnc idx cliques col au coeff =
      insertCliqueAnc idx cliques col (collectAncsIdx idx col) coeff := by
  induction cliques with
  | nil => rfl
  | cons cl rest ih =>
    unfold insertCliqueAnc
    cases cl.cols with
    | nil => rfl
    | cons _ _ =>
      simp only [allDisjWithAncIdx, hemp, ih]

theorem buildCliquesIdx_eq {idx : FactsIdx} (h : idx.Inv) (posTerms : AffTermList)
    (cliques : CliqueList) :
    buildCliquesIdx idx posTerms cliques =
      CompressWrapPure.buildCliques idx.facts posTerms cliques := by
  induction posTerms generalizing cliques with
  | nil => rfl
  | cons t rest ih =>
    unfold buildCliquesIdx CompressWrapPure.buildCliques
    dsimp only
    cases cliques with
    | nil =>
      exact ih (.cons { cols := .cons t.col .nil, maxCoeff := t.coeff } .nil)
    | cons cl cr =>
      cases hd : idx.disjOuter with
      | empty =>
        rw [insertCliqueAnc_empty hd, insertCliqueAnc_eq h]
        exact ih _
      | leaf _ =>
        rw [insertCliqueAnc_eq h]
        exact ih _
      | node _ _ =>
        rw [insertCliqueAnc_eq h]
        exact ih _

@[circuit_noinline]
def allPairsDisjointIdx (idx : FactsIdx) (xs : NatList) : Nat :=
  match xs with
  | .nil => 1
  | .cons _ .nil => 1
  | .cons x rest =>
    match idx.disjOuter with
    | .empty => 0
    | _ =>
      if allDisjWithAncLoop idx x (collectAncsIdx idx x) rest == 1 then
        allPairsDisjointIdx idx rest
      else 0
termination_by structural xs

theorem allPairsDisjointIdx_eq {idx : FactsIdx} (h : idx.Inv) (xs : NatList) :
    allPairsDisjointIdx idx xs = CompressWrapPure.allPairsDisjoint idx.facts xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases rest with
    | nil => rfl
    | cons y ry =>
      unfold allPairsDisjointIdx CompressWrapPure.allPairsDisjoint
      cases hd : idx.disjOuter with
      | empty =>
        have hemp : PairOuter.ofList idx.facts.disj = .empty := h.2.2.2.1.symm.trans hd
        unfold CompressWrapPure.allDisjWith CompressWrapPure.varsDisjoint
        by_cases heq : x = y
        · simp [heq]
        · have hbeq : (x == y) = false := beq_false_of_ne heq
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [ancDisjLists_of_empty _ _ hemp]
          rfl
      | leaf _ =>
        rw [allDisjWithAncLoop_eq h x (.cons y ry), ih]
      | node _ _ =>
        rw [allDisjWithAncLoop_eq h x (.cons y ry), ih]

@[circuit_noinline]
def placeNegInBucketsAnc (idx : FactsIdx) (buckets : NegBucketList) (n : Nat)
    (an : NatList) : PlaceNegOut :=
  match buckets with
  | .nil => { ok := 0, buckets := .nil }
  | .cons bk rest =>
    let dom := n == bk.posCol || pairOuterHas idx.zwoOuter bk.posCol n == 1
    if dom && allDisjWithAncIdx idx n an bk.placed == 1 then
      { ok := 1, buckets := .cons { posCol := bk.posCol, placed := .cons n bk.placed } rest }
    else
      let r := placeNegInBucketsAnc idx rest n an
      { ok := r.ok, buckets := .cons bk r.buckets }
termination_by structural buckets

theorem placeNegInBucketsAnc_eq {idx : FactsIdx} (h : idx.Inv) (buckets : NegBucketList)
    (n : Nat) :
    placeNegInBucketsAnc idx buckets n (collectAncsIdx idx n) =
      CompressWrapPure.placeNegInBuckets idx.facts idx.facts.zwo buckets n := by
  induction buckets with
  | nil => rfl
  | cons bk rest ih =>
    unfold placeNegInBucketsAnc CompressWrapPure.placeNegInBuckets
    dsimp only
    rw [h.2.2.1, pairOuterHas_ofList, allDisjWithAncIdx_eq h n bk.placed, ih]

@[circuit_noinline]
def matchAllNegsIdx (idx : FactsIdx) (buckets : NegBucketList) (negs : NatList) : Nat :=
  match negs with
  | .nil => 1
  | .cons n rest =>
    let an :=
      match idx.disjOuter with
      | .empty => .cons n .nil
      | _ => collectAncsIdx idx n
    let r := placeNegInBucketsAnc idx buckets n an
    if r.ok == 1 then matchAllNegsIdx idx r.buckets rest else 0
termination_by structural negs

private theorem placeNegInBucketsAnc_empty {idx : FactsIdx}
    (hemp : idx.disjOuter = .empty) (buckets : NegBucketList) (n : Nat) (an : NatList) :
    placeNegInBucketsAnc idx buckets n an =
      placeNegInBucketsAnc idx buckets n (collectAncsIdx idx n) := by
  induction buckets with
  | nil => rfl
  | cons bk rest ih =>
    unfold placeNegInBucketsAnc
    cases bk.placed with
    | nil => simp only [allDisjWithAncIdx, ih]; rfl
    | cons _ _ => simp only [allDisjWithAncIdx, hemp, ih]

theorem matchAllNegsIdx_eq {idx : FactsIdx} (h : idx.Inv) (buckets : NegBucketList)
    (negs : NatList) :
    matchAllNegsIdx idx buckets negs =
      CompressWrapPure.matchAllNegs idx.facts idx.facts.zwo buckets negs := by
  induction negs generalizing buckets with
  | nil => rfl
  | cons n rest ih =>
    unfold matchAllNegsIdx CompressWrapPure.matchAllNegs
    dsimp only
    have hr :
        placeNegInBucketsAnc idx buckets n
          (match idx.disjOuter with | .empty => .cons n .nil | _ => collectAncsIdx idx n) =
        CompressWrapPure.placeNegInBuckets idx.facts idx.facts.zwo buckets n := by
      cases hd : idx.disjOuter with
      | empty =>
        rw [placeNegInBucketsAnc_empty hd, placeNegInBucketsAnc_eq h]
      | leaf _ =>
        exact placeNegInBucketsAnc_eq h buckets n
      | node _ _ =>
        exact placeNegInBucketsAnc_eq h buckets n
    rw [hr]
    by_cases hok : ((CompressWrapPure.placeNegInBuckets idx.facts idx.facts.zwo buckets n).ok == 1) = true
    · simp only [hok, ↓reduceIte]; exact ih _
    · simp only [hok, Bool.false_eq_true, ↓reduceIte]

@[circuit_noinline]
def affNonnegUbCoreIdx (idx : FactsIdx) (c : Nat) (ts : AffTermList) : NatPair :=
  let ts1 := affDropZerosIdx ts idx.zvarsTrie
  match ts1 with
  | .nil =>
    let ok := fieldLeU24 c
    { fst := ok, snd := if ok == 1 then c else 0 }
  | .cons _ _ =>
    let p := partitionAffTermsIdx ts1 idx.vboolTrie
    if p.ok == 0 || fieldLeU24 c == 0 then { fst := 0, snd := 0 }
    else
      let cliques := buildCliquesIdx idx p.posTerms .nil
      let cu := sumCliquesUb cliques c
      if cu.fst == 0 then { fst := 0, snd := 0 }
      else
        match p.negCols with
        | .nil => { fst := 1, snd := cu.snd }
        | .cons _ _ =>
          if fieldLe64 c == 0 || p.posSmall == 0 then { fst := 0, snd := 0 }
          else
            let r1 :=
              if glIsZero c == 1 then 0
              else if natListLen p.negCols ≤ c then 1
              else allPairsDisjointIdx idx p.negCols
            if r1 == 1 then { fst := 1, snd := cu.snd }
            else
              let r2 :=
                if glIsZero c == 1 then
                  match p.posTerms with
                  | .cons pt0 .nil =>
                    if glEq pt0.coeff 1 == 1 &&
                       hasZwoAff idx.facts.zaffs pt0.col c ts1 == 1 &&
                       allPairsDisjointIdx idx p.negCols == 1 then 1 else 0
                  | _ => 0
                else 0
              if r2 == 1 then { fst := 1, snd := 1 }
              else
                let buckets := expandPosBuckets p.posTerms
                let okM := matchAllNegsIdx idx buckets p.negCols
                { fst := okM, snd := if okM == 1 then cu.snd else 0 }

theorem affNonnegUbCoreIdx_eq {idx : FactsIdx} (h : idx.Inv) (c : Nat) (ts : AffTermList) :
    affNonnegUbCoreIdx idx c ts = CompressWrapPure.affNonnegUbCore idx.facts c ts := by
  unfold affNonnegUbCoreIdx CompressWrapPure.affNonnegUbCore
  dsimp only
  rw [h.1, affDropZerosIdx_eq]
  cases CompressWrapPure.affDropZeros ts idx.facts.zvars with
  | nil => rfl
  | cons t1 tr1 =>
    dsimp only
    rw [h.2.1, partitionAffTermsIdx_eq, buildCliquesIdx_eq h, allPairsDisjointIdx_eq h,
      matchAllNegsIdx_eq h]
    rfl

@[circuit_noinline]
def peelMboolsLoopIdx (idx : FactsIdx) (c : Nat) (cur : AffTermList)
    (mbools : AffNodeList) (vbool : NatList) (peeled : Nat) : Nat → NatPair
  | 0 => { fst := 0, snd := 0 }
  | fuel' + 1 =>
    let best := pickBestMbool cur mbools vbool 0 0 .nil
    if best.ok == 0 then { fst := 0, snd := 0 }
    else
      let sub := affTermsAdd cur (affTermsScale best.mb (glNeg 1)) 1024
      if sub.ok == 0 then { fst := 0, snd := 0 }
      else
        let p1 := peeled + 1
        let r := affNonnegUbCoreIdx idx c sub.terms
        if r.fst == 1 then
          let tot := p1 + r.snd
          if fieldLeU24 tot == 1 then { fst := 1, snd := tot }
          else { fst := 0, snd := 0 }
        else peelMboolsLoopIdx idx c sub.terms mbools vbool p1 fuel'
termination_by structural fuel => fuel

theorem peelMboolsLoopIdx_eq {idx : FactsIdx} (h : idx.Inv) (c : Nat) (mbools : AffNodeList)
    (vbool : NatList) (fuel : Nat) :
    ∀ (cur : AffTermList) (peeled : Nat),
      peelMboolsLoopIdx idx c cur mbools vbool peeled fuel =
        CompressWrapPure.peelMboolsLoop idx.facts c cur mbools vbool peeled fuel := by
  induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro cur peeled
    unfold peelMboolsLoopIdx CompressWrapPure.peelMboolsLoop
    dsimp only
    rw [affNonnegUbCoreIdx_eq h, ih]

@[circuit_noinline]
def affNonnegUbIdx (idx : FactsIdx) (c : Nat) (ts : AffTermList) : NatPair :=
  let r0 := affNonnegUbCoreIdx idx c ts
  if r0.fst == 1 then { fst := 1, snd := r0.snd }
  else
    match idx.facts.mbools with
    | .nil => { fst := 0, snd := 0 }
    | .cons _ _ =>
      if fieldLe64 c == 1 then
        let ts1 := affDropZerosIdx ts idx.zvarsTrie
        peelMboolsLoopIdx idx c ts1 idx.facts.mbools idx.facts.vbool 0 16
      else { fst := 0, snd := 0 }

theorem affNonnegUbIdx_eq {idx : FactsIdx} (h : idx.Inv) (c : Nat) (ts : AffTermList) :
    affNonnegUbIdx idx c ts = CompressWrapPure.affNonnegUb idx.facts c ts := by
  unfold affNonnegUbIdx CompressWrapPure.affNonnegUb
  dsimp only
  rw [affNonnegUbCoreIdx_eq h, h.1, affDropZerosIdx_eq, peelMboolsLoopIdx_eq h]
  rfl

@[circuit_noinline]
def nodeNonnegUbIdx (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    (idx : FactsIdx) (id : Nat) : Nat → NatPair
  | 0 =>
    let affRes := match priorAff affsRev nc id with
      | .some c ts => affNonnegUbIdx idx c ts
      | .none => { fst := 0, snd := 0 }
    if affRes.fst == 1 then { fst := 1, snd := affRes.snd }
    else { fst := 0, snd := 0 }
  | fuel' + 1 =>
    let affRes := match priorAff affsRev nc id with
      | .some c ts => affNonnegUbIdx idx c ts
      | .none => { fst := 0, snd := 0 }
    if affRes.fst == 1 then { fst := 1, snd := affRes.snd }
    else
      match sysNodeLookup nodes id with
      | .add x y =>
        let r1 := nodeNonnegUbIdx nodes nc affsRev idx x fuel'
        if r1.fst == 1 then
          let r2 := nodeNonnegUbIdx nodes nc affsRev idx y fuel'
          let s := r1.snd + r2.snd
          if r2.fst == 1 && fieldLeU24 s == 1 then { fst := 1, snd := s }
          else { fst := 0, snd := 0 }
        else { fst := 0, snd := 0 }
      | .mul x y =>
        let r1 := nodeNonnegUbIdx nodes nc affsRev idx x fuel'
        if r1.fst == 1 then
          let r2 := nodeNonnegUbIdx nodes nc affsRev idx y fuel'
          let pr := r1.snd * r2.snd
          if r2.fst == 1 && fieldLeU24 pr == 1 then { fst := 1, snd := pr }
          else { fst := 0, snd := 0 }
        else { fst := 0, snd := 0 }
      | _ => { fst := 0, snd := 0 }
termination_by structural fuel => fuel

theorem nodeNonnegUbIdx_eq (nodes : SysNodeList) (nc : Nat) (affsRev : OptAffList)
    {idx : FactsIdx} (h : idx.Inv) (fuel : Nat) :
    ∀ (id : Nat),
      nodeNonnegUbIdx nodes nc affsRev idx id fuel =
        CompressWrapPure.nodeNonnegUb nodes nc affsRev idx.facts id fuel := by
  induction fuel with
  | zero =>
    intro id
    unfold nodeNonnegUbIdx CompressWrapPure.nodeNonnegUb
    cases priorAff affsRev nc id with
    | none => rfl
    | some c ts => simp only [affNonnegUbIdx_eq h]
  | succ f ih =>
    intro id
    unfold nodeNonnegUbIdx CompressWrapPure.nodeNonnegUb
    have haff :
        (match priorAff affsRev nc id with
          | .some c ts => affNonnegUbIdx idx c ts
          | .none => { fst := 0, snd := 0 }) =
        (match priorAff affsRev nc id with
          | .some c ts => CompressWrapPure.affNonnegUb idx.facts c ts
          | .none => { fst := 0, snd := 0 }) := by
      cases priorAff affsRev nc id with
      | none => rfl
      | some c ts => exact affNonnegUbIdx_eq h c ts
    dsimp only
    rw [haff]
    cases sysNodeLookup nodes id with
    | add x y => simp only [ih]; rfl
    | mul x y => simp only [ih]; rfl
    | _ => rfl

/-! ### Indexed single-pass VK admission (`verifyBatchWithFloor_eq_fused_v2`) -/

structure FactsIdxCache where
  hasLite : Nat
  lite : FactsIdx
  hasFull : Nat
  full : FactsIdx

structure NatPairIdxCacheOut where
  res : NatPair
  fc : FactsIdxCache

structure NatIdxCacheOut where
  res : Nat
  fc : FactsIdxCache

@[circuit_inline]
def getLiteIdx (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (fc : FactsIdxCache) : FactsIdxCache :=
  if fc.hasLite == 1 then fc
  else { fc with hasLite := 1, lite := FactsIdx.ofLite (buildBoolFactsLite nodes nc zeros affsRev) }

@[circuit_inline]
def getFullIdx (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (fc : FactsIdxCache) : FactsIdxCache :=
  if fc.hasFull == 1 then fc
  else { fc with hasFull := 1, full := FactsIdx.ofFull (buildBoolFacts nodes nc zeros affsRev) }

private def FactsIdxCacheRel (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (fic : FactsIdxCache) (fc : FactsCache) : Prop :=
  fic.hasLite = fc.hasLite ∧
  fic.hasFull = fc.hasFull ∧
  (fic.hasLite == 1 → fic.lite.facts = fc.lite ∧ fic.lite.Inv) ∧
  (fic.hasFull == 1 → fic.full.facts = fc.full ∧ fic.full.Inv) ∧
  (fc.hasLite == 1 → fc.lite = buildBoolFactsLite nodes nc zeros affsRev) ∧
  (fc.hasFull == 1 → fc.full = buildBoolFacts nodes nc zeros affsRev)

private theorem getLiteIdx_rel (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) {fic : FactsIdxCache} {fc : FactsCache}
    (h : FactsIdxCacheRel nodes nc zeros affsRev fic fc) :
    let fic' := getLiteIdx nodes nc zeros affsRev fic
    let fc' := getLiteFacts nodes nc zeros affsRev fc
    FactsIdxCacheRel nodes nc zeros affsRev fic' fc' ∧
    fic'.lite.facts = fc'.lite ∧ fic'.lite.Inv := by
  unfold getLiteIdx getLiteFacts
  rcases h with ⟨hl, hf, hli, hfi, hlb, hfb⟩
  rw [hl]
  by_cases h1 : (fc.hasLite == 1) = true
  · have h1' : (fic.hasLite == 1) = true := by rw [hl]; exact h1
    obtain ⟨heq, hinv⟩ := hli h1'
    simp only [h1, ↓reduceIte]
    exact ⟨⟨hl, hf, hli, hfi, hlb, hfb⟩, heq, hinv⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨rfl, hf, fun _ => ⟨rfl, FactsIdx.inv_ofLite nodes nc zeros affsRev⟩,
      hfi, fun _ => rfl, hfb⟩, rfl, FactsIdx.inv_ofLite nodes nc zeros affsRev⟩

private theorem getFullIdx_rel (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) {fic : FactsIdxCache} {fc : FactsCache}
    (h : FactsIdxCacheRel nodes nc zeros affsRev fic fc) :
    let fic' := getFullIdx nodes nc zeros affsRev fic
    let fc' := getFullFacts nodes nc zeros affsRev fc
    FactsIdxCacheRel nodes nc zeros affsRev fic' fc' ∧
    fic'.full.facts = fc'.full ∧ fic'.full.Inv := by
  unfold getFullIdx getFullFacts
  rcases h with ⟨hl, hf, hli, hfi, hlb, hfb⟩
  rw [hf]
  by_cases h1 : (fc.hasFull == 1) = true
  · have h1' : (fic.hasFull == 1) = true := by rw [hf]; exact h1
    obtain ⟨heq, hinv⟩ := hfi h1'
    simp only [h1, ↓reduceIte]
    exact ⟨⟨hl, hf, hli, hfi, hlb, hfb⟩, heq, hinv⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨hl, rfl, hli, fun _ => ⟨rfl, FactsIdx.inv_ofFull _⟩, hlb, fun _ => rfl⟩,
      rfl, FactsIdx.inv_ofFull _⟩

@[circuit_noinline]
def circuitLanePullsLoopV2 (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList)
    (hasF : Nat) (idx : FactsIdx) (fc : FactsIdxCache) (pulls sendSum : Nat) :
    NatPairIdxCacheOut :=
  match lks with
  | .nil => { res := { fst := pulls, snd := sendSum }, fc := fc }
  | .cons lk rest =>
    let mc := affAsConst (priorAff affsRev nc lk.multNode)
    if mc.fst == 1 && glIsZero mc.snd == 1 then
      circuitLanePullsLoopV2 nodes nc zeros affsRev rest hasF idx fc pulls sendSum
    else
      let skipCh := match lk.args with
        | .cons a0 _ =>
          let c0 := affAsConst (priorAff affsRev nc a0)
          c0.fst == 1 && glEq c0.snd 1 == 0 && glEq c0.snd 2 == 0
        | .nil => false
      if skipCh then
        circuitLanePullsLoopV2 nodes nc zeros affsRev rest hasF idx fc pulls sendSum
      else if mc.fst == 1 && glEq mc.snd 1 == 1 then
        circuitLanePullsLoopV2 nodes nc zeros affsRev rest hasF idx fc pulls (sendSum + 1)
      else if nodeIsNegMainCur nodes lk.multNode == 1 then
        circuitLanePullsLoopV2 nodes nc zeros affsRev rest hasF idx fc (pulls + 1) sendSum
      else
        let fc1 := if hasF == 1 then fc else getLiteIdx nodes nc zeros affsRev fc
        let lite : NatPair :=
          if hasF == 1 then { fst := 0, snd := 0 }
          else
            let nnL := nodeNonnegUbIdx nodes nc affsRev fc1.lite lk.multNode 32
            { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
        if lite.fst == 1 then
          circuitLanePullsLoopV2 nodes nc zeros affsRev rest 0 idx fc1 pulls (sendSum + lite.snd)
        else
          let fc2 := if hasF == 1 then fc1 else getFullIdx nodes nc zeros affsRev fc1
          let f2 := if hasF == 1 then idx else fc2.full
          let nn := nodeNonnegUbIdx nodes nc affsRev f2 lk.multNode 32
          if nn.fst == 1 then
            circuitLanePullsLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 pulls (sendSum + nn.snd)
          else
            circuitLanePullsLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 (pulls + 1) sendSum
termination_by structural lks

private theorem circuitLanePullsLoopV2_eq (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList) :
    ∀ (hasF : Nat) (idx : FactsIdx) (facts : BoolFacts) (fic : FactsIdxCache) (fc : FactsCache)
      (pulls sendSum : Nat),
      (hasF == 1 → idx.facts = facts ∧ idx.Inv) →
      FactsIdxCacheRel nodes nc zeros affsRev fic fc →
      (circuitLanePullsLoopV2 nodes nc zeros affsRev lks hasF idx fic pulls sendSum).res =
        (circuitLanePullsLoopCached nodes nc zeros affsRev lks hasF facts fc pulls sendSum).res ∧
      FactsIdxCacheRel nodes nc zeros affsRev
        (circuitLanePullsLoopV2 nodes nc zeros affsRev lks hasF idx fic pulls sendSum).fc
        (circuitLanePullsLoopCached nodes nc zeros affsRev lks hasF facts fc pulls sendSum).fc := by
  have h01 : ((0 : Nat) == 1) = false := rfl
  induction lks with
  | nil => intro _ _ _ _ _ _ _ _ hrel; exact ⟨rfl, hrel⟩
  | cons lk rest ih =>
    intro hasF idx facts fic fc pulls sendSum hidx hrel
    rw [circuitLanePullsLoopV2.eq_2, circuitLanePullsLoopCached.eq_2]
    dsimp only
    by_cases h1 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
        glIsZero (affAsConst (priorAff affsRev nc lk.multNode)).snd == 1) = true
    · simp only [h1, ↓reduceIte]; exact ih _ _ _ _ _ _ _ hidx hrel
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have finishNoSkip :
          (if ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
                glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true then
             circuitLanePullsLoopV2 nodes nc zeros affsRev rest hasF idx fic pulls (sendSum + 1)
           else if (nodeIsNegMainCur nodes lk.multNode == 1) = true then
             circuitLanePullsLoopV2 nodes nc zeros affsRev rest hasF idx fic (pulls + 1) sendSum
           else
             let fc1 := if hasF == 1 then fic else getLiteIdx nodes nc zeros affsRev fic
             let lite : NatPair :=
               if hasF == 1 then { fst := 0, snd := 0 }
               else
                 let nnL := nodeNonnegUbIdx nodes nc affsRev fc1.lite lk.multNode 32
                 { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
             if lite.fst == 1 then
               circuitLanePullsLoopV2 nodes nc zeros affsRev rest 0 idx fc1 pulls (sendSum + lite.snd)
             else
               let fc2 := if hasF == 1 then fc1 else getFullIdx nodes nc zeros affsRev fc1
               let f2 := if hasF == 1 then idx else fc2.full
               let nn := nodeNonnegUbIdx nodes nc affsRev f2 lk.multNode 32
               if nn.fst == 1 then
                 circuitLanePullsLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 pulls (sendSum + nn.snd)
               else
                 circuitLanePullsLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 (pulls + 1) sendSum).res =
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
               circuitLanePullsLoopCached nodes nc zeros affsRev rest 0 facts fc1 pulls (sendSum + lite.snd)
             else
               let fc2 := if hasF == 1 then fc1 else getFullFacts nodes nc zeros affsRev fc1
               let f2 := if hasF == 1 then facts else fc2.full
               let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
               if nn.fst == 1 then
                 circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 pulls (sendSum + nn.snd)
               else
                 circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 (pulls + 1) sendSum).res ∧
          FactsIdxCacheRel nodes nc zeros affsRev
            (if ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
                  glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true then
               circuitLanePullsLoopV2 nodes nc zeros affsRev rest hasF idx fic pulls (sendSum + 1)
             else if (nodeIsNegMainCur nodes lk.multNode == 1) = true then
               circuitLanePullsLoopV2 nodes nc zeros affsRev rest hasF idx fic (pulls + 1) sendSum
             else
               let fc1 := if hasF == 1 then fic else getLiteIdx nodes nc zeros affsRev fic
               let lite : NatPair :=
                 if hasF == 1 then { fst := 0, snd := 0 }
                 else
                   let nnL := nodeNonnegUbIdx nodes nc affsRev fc1.lite lk.multNode 32
                   { fst := nnL.fst * fieldLeU24 (sendSum + nnL.snd), snd := nnL.snd }
               if lite.fst == 1 then
                 circuitLanePullsLoopV2 nodes nc zeros affsRev rest 0 idx fc1 pulls (sendSum + lite.snd)
               else
                 let fc2 := if hasF == 1 then fc1 else getFullIdx nodes nc zeros affsRev fc1
                 let f2 := if hasF == 1 then idx else fc2.full
                 let nn := nodeNonnegUbIdx nodes nc affsRev f2 lk.multNode 32
                 if nn.fst == 1 then
                   circuitLanePullsLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 pulls (sendSum + nn.snd)
                 else
                   circuitLanePullsLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 (pulls + 1) sendSum).fc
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
                 circuitLanePullsLoopCached nodes nc zeros affsRev rest 0 facts fc1 pulls (sendSum + lite.snd)
               else
                 let fc2 := if hasF == 1 then fc1 else getFullFacts nodes nc zeros affsRev fc1
                 let f2 := if hasF == 1 then facts else fc2.full
                 let nn := nodeNonnegUb nodes nc affsRev f2 lk.multNode 32
                 if nn.fst == 1 then
                   circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 pulls (sendSum + nn.snd)
                 else
                   circuitLanePullsLoopCached nodes nc zeros affsRev rest 1 f2 fc2 (pulls + 1) sendSum).fc := by
        dsimp only
        by_cases h3 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
            glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true
        · simp only [h3, ↓reduceIte]; exact ih _ _ _ _ _ _ _ hidx hrel
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : (nodeIsNegMainCur nodes lk.multNode == 1) = true
          · simp only [h4, ↓reduceIte]; exact ih _ _ _ _ _ _ _ hidx hrel
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            by_cases hf : (hasF == 1) = true
            · obtain ⟨hfeq, hfinv⟩ := hidx hf
              have hnn : nodeNonnegUbIdx nodes nc affsRev idx lk.multNode 32 =
                  nodeNonnegUb nodes nc affsRev facts lk.multNode 32 := by
                rw [nodeNonnegUbIdx_eq nodes nc affsRev hfinv, hfeq]
              simp only [hf, ↓reduceIte, h01, Bool.false_eq_true, hnn]
              by_cases hnn1 : ((nodeNonnegUb nodes nc affsRev facts lk.multNode 32).fst == 1) = true
              · simp only [hnn1, ↓reduceIte]
                exact ih 1 idx facts fic fc _ _ (fun _ => ⟨hfeq, hfinv⟩) hrel
              · simp only [hnn1, Bool.false_eq_true, ↓reduceIte]
                exact ih 1 idx facts fic fc _ _ (fun _ => ⟨hfeq, hfinv⟩) hrel
            · obtain ⟨hrel1, hle, hli⟩ := getLiteIdx_rel nodes nc zeros affsRev hrel
              have hnnL : nodeNonnegUbIdx nodes nc affsRev (getLiteIdx nodes nc zeros affsRev fic).lite lk.multNode 32 =
                  nodeNonnegUb nodes nc affsRev (getLiteFacts nodes nc zeros affsRev fc).lite lk.multNode 32 := by
                rw [nodeNonnegUbIdx_eq nodes nc affsRev hli, hle]
              simp only [hf, Bool.false_eq_true, ↓reduceIte, hnnL]
              by_cases hlo : ((nodeNonnegUb nodes nc affsRev (getLiteFacts nodes nc zeros affsRev fc).lite lk.multNode 32).fst *
                  fieldLeU24 (sendSum + (nodeNonnegUb nodes nc affsRev (getLiteFacts nodes nc zeros affsRev fc).lite lk.multNode 32).snd) == 1) = true
              · simp only [hlo, ↓reduceIte]
                exact ih 0 idx facts _ _ _ _ (by simp [h01]) hrel1
              · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hrel2, hfe, hfi⟩ := getFullIdx_rel nodes nc zeros affsRev hrel1
                have hnnF : nodeNonnegUbIdx nodes nc affsRev
                    (getFullIdx nodes nc zeros affsRev (getLiteIdx nodes nc zeros affsRev fic)).full lk.multNode 32 =
                    nodeNonnegUb nodes nc affsRev
                    (getFullFacts nodes nc zeros affsRev (getLiteFacts nodes nc zeros affsRev fc)).full lk.multNode 32 := by
                  rw [nodeNonnegUbIdx_eq nodes nc affsRev hfi, hfe]
                rw [hnnF]
                by_cases hnn1 : ((nodeNonnegUb nodes nc affsRev
                    (getFullFacts nodes nc zeros affsRev (getLiteFacts nodes nc zeros affsRev fc)).full
                    lk.multNode 32).fst == 1) = true
                · simp only [hnn1, ↓reduceIte]
                  exact ih 1 _ _ _ _ _ _ (fun _ => ⟨hfe, hfi⟩) hrel2
                · simp only [hnn1, Bool.false_eq_true, ↓reduceIte]
                  exact ih 1 _ _ _ _ _ _ (fun _ => ⟨hfe, hfi⟩) hrel2
      cases lk.args with
      | nil =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact finishNoSkip
      | cons a0 _ =>
        dsimp only
        by_cases hskip : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
            glEq (affAsConst (priorAff affsRev nc a0)).snd 1 == 0 &&
            glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = true
        · simp only [hskip, ↓reduceIte]; exact ih _ _ _ _ _ _ _ hidx hrel
        · simp only [hskip, Bool.false_eq_true, ↓reduceIte]; exact finishNoSkip

@[circuit_noinline]
def circuitUnsegRomLoopV2 (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList)
    (hasW curW hasF : Nat) (idx : FactsIdx) (fc : FactsIdxCache) : NatPairIdxCacheOut :=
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
        circuitUnsegRomLoopV2 nodes nc zeros affsRev rest 1 hdr.snd hasF idx fc
      else
        let fc1 := if hasF == 1 then fc else getLiteIdx nodes nc zeros affsRev fc
        let liteOk : Nat :=
          if hasF == 1 then 0
          else (nodeNonnegUbIdx nodes nc affsRev fc1.lite lk.multNode 32).fst
        if liteOk == 1 then { res := { fst := 0, snd := 0 }, fc := fc1 }
        else
          let fc2 := if hasF == 1 then fc1 else getFullIdx nodes nc zeros affsRev fc1
          let f2 := if hasF == 1 then idx else fc2.full
          let nn := nodeNonnegUbIdx nodes nc affsRev f2 lk.multNode 32
          if nn.fst == 1 then { res := { fst := 0, snd := 0 }, fc := fc2 }
          else circuitUnsegRomLoopV2 nodes nc zeros affsRev rest 1 hdr.snd 1 f2 fc2
termination_by structural lks

private theorem circuitUnsegRomLoopV2_eq (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList) :
    ∀ (hasW curW hasF : Nat) (idx : FactsIdx) (facts : BoolFacts)
      (fic : FactsIdxCache) (fc : FactsCache),
      (hasF == 1 → idx.facts = facts ∧ idx.Inv) →
      FactsIdxCacheRel nodes nc zeros affsRev fic fc →
      (circuitUnsegRomLoopV2 nodes nc zeros affsRev lks hasW curW hasF idx fic).res =
        (circuitUnsegRomLoopCached nodes nc zeros affsRev lks hasW curW hasF facts fc).res ∧
      FactsIdxCacheRel nodes nc zeros affsRev
        (circuitUnsegRomLoopV2 nodes nc zeros affsRev lks hasW curW hasF idx fic).fc
        (circuitUnsegRomLoopCached nodes nc zeros affsRev lks hasW curW hasF facts fc).fc := by
  have h01 : ((0 : Nat) == 1) = false := rfl
  induction lks with
  | nil => intro _ _ _ _ _ _ _ _ hrel; exact ⟨rfl, hrel⟩
  | cons lk rest ih =>
    intro hasW curW hasF idx facts fic fc hidx hrel
    rw [circuitUnsegRomLoopV2.eq_2, circuitUnsegRomLoopCached.eq_2]
    dsimp only
    have finishHdr :
        ∀ (hdr : NatPair),
          (if (hdr.fst == 0 || (hasW == 1 && hdr.snd != curW)) = true then
             { res := { fst := 0, snd := 0 }, fc := fic }
           else
             let mc := affAsConst (priorAff affsRev nc lk.multNode)
             if mc.fst == 1 && (glIsZero mc.snd == 1 || glEq mc.snd 1 == 1) then
               { res := { fst := 0, snd := 0 }, fc := fic }
             else if nodeIsNegMainCur nodes lk.multNode == 1 then
               circuitUnsegRomLoopV2 nodes nc zeros affsRev rest 1 hdr.snd hasF idx fic
             else
               let fc1 := if hasF == 1 then fic else getLiteIdx nodes nc zeros affsRev fic
               let liteOk : Nat :=
                 if hasF == 1 then 0
                 else (nodeNonnegUbIdx nodes nc affsRev fc1.lite lk.multNode 32).fst
               if liteOk == 1 then { res := { fst := 0, snd := 0 }, fc := fc1 }
               else
                 let fc2 := if hasF == 1 then fc1 else getFullIdx nodes nc zeros affsRev fc1
                 let f2 := if hasF == 1 then idx else fc2.full
                 let nn := nodeNonnegUbIdx nodes nc affsRev f2 lk.multNode 32
                 if nn.fst == 1 then { res := { fst := 0, snd := 0 }, fc := fc2 }
                 else circuitUnsegRomLoopV2 nodes nc zeros affsRev rest 1 hdr.snd 1 f2 fc2).res =
          (if (hdr.fst == 0 || (hasW == 1 && hdr.snd != curW)) = true then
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
                 else circuitUnsegRomLoopCached nodes nc zeros affsRev rest 1 hdr.snd 1 f2 fc2).res ∧
          FactsIdxCacheRel nodes nc zeros affsRev
            (if (hdr.fst == 0 || (hasW == 1 && hdr.snd != curW)) = true then
               { res := { fst := 0, snd := 0 }, fc := fic }
             else
               let mc := affAsConst (priorAff affsRev nc lk.multNode)
               if mc.fst == 1 && (glIsZero mc.snd == 1 || glEq mc.snd 1 == 1) then
                 { res := { fst := 0, snd := 0 }, fc := fic }
               else if nodeIsNegMainCur nodes lk.multNode == 1 then
                 circuitUnsegRomLoopV2 nodes nc zeros affsRev rest 1 hdr.snd hasF idx fic
               else
                 let fc1 := if hasF == 1 then fic else getLiteIdx nodes nc zeros affsRev fic
                 let liteOk : Nat :=
                   if hasF == 1 then 0
                   else (nodeNonnegUbIdx nodes nc affsRev fc1.lite lk.multNode 32).fst
                 if liteOk == 1 then { res := { fst := 0, snd := 0 }, fc := fc1 }
                 else
                   let fc2 := if hasF == 1 then fc1 else getFullIdx nodes nc zeros affsRev fc1
                   let f2 := if hasF == 1 then idx else fc2.full
                   let nn := nodeNonnegUbIdx nodes nc affsRev f2 lk.multNode 32
                   if nn.fst == 1 then { res := { fst := 0, snd := 0 }, fc := fc2 }
                   else circuitUnsegRomLoopV2 nodes nc zeros affsRev rest 1 hdr.snd 1 f2 fc2).fc
            (if (hdr.fst == 0 || (hasW == 1 && hdr.snd != curW)) = true then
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
                   else circuitUnsegRomLoopCached nodes nc zeros affsRev rest 1 hdr.snd 1 f2 fc2).fc := by
      intro hdr
      dsimp only
      by_cases h1 : (hdr.fst == 0 || (hasW == 1 && hdr.snd != curW)) = true
      · simp only [h1, ↓reduceIte]; exact ⟨trivial, hrel⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
            (glIsZero (affAsConst (priorAff affsRev nc lk.multNode)).snd == 1 ||
             glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1)) = true
        · simp only [h2, ↓reduceIte]; exact ⟨trivial, hrel⟩
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : (nodeIsNegMainCur nodes lk.multNode == 1) = true
          · simp only [h3, ↓reduceIte]; exact ih _ _ _ _ _ _ _ hidx hrel
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            by_cases hf : (hasF == 1) = true
            · obtain ⟨hfeq, hfinv⟩ := hidx hf
              have hnn : nodeNonnegUbIdx nodes nc affsRev idx lk.multNode 32 =
                  nodeNonnegUb nodes nc affsRev facts lk.multNode 32 := by
                rw [nodeNonnegUbIdx_eq nodes nc affsRev hfinv, hfeq]
              simp only [hf, ↓reduceIte, h01, Bool.false_eq_true, hnn]
              by_cases hnn1 : ((nodeNonnegUb nodes nc affsRev facts lk.multNode 32).fst == 1) = true
              · simp only [hnn1, ↓reduceIte]; exact ⟨trivial, hrel⟩
              · simp only [hnn1, Bool.false_eq_true, ↓reduceIte]
                exact ih _ _ 1 idx facts fic fc (fun _ => ⟨hfeq, hfinv⟩) hrel
            · obtain ⟨hrel1, hle, hli⟩ := getLiteIdx_rel nodes nc zeros affsRev hrel
              have hnnL : nodeNonnegUbIdx nodes nc affsRev (getLiteIdx nodes nc zeros affsRev fic).lite lk.multNode 32 =
                  nodeNonnegUb nodes nc affsRev (getLiteFacts nodes nc zeros affsRev fc).lite lk.multNode 32 := by
                rw [nodeNonnegUbIdx_eq nodes nc affsRev hli, hle]
              simp only [hf, Bool.false_eq_true, ↓reduceIte, hnnL]
              by_cases hlo : ((nodeNonnegUb nodes nc affsRev (getLiteFacts nodes nc zeros affsRev fc).lite lk.multNode 32).fst == 1) = true
              · simp only [hlo, ↓reduceIte]; exact ⟨trivial, hrel1⟩
              · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
                obtain ⟨hrel2, hfe, hfi⟩ := getFullIdx_rel nodes nc zeros affsRev hrel1
                have hnnF : nodeNonnegUbIdx nodes nc affsRev
                    (getFullIdx nodes nc zeros affsRev (getLiteIdx nodes nc zeros affsRev fic)).full lk.multNode 32 =
                    nodeNonnegUb nodes nc affsRev
                    (getFullFacts nodes nc zeros affsRev (getLiteFacts nodes nc zeros affsRev fc)).full lk.multNode 32 := by
                  rw [nodeNonnegUbIdx_eq nodes nc affsRev hfi, hfe]
                rw [hnnF]
                by_cases hnn1 : ((nodeNonnegUb nodes nc affsRev
                    (getFullFacts nodes nc zeros affsRev (getLiteFacts nodes nc zeros affsRev fc)).full
                    lk.multNode 32).fst == 1) = true
                · simp only [hnn1, ↓reduceIte]; exact ⟨trivial, hrel2⟩
                · simp only [hnn1, Bool.false_eq_true, ↓reduceIte]
                  exact ih _ _ 1 _ _ _ _ (fun _ => ⟨hfe, hfi⟩) hrel2
    cases lk.args with
    | nil => exact finishHdr { fst := 0, snd := 0 }
    | cons a0 r1 =>
      cases r1 with
      | nil => exact finishHdr { fst := 0, snd := 0 }
      | cons a1 r2 =>
        cases r2 with
        | nil => exact finishHdr { fst := 0, snd := 0 }
        | cons _ r3 => exact finishHdr _

@[circuit_noinline]
def circuitForbiddenMemsegLoopV2 (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList)
    (checkDyn hasF : Nat) (idx : FactsIdx) (fc : FactsIdxCache) : NatIdxCacheOut :=
  match lks with
  | .nil => { res := 0, fc := fc }
  | .cons lk rest =>
    let mc := affAsConst (priorAff affsRev nc lk.multNode)
    if mc.fst == 1 && glIsZero mc.snd == 1 then
      circuitForbiddenMemsegLoopV2 nodes nc zeros affsRev rest checkDyn hasF idx fc
    else
      match lk.args with
      | .nil => { res := 1, fc := fc }
      | .cons a0 _ =>
        let c0 := affAsConst (priorAff affsRev nc a0)
        if c0.fst == 1 then
          if glEq c0.snd 16 == 1 then { res := 1, fc := fc }
          else circuitForbiddenMemsegLoopV2 nodes nc zeros affsRev rest checkDyn hasF idx fc
        else if checkDyn == 0 then
          circuitForbiddenMemsegLoopV2 nodes nc zeros affsRev rest checkDyn hasF idx fc
        else
          let fc1 := if hasF == 1 then fc else getFullIdx nodes nc zeros affsRev fc
          let f2 := if hasF == 1 then idx else fc1.full
          let ch := nodeNonnegUbIdx nodes nc affsRev f2 a0 32
          if ch.fst == 1 && fieldLt16 ch.snd == 1 then
            circuitForbiddenMemsegLoopV2 nodes nc zeros affsRev rest checkDyn 1 f2 fc1
          else { res := 1, fc := fc1 }
termination_by structural lks

private theorem circuitForbiddenMemsegLoopV2_eq (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList) :
    ∀ (checkDyn hasF : Nat) (idx : FactsIdx) (facts : BoolFacts)
      (fic : FactsIdxCache) (fc : FactsCache),
      (hasF == 1 → idx.facts = facts ∧ idx.Inv) →
      FactsIdxCacheRel nodes nc zeros affsRev fic fc →
      (circuitForbiddenMemsegLoopV2 nodes nc zeros affsRev lks checkDyn hasF idx fic).res =
        (circuitForbiddenMemsegLoopCached nodes nc zeros affsRev lks checkDyn hasF facts fc).res ∧
      FactsIdxCacheRel nodes nc zeros affsRev
        (circuitForbiddenMemsegLoopV2 nodes nc zeros affsRev lks checkDyn hasF idx fic).fc
        (circuitForbiddenMemsegLoopCached nodes nc zeros affsRev lks checkDyn hasF facts fc).fc := by
  induction lks with
  | nil => intro _ _ _ _ _ _ _ hrel; exact ⟨rfl, hrel⟩
  | cons lk rest ih =>
    intro checkDyn hasF idx facts fic fc hidx hrel
    rw [circuitForbiddenMemsegLoopV2.eq_2, circuitForbiddenMemsegLoopCached.eq_2]
    dsimp only
    by_cases h1 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
        glIsZero (affAsConst (priorAff affsRev nc lk.multNode)).snd == 1) = true
    · simp only [h1, ↓reduceIte]; exact ih _ _ _ _ _ _ hidx hrel
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      cases lk.args with
      | nil => exact ⟨rfl, hrel⟩
      | cons a0 _ =>
        dsimp only
        by_cases hc0 : ((affAsConst (priorAff affsRev nc a0)).fst == 1) = true
        · simp only [hc0, ↓reduceIte]
          by_cases h16 : (glEq (affAsConst (priorAff affsRev nc a0)).snd 16 == 1) = true
          · simp only [h16, ↓reduceIte]; exact ⟨trivial, hrel⟩
          · simp only [h16, Bool.false_eq_true, ↓reduceIte]; exact ih _ _ _ _ _ _ hidx hrel
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
          by_cases hcd : (checkDyn == 0) = true
          · simp only [hcd, ↓reduceIte]; exact ih _ _ _ _ _ _ hidx hrel
          · simp only [hcd, Bool.false_eq_true, ↓reduceIte]
            by_cases hf : (hasF == 1) = true
            · obtain ⟨hfeq, hfinv⟩ := hidx hf
              have hch : nodeNonnegUbIdx nodes nc affsRev idx a0 32 =
                  nodeNonnegUb nodes nc affsRev facts a0 32 := by
                rw [nodeNonnegUbIdx_eq nodes nc affsRev hfinv, hfeq]
              simp only [hf, ↓reduceIte, hch]
              by_cases hlt : ((nodeNonnegUb nodes nc affsRev facts a0 32).fst == 1 &&
                  fieldLt16 (nodeNonnegUb nodes nc affsRev facts a0 32).snd == 1) = true
              · simp only [hlt, ↓reduceIte]
                exact ih checkDyn 1 idx facts fic fc (fun _ => ⟨hfeq, hfinv⟩) hrel
              · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hrel⟩
            · obtain ⟨hrel1, hfe, hfi⟩ := getFullIdx_rel nodes nc zeros affsRev hrel
              have hch : nodeNonnegUbIdx nodes nc affsRev (getFullIdx nodes nc zeros affsRev fic).full a0 32 =
                  nodeNonnegUb nodes nc affsRev (getFullFacts nodes nc zeros affsRev fc).full a0 32 := by
                rw [nodeNonnegUbIdx_eq nodes nc affsRev hfi, hfe]
              simp only [hf, Bool.false_eq_true, ↓reduceIte, hch]
              by_cases hlt : ((nodeNonnegUb nodes nc affsRev (getFullFacts nodes nc zeros affsRev fc).full a0 32).fst == 1 &&
                  fieldLt16 (nodeNonnegUb nodes nc affsRev (getFullFacts nodes nc zeros affsRev fc).full a0 32).snd == 1) = true
              · simp only [hlt, ↓reduceIte]
                exact ih checkDyn 1 _ _ _ _ (fun _ => ⟨hfe, hfi⟩) hrel1
              · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact ⟨trivial, hrel1⟩

@[circuit_noinline]
def circuitUnsegRomLksLoopV2 (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList)
    (hasF : Nat) (idx : FactsIdx) (fc : FactsIdxCache) (romSendSum : Nat) : Nat :=
  match lks with
  | .nil => 0
  | .cons lk rest =>
    match lk.args with
    | .nil => 1
    | .cons a0 _ =>
      let mc := affAsConst (priorAff affsRev nc lk.multNode)
      if mc.fst == 1 && glIsZero mc.snd == 1 then
        circuitUnsegRomLksLoopV2 nodes nc zeros affsRev rest hasF idx fc romSendSum
      else
        let chAff := priorAff affsRev nc a0
        let c0 := affAsConst chAff
        if c0.fst == 1 && glEq c0.snd 2 == 0 then
          circuitUnsegRomLksLoopV2 nodes nc zeros affsRev rest hasF idx fc romSendSum
        else if mc.fst == 1 && glEq mc.snd 1 == 1 then
          let s1 := romSendSum + 1
          if fieldLeU24 s1 == 1 then
            circuitUnsegRomLksLoopV2 nodes nc zeros affsRev rest hasF idx fc s1
          else 1
        else
          let fc1 :=
            if hasF == 0 && c0.fst == 1 then getLiteIdx nodes nc zeros affsRev fc else fc
          let lite : NatPair :=
            if hasF == 0 && c0.fst == 1 then
              let nnL := nodeNonnegUbIdx nodes nc affsRev fc1.lite lk.multNode 32
              let s1L := romSendSum + nnL.snd
              { fst := nnL.fst * fieldLeU24 s1L, snd := s1L }
            else { fst := 0, snd := 0 }
          if lite.fst == 1 then
            circuitUnsegRomLksLoopV2 nodes nc zeros affsRev rest 0 idx fc1 lite.snd
          else
            let fc2 := if hasF == 1 then fc1 else getFullIdx nodes nc zeros affsRev fc1
            let f2 := if hasF == 1 then idx else fc2.full
            let chIsBool :=
              if c0.fst == 1 then false
              else match chAff with
                | .some cc ct =>
                  let b := affNonnegUbIdx f2 cc ct
                  b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                | .none => false
            if chIsBool then
              circuitUnsegRomLksLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 romSendSum
            else
              let nn := nodeNonnegUbIdx nodes nc affsRev f2 lk.multNode 32
              let s1 := romSendSum + nn.snd
              if nn.fst == 1 && fieldLeU24 s1 == 1 then
                circuitUnsegRomLksLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 s1
              else 1
termination_by structural lks

private theorem circuitUnsegRomLksLoopV2_eq (nodes : SysNodeList) (nc : Nat) (zeros : NatList)
    (affsRev : OptAffList) (lks : SysLookupList) :
    ∀ (hasF : Nat) (idx : FactsIdx) (facts : BoolFacts) (fic : FactsIdxCache) (fc : FactsCache)
      (romSendSum : Nat),
      (hasF == 1 → idx.facts = facts ∧ idx.Inv) →
      FactsIdxCacheRel nodes nc zeros affsRev fic fc →
      circuitUnsegRomLksLoopV2 nodes nc zeros affsRev lks hasF idx fic romSendSum =
        circuitUnsegRomLksLoopCached nodes nc zeros affsRev lks hasF facts fc romSendSum := by
  have h01 : ((0 : Nat) == 1) = false := rfl
  induction lks with
  | nil => intro _ _ _ _ _ _ _ _; rfl
  | cons lk rest ih =>
    intro hasF idx facts fic fc romSendSum hidx hrel
    rw [circuitUnsegRomLksLoopV2.eq_2, circuitUnsegRomLksLoopCached.eq_2]
    cases lk.args with
    | nil => rfl
    | cons a0 _ =>
      dsimp only
      by_cases h1 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
          glIsZero (affAsConst (priorAff affsRev nc lk.multNode)).snd == 1) = true
      · simp only [h1, ↓reduceIte]; exact ih _ _ _ _ _ _ hidx hrel
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        by_cases h2 : ((affAsConst (priorAff affsRev nc a0)).fst == 1 &&
            glEq (affAsConst (priorAff affsRev nc a0)).snd 2 == 0) = true
        · simp only [h2, ↓reduceIte]; exact ih _ _ _ _ _ _ hidx hrel
        · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : ((affAsConst (priorAff affsRev nc lk.multNode)).fst == 1 &&
              glEq (affAsConst (priorAff affsRev nc lk.multNode)).snd 1 == 1) = true
          · simp only [h3, ↓reduceIte]
            by_cases hs : (fieldLeU24 (romSendSum + 1) == 1) = true
            · simp only [hs, ↓reduceIte]; exact ih _ _ _ _ _ _ hidx hrel
            · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          · simp only [h3, Bool.false_eq_true, ↓reduceIte]
            have finishFull :
                ∀ (fic1 : FactsIdxCache) (fc1 : FactsCache),
                  FactsIdxCacheRel nodes nc zeros affsRev fic1 fc1 →
                  (let fc2 := if hasF == 1 then fic1 else getFullIdx nodes nc zeros affsRev fic1
                   let f2 := if hasF == 1 then idx else fc2.full
                   let chIsBool :=
                     if (affAsConst (priorAff affsRev nc a0)).fst == 1 then false
                     else match priorAff affsRev nc a0 with
                       | .some cc ct =>
                         let b := affNonnegUbIdx f2 cc ct
                         b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                       | .none => false
                   if chIsBool then
                     circuitUnsegRomLksLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 romSendSum
                   else
                     let nn := nodeNonnegUbIdx nodes nc affsRev f2 lk.multNode 32
                     let s1 := romSendSum + nn.snd
                     if nn.fst == 1 && fieldLeU24 s1 == 1 then
                       circuitUnsegRomLksLoopV2 nodes nc zeros affsRev rest 1 f2 fc2 s1
                     else 1) =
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
                     else 1) := by
              intro fic1 fc1 hrel1
              dsimp only
              by_cases hf : (hasF == 1) = true
              · obtain ⟨hfeq, hfinv⟩ := hidx hf
                have haffEq :
                    (match priorAff affsRev nc a0 with
                      | .some cc ct =>
                        let b := affNonnegUbIdx idx cc ct
                        b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                      | .none => false) =
                    (match priorAff affsRev nc a0 with
                      | .some cc ct =>
                        let b := affNonnegUb facts cc ct
                        b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                      | .none => false) := by
                  cases priorAff affsRev nc a0 with
                  | none => rfl
                  | some cc ct => simp only [affNonnegUbIdx_eq hfinv, hfeq]
                have hnn : nodeNonnegUbIdx nodes nc affsRev idx lk.multNode 32 =
                    nodeNonnegUb nodes nc affsRev facts lk.multNode 32 := by
                  rw [nodeNonnegUbIdx_eq nodes nc affsRev hfinv, hfeq]
                simp only [hf, ↓reduceIte, haffEq, hnn]
                by_cases hcb : (if ((affAsConst (priorAff affsRev nc a0)).fst == 1) = true then false
                    else match priorAff affsRev nc a0 with
                      | .some cc ct =>
                        let b := affNonnegUb facts cc ct
                        b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                      | .none => false) = true
                · simp only [hcb, ↓reduceIte]
                  exact ih 1 idx facts fic1 fc1 _ (fun _ => ⟨hfeq, hfinv⟩) hrel1
                · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
                  by_cases hnn1 : ((nodeNonnegUb nodes nc affsRev facts lk.multNode 32).fst == 1 &&
                      fieldLeU24 (romSendSum + (nodeNonnegUb nodes nc affsRev facts lk.multNode 32).snd) == 1) = true
                  · simp only [hnn1, ↓reduceIte]
                    exact ih 1 idx facts fic1 fc1 _ (fun _ => ⟨hfeq, hfinv⟩) hrel1
                  · simp only [hnn1, Bool.false_eq_true, ↓reduceIte]
              · obtain ⟨hrel2, hfe, hfi⟩ := getFullIdx_rel nodes nc zeros affsRev hrel1
                have haffEq :
                    (match priorAff affsRev nc a0 with
                      | .some cc ct =>
                        let b := affNonnegUbIdx (getFullIdx nodes nc zeros affsRev fic1).full cc ct
                        b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                      | .none => false) =
                    (match priorAff affsRev nc a0 with
                      | .some cc ct =>
                        let b := affNonnegUb (getFullFacts nodes nc zeros affsRev fc1).full cc ct
                        b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                      | .none => false) := by
                  cases priorAff affsRev nc a0 with
                  | none => rfl
                  | some cc ct => simp only [affNonnegUbIdx_eq hfi, hfe]
                have hnn : nodeNonnegUbIdx nodes nc affsRev
                    (getFullIdx nodes nc zeros affsRev fic1).full lk.multNode 32 =
                    nodeNonnegUb nodes nc affsRev
                    (getFullFacts nodes nc zeros affsRev fc1).full lk.multNode 32 := by
                  rw [nodeNonnegUbIdx_eq nodes nc affsRev hfi, hfe]
                simp only [hf, Bool.false_eq_true, ↓reduceIte, haffEq, hnn]
                by_cases hcb : (if ((affAsConst (priorAff affsRev nc a0)).fst == 1) = true then false
                    else match priorAff affsRev nc a0 with
                      | .some cc ct =>
                        let b := affNonnegUb (getFullFacts nodes nc zeros affsRev fc1).full cc ct
                        b.fst == 1 && (glIsZero b.snd == 1 || glEq b.snd 1 == 1)
                      | .none => false) = true
                · simp only [hcb, ↓reduceIte]
                  exact ih 1 _ _ _ _ _ (fun _ => ⟨hfe, hfi⟩) hrel2
                · simp only [hcb, Bool.false_eq_true, ↓reduceIte]
                  by_cases hnn1 : ((nodeNonnegUb nodes nc affsRev (getFullFacts nodes nc zeros affsRev fc1).full lk.multNode 32).fst == 1 &&
                      fieldLeU24 (romSendSum + (nodeNonnegUb nodes nc affsRev (getFullFacts nodes nc zeros affsRev fc1).full lk.multNode 32).snd) == 1) = true
                  · simp only [hnn1, ↓reduceIte]
                    exact ih 1 _ _ _ _ _ (fun _ => ⟨hfe, hfi⟩) hrel2
                  · simp only [hnn1, Bool.false_eq_true, ↓reduceIte]
            by_cases hcond : ((hasF == 0) && ((affAsConst (priorAff affsRev nc a0)).fst == 1)) = true
            · obtain ⟨hrel1, hle, hli⟩ := getLiteIdx_rel nodes nc zeros affsRev hrel
              have hnnL : nodeNonnegUbIdx nodes nc affsRev (getLiteIdx nodes nc zeros affsRev fic).lite lk.multNode 32 =
                  nodeNonnegUb nodes nc affsRev (getLiteFacts nodes nc zeros affsRev fc).lite lk.multNode 32 := by
                rw [nodeNonnegUbIdx_eq nodes nc affsRev hli, hle]
              simp only [hcond, ↓reduceIte, hnnL]
              by_cases hlo : ((nodeNonnegUb nodes nc affsRev (getLiteFacts nodes nc zeros affsRev fc).lite lk.multNode 32).fst *
                  fieldLeU24 (romSendSum + (nodeNonnegUb nodes nc affsRev (getLiteFacts nodes nc zeros affsRev fc).lite lk.multNode 32).snd) == 1) = true
              · simp only [hlo, ↓reduceIte]
                exact ih 0 idx facts _ _ _ (by simp [h01]) hrel1
              · simp only [hlo, Bool.false_eq_true, ↓reduceIte]
                exact finishFull _ _ hrel1
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte, h01]
              exact finishFull fic fc hrel

@[circuit_noinline]
def analyzeOneVkCircuitV2 (c : SysCircuit) (checkUnseg : Bool) : OneCircuitRes :=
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
      let fc0 : FactsIdxCache :=
        { hasLite := 0, lite := FactsIdx.empty, hasFull := 0, full := FactsIdx.empty }
      let lpOut := circuitLanePullsLoopV2 c.nodes c.nodeCount c.zeros affsRev c.lookups
        0 FactsIdx.empty fc0 0 0
      let raw := lpOut.res.fst + overflowWeightOf lpOut.res.snd
      let wFn := callPullWeight raw
      let cpOk := wFn != 0
      let urOut : NatPairIdxCacheOut :=
        if c.prepHeight == 0 then
          circuitUnsegRomLoopV2 c.nodes c.nodeCount c.zeros affsRev c.lookups
            0 0 0 FactsIdx.empty lpOut.fc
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
        circuitForbiddenMemsegLoopV2 c.nodes c.nodeCount c.zeros affsRev c.lookups
          1 0 FactsIdx.empty urOut.fc
      let unseg :=
        if checkUnseg then
          let prepMain :=
            if c.prepHeight == 0 then 0
            else lookupsRefMainArg (buildRefsMain c.nodes .nil 0) c.nodeCount c.lookups
          if prepMain == 1 then true
          else if fms1.res == 1 then true
          else circuitUnsegRomLksLoopV2 c.nodes c.nodeCount c.zeros affsRev c.lookups
            0 FactsIdx.empty fms1.fc 0 == 1
        else false
      { lookupsOk := lOk, callPullOk := cpOk, weight := wt,
        hasCanon := false, romWidth := 0,
        forbidStatic := fms0 == 1, forbidDyn := fms1.res == 1, hasUnseg := unseg }

theorem analyzeOneVkCircuitV2_eq (c : SysCircuit) (checkUnseg : Bool) :
    analyzeOneVkCircuitV2 c checkUnseg = analyzeOneVkCircuit c checkUnseg := by
  unfold analyzeOneVkCircuitV2 analyzeOneVkCircuit
  cases hcl : c.lookups with
  | nil => rfl
  | cons lk0 lkr =>
    dsimp only
    by_cases hmw : ((circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst == 1) = true
    · simp only [hmw, ↓reduceIte]
    · simp only [hmw, Bool.false_eq_true, ↓reduceIte]
      have h01 : ((0 : Nat) == 1) = false := rfl
      have hrel0 : FactsIdxCacheRel c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
          { hasLite := 0, lite := FactsIdx.empty, hasFull := 0, full := FactsIdx.empty }
          { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts } :=
        ⟨rfl, rfl, by simp [h01], by simp [h01], by simp [h01], by simp [h01]⟩
      have hlp := circuitLanePullsLoopV2_eq c.nodes c.nodeCount c.zeros
        (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 FactsIdx.empty emptyBoolFacts _ _ 0 0
        (by simp [h01]) hrel0
      have hur :
          (if c.prepHeight == 0 then
            circuitUnsegRomLoopV2 c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
              (.cons lk0 lkr) 0 0 0 FactsIdx.empty
              (circuitLanePullsLoopV2 c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 FactsIdx.empty
                { hasLite := 0, lite := FactsIdx.empty, hasFull := 0, full := FactsIdx.empty } 0 0).fc
           else
            { res := { fst := 0, snd := 0 },
              fc := (circuitLanePullsLoopV2 c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 FactsIdx.empty
                { hasLite := 0, lite := FactsIdx.empty, hasFull := 0, full := FactsIdx.empty } 0 0).fc }).res =
          (if c.prepHeight == 0 then
            circuitUnsegRomLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
              (.cons lk0 lkr) 0 0 0 emptyBoolFacts
              (circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 emptyBoolFacts
                { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts } 0 0).fc
           else
            { res := { fst := 0, snd := 0 },
              fc := (circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 emptyBoolFacts
                { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts } 0 0).fc }).res ∧
          FactsIdxCacheRel c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
            (if c.prepHeight == 0 then
              circuitUnsegRomLoopV2 c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 0 0 FactsIdx.empty
                (circuitLanePullsLoopV2 c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                  (.cons lk0 lkr) 0 FactsIdx.empty
                  { hasLite := 0, lite := FactsIdx.empty, hasFull := 0, full := FactsIdx.empty } 0 0).fc
             else
              { res := { fst := 0, snd := 0 },
                fc := (circuitLanePullsLoopV2 c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                  (.cons lk0 lkr) 0 FactsIdx.empty
                  { hasLite := 0, lite := FactsIdx.empty, hasFull := 0, full := FactsIdx.empty } 0 0).fc }).fc
            (if c.prepHeight == 0 then
              circuitUnsegRomLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                (.cons lk0 lkr) 0 0 0 emptyBoolFacts
                (circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                  (.cons lk0 lkr) 0 emptyBoolFacts
                  { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts } 0 0).fc
             else
              { res := { fst := 0, snd := 0 },
                fc := (circuitLanePullsLoopCached c.nodes c.nodeCount c.zeros (buildAffs c.nodes .nil 0)
                  (.cons lk0 lkr) 0 emptyBoolFacts
                  { hasLite := 0, lite := emptyBoolFacts, hasFull := 0, full := emptyBoolFacts } 0 0).fc }).fc := by
        by_cases hp : (c.prepHeight == 0) = true
        · simp only [hp, ↓reduceIte]
          exact circuitUnsegRomLoopV2_eq c.nodes c.nodeCount c.zeros
            (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 0 0 FactsIdx.empty emptyBoolFacts _ _
            (by simp [h01]) hlp.2
        · simp only [hp, Bool.false_eq_true, ↓reduceIte]
          exact ⟨trivial, hlp.2⟩
      have hfms1 := circuitForbiddenMemsegLoopV2_eq c.nodes c.nodeCount c.zeros
        (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 1 0 FactsIdx.empty emptyBoolFacts _ _
        (by simp [h01]) hur.2
      have hun := circuitUnsegRomLksLoopV2_eq c.nodes c.nodeCount c.zeros
        (buildAffs c.nodes .nil 0) (.cons lk0 lkr) 0 FactsIdx.empty emptyBoolFacts _ _ 0
        (by simp [h01]) hfms1.2
      rw [hlp.1, hur.1, hfms1.1, hun]

@[circuit_noinline]
def analyzeVkCircuitsV2 (circuits : SysCircuitList) (checkUnseg : Bool) : VkAdmissionRes :=
  match circuits with
  | .nil =>
    { lookupsOk := true, callPullsOk := true, weights := .nil,
      hasCanon := false, forbidStatic := false, forbidDyn := false,
      romWidths := .nil, hasUnseg := false }
  | .cons c rest =>
    let tail := analyzeVkCircuitsV2 rest checkUnseg
    let one := analyzeOneVkCircuitV2 c checkUnseg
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

theorem analyzeVkCircuitsV2_eq (circuits : SysCircuitList) (checkUnseg : Bool) :
    analyzeVkCircuitsV2 circuits checkUnseg = analyzeVkCircuits circuits checkUnseg := by
  induction circuits with
  | nil => rfl
  | cons c rest ih =>
    unfold analyzeVkCircuitsV2 analyzeVkCircuits
    rw [ih, analyzeOneVkCircuitV2_eq]

@[circuit_noinline]
def verifyBatchWithAdm (enforceFloor : Nat) (sys : SysKey) (adm : VkAdmissionRes)
    (batch : BatchProof) (numShards : Nat) : VerifyBatchOut :=
  let bad : VerifyBatchOut := { ok := 0, claims := .nil }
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

@[circuit_noinline]
def verifyBatchWithFloorFusedV2 (enforceFloor : Nat) (sys : SysKey) (batch : BatchProof) :
    VerifyBatchOut :=
  let bad : VerifyBatchOut := { ok := 0, claims := .nil }
  let numShards := shardHeaderListLen batch.headers
  if numShards == 0 || numShards > 65536 then bad
  else if shardProofListLen batch.proofs != numShards then bad
  else
    let adm := analyzeVkCircuitsV2 sys.circuits (numShards != 1)
    verifyBatchWithAdm enforceFloor sys adm batch numShards

theorem verifyBatchWithFloor_eq_fused_v2 (enforceFloor : Nat) (sys : SysKey) (batch : BatchProof) :
    CompressWrapPure.verifyBatchWithFloor enforceFloor sys batch =
      verifyBatchWithFloorFusedV2 enforceFloor sys batch := by
  rw [CompressionFastLookupExtra.verifyBatchWithFloor_eq_fused]
  unfold verifyBatchWithFloorFused verifyBatchWithFloorFusedV2 verifyBatchWithAdm
  dsimp only
  rw [analyzeVkCircuitsV2_eq]

/-! ### Fast single-child verification and shared-VK pair join (`AggregatePure`) -/

@[circuit_noinline]
def verifyChildBatchFast (enforceFloor : Nat) (w : ChildProofWitness) : ParseU64ListList :=
  let pSys := readSystem w.vkBytes
  if pSys.ok == 0 then { ok := 0, val := .nil, rest := .nil }
  else
    let pClaims := readClaims w.claimsBytes
    if pClaims.ok == 0 then { ok := 0, val := .nil, rest := .nil }
    else
      let pBatch := readBatchProof pSys.val.params.pinning w.proofBytes
      if pBatch.ok == 0 then { ok := 0, val := .nil, rest := .nil }
      else
        let vb := verifyBatchWithFloorFusedV2 enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then { ok := 0, val := .nil, rest := .nil }
        else if assertSameClaims vb.claims pClaims.val == 0 then { ok := 0, val := .nil, rest := .nil }
        else { ok := pClaims.ok, val := pClaims.val, rest := .nil }

theorem verifyChildBatchWithFloor_eq_fast (enforceFloor : Nat) (w : ChildProofWitness) :
    AggregatePure.verifyChildBatchWithFloor enforceFloor w =
      verifyChildBatchFast enforceFloor w := by
  unfold AggregatePure.verifyChildBatchWithFloor verifyChildBatchFast
    CompressWrapPure.verifyRootBytesWithFloor
  dsimp only
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  rw [verifyBatchWithFloor_eq_fused_v2]
  by_cases h1 : ((readSystem w.vkBytes).ok == 0) = true
  · simp only [h1, ↓reduceIte, beq_self_eq_true]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((readClaims w.claimsBytes).ok == 0) = true
    · simp only [h2, ↓reduceIte, beq_self_eq_true]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : ((readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).ok == 0) = true
      · simp only [h3, ↓reduceIte, beq_self_eq_true]
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : ((verifyBatchWithFloorFusedV2 enforceFloor (readSystem w.vkBytes).val
            (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val).ok == 0) = true
        · simp only [h4, ↓reduceIte, beq_self_eq_true]
        · simp only [h4, Bool.false_eq_true, ↓reduceIte]

@[circuit_noinline]
def byteListEq1 (a b : ByteList) : Bool :=
  match a, b with
  | .nil, .nil => true
  | .cons x ra, .cons y rb => if x == y then byteListEq1 ra rb else false
  | _, _ => false
termination_by structural a

theorem byteListEq1_eq (a b : ByteList) (h : byteListEq1 a b = true) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp [byteListEq1] at h
  | cons x ra ih =>
    cases b with
    | nil => simp [byteListEq1] at h
    | cons y rb =>
      unfold byteListEq1 at h
      by_cases hxy : (x == y) = true
      · simp only [hxy, ↓reduceIte] at h
        rw [beq_iff_eq.mp hxy, ih rb h]
      · simp only [hxy, Bool.false_eq_true, ↓reduceIte] at h

/-- 8-byte-chunked structural equality check on `ByteList`. -/
@[circuit_noinline]
def byteListEq8 (a b : ByteList) : Bool :=
  match a, b with
  | .cons x0 (.cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 (.cons x6 (.cons x7 ra))))))),
    .cons y0 (.cons y1 (.cons y2 (.cons y3 (.cons y4 (.cons y5 (.cons y6 (.cons y7 rb))))))) =>
    if x0 == y0 && x1 == y1 && x2 == y2 && x3 == y3 &&
       x4 == y4 && x5 == y5 && x6 == y6 && x7 == y7 then
      byteListEq8 ra rb
    else false
  | _, _ => byteListEq1 a b
termination_by structural a

theorem byteListEq8_eq (a b : ByteList) (h : byteListEq8 a b = true) : a = b := by
  unfold byteListEq8 at h
  split at h
  · rename_i x0 x1 x2 x3 x4 x5 x6 x7 ra y0 y1 y2 y3 y4 y5 y6 y7 rb
    by_cases hc : (x0 == y0 && x1 == y1 && x2 == y2 && x3 == y3 &&
        x4 == y4 && x5 == y5 && x6 == y6 && x7 == y7) = true
    · simp only [hc, ↓reduceIte] at h
      have hr := byteListEq8_eq ra rb h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rw [hr]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
  · exact byteListEq1_eq a b h
termination_by byteListLen a
decreasing_by
  simp_all only [byteListLen]; omega

@[circuit_noinline]
def extractChildDigest (kind : Nat) (ap : AllowedParams) (allowedDigest : Digest32Words)
    (pClaims : ParseU64ListList) : VerifyChildDigestOut :=
  let bad : VerifyChildDigestOut := { ok := 0, digest := zeroDigest32Words }
  if pClaims.ok == 0 then bad
  else
    let oc := aggrOnlyClaim pClaims.val
    if oc.ok == 0 then bad
    else if aggrClaimField oc.claim 0 != 1 then bad
    else if kind == 0 then
      if u64ListLen oc.claim != 10 then bad
      else if aggrClaimField oc.claim 1 != ap.verifyIdx then bad
      else { ok := 1, digest := aggrClaimDigest oc.claim 2 }
    else
      if u64ListLen oc.claim != 18 then bad
      else if aggrClaimField oc.claim 1 != ap.aggrIdx then bad
      else if digest32WordsEq (aggrClaimDigest oc.claim 2) allowedDigest == 0 then bad
      else { ok := 1, digest := aggrClaimDigest oc.claim 10 }

@[circuit_noinline]
def verifyChildWithAdm (enforceFloor kind : Nat) (ap : AllowedParams)
    (allowedDigest : Digest32Words) (sys : SysKey) (adm : VkAdmissionRes)
    (pClaims : ParseU64ListList) (batch : BatchProof) (numShards : Nat) : VerifyChildDigestOut :=
  let bad : VerifyChildDigestOut := { ok := 0, digest := zeroDigest32Words }
  let vb := verifyBatchWithAdm enforceFloor sys adm batch numShards
  if vb.ok == 0 then bad
  else if assertSameClaims vb.claims pClaims.val == 0 then bad
  else extractChildDigest kind ap allowedDigest pClaims

@[circuit_noinline]
def verifyChildDigestFast (enforceFloor kind : Nat) (ap : AllowedParams)
    (allowedDigest : Digest32Words) (w : ChildProofWitness) : VerifyChildDigestOut :=
  let bad : VerifyChildDigestOut := { ok := 0, digest := zeroDigest32Words }
  let vkDig := packDigest (blake3HashBytes w.vkBytes)
  let expectedVk := if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest
  if digest32WordsEq vkDig expectedVk == 0 then bad
  else
    let vc := verifyChildBatchFast enforceFloor w
    if vc.ok == 0 then bad
    else extractChildDigest kind ap allowedDigest vc

theorem verifyChildDigestFast_eq (enforceFloor kind : Nat) (ap : AllowedParams)
    (allowedDigest : Digest32Words) (w : ChildProofWitness) :
    verifyChildDigestFast enforceFloor kind ap allowedDigest w =
      AggregatePure.verifyChildDigestWithFloor enforceFloor kind ap allowedDigest w := by
  unfold verifyChildDigestFast AggregatePure.verifyChildDigestWithFloor extractChildDigest
  dsimp only
  rw [verifyChildBatchWithFloor_eq_fast]
  by_cases h1 : (digest32WordsEq (packDigest (blake3HashBytes w.vkBytes))
      (if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) == 0) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((verifyChildBatchFast enforceFloor w).ok == 0) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]

@[circuit_inline]
def verifyPairStructuralBody (outClaimDigest cLDigest cRDigest : Digest32Words)
    (w : AggrStepWitness) : Nat :=
  if checkPreimageDigest cLDigest w.child0Preimage == 0 then 0 else
  if checkPreimageDigest cRDigest w.child1Preimage == 0 then 0 else
  if checkPreimageDigest outClaimDigest w.outputBytes == 0 then 0 else
  let pL := aggrParseCheckEnv w.child0Preimage
  let pR := aggrParseCheckEnv w.child1Preimage
  let pO := aggrParseCheckEnv w.outputBytes
  if pL.ok * pR.ok * pO.ok == 0 then 0 else
  if aggrAssertSameContextBase pL.ctx pR.ctx == 0 then 0 else
  if aggrAssertSameContextBase pL.ctx pO.ctx == 0 then 0 else
  if aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      w.leftAxTreeBytes w.rightAxTreeBytes w.outAxTreeBytes == 0 then 0 else
  if digestBytesEq pL.root pR.root == 1 then 0 else
  if digestBytesEq pO.root (aggrNodeHash pL.root pR.root) == 0 then 0 else
  let tLA := aggrCheckOptionalTree pL.assumptions w.leftAsmTreeBytes
  let tRA := aggrCheckOptionalTree pR.assumptions w.rightAsmTreeBytes
  let tOA := aggrCheckOptionalTree pO.assumptions w.outAsmTreeBytes
  if tLA.ok * tRA.ok * tOA.ok == 0 then 0 else
  aggrAssertStructuralDifference tLA.val tRA.val pL.root pR.root tOA.val w.structuralPaths

/-- Shared-VK body for `verifyShapePairStructuralSharedVk` and `verifySameVkFast`: hashes,
deserializes, and runs VK circuit admission once on `w.child0.vkBytes` and verifies both
children against it. -/
@[circuit_noinline]
def verifyShapePairStructuralSameVkBody (enforceFloor leftKind rightKind : Nat) (ap : AllowedParams)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  let vkDig := packDigest (blake3HashBytes w.child0.vkBytes)
  let expectedVk := if leftKind == 0 then ap.ixvmVkDigest else ap.selfVkDigest
  if digest32WordsEq vkDig expectedVk == 0 then 0
  else
    let pSys := readSystem w.child0.vkBytes
    if pSys.ok == 0 then 0
    else
      let pClaimsL := readClaims w.child0.claimsBytes
      if pClaimsL.ok == 0 then 0
      else
        let pBatchL := readBatchProof pSys.val.params.pinning w.child0.proofBytes
        if pBatchL.ok == 0 then 0
        else
          let numShardsL := shardHeaderListLen pBatchL.val.headers
          if numShardsL == 0 || numShardsL > 65536 then 0
          else if shardProofListLen pBatchL.val.proofs != numShardsL then 0
          else
            let admL := analyzeVkCircuitsV2 pSys.val.circuits (numShardsL != 1)
            let cL := verifyChildWithAdm enforceFloor leftKind ap allowedDigest
              pSys.val admL pClaimsL pBatchL.val numShardsL
            if cL.ok == 0 then 0
            else
              let pClaimsR := readClaims w.child1.claimsBytes
              if pClaimsR.ok == 0 then 0
              else
                let pBatchR := readBatchProof pSys.val.params.pinning w.child1.proofBytes
                if pBatchR.ok == 0 then 0
                else
                  let numShardsR := shardHeaderListLen pBatchR.val.headers
                  if numShardsR == 0 || numShardsR > 65536 then 0
                  else if shardProofListLen pBatchR.val.proofs != numShardsR then 0
                  else
                    let admR :=
                      if (numShardsR != 1) == (numShardsL != 1) then admL
                      else analyzeVkCircuitsV2 pSys.val.circuits (numShardsR != 1)
                    let cR := verifyChildWithAdm enforceFloor rightKind ap allowedDigest
                      pSys.val admR pClaimsR pBatchR.val numShardsR
                    if cR.ok == 0 then 0
                    else verifyPairStructuralBody outClaimDigest cL.digest cR.digest w

/-- Shared-VK fast path for `AggregatePure.verifyShapePairStructural`: when both children have
the same kind and identical `vkBytes`, hashes, deserializes, and runs VK circuit admission once. -/
@[circuit_noinline]
def verifyShapePairStructuralSharedVk (enforceFloor leftKind rightKind : Nat) (ap : AllowedParams)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) : Nat :=
  if leftKind == rightKind && byteListEq8 w.child0.vkBytes w.child1.vkBytes then
    verifyShapePairStructuralSameVkBody enforceFloor leftKind rightKind ap allowedDigest
      outClaimDigest w
  else
    let cL := verifyChildDigestFast enforceFloor leftKind ap allowedDigest w.child0
    if cL.ok == 0 then 0
    else
      let cR := verifyChildDigestFast enforceFloor rightKind ap allowedDigest w.child1
      if cR.ok == 0 then 0
      else verifyPairStructuralBody outClaimDigest cL.digest cR.digest w

private theorem verifyChildDigestFast_ok_of_batch_ok_zero (enforceFloor kind : Nat)
    (ap : AllowedParams) (allowedDigest : Digest32Words) (w : ChildProofWitness)
    (h : (verifyChildBatchFast enforceFloor w).ok = 0) :
    (verifyChildDigestFast enforceFloor kind ap allowedDigest w).ok = 0 := by
  unfold verifyChildDigestFast
  dsimp only
  by_cases h1 : (digest32WordsEq (packDigest (blake3HashBytes w.vkBytes))
      (if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) == 0) = true
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte, h, beq_self_eq_true]

private theorem verifyChildDigestFast_expand (enforceFloor kind : Nat) (ap : AllowedParams)
    (allowedDigest : Digest32Words) (w : ChildProofWitness)
    (hvk : digest32WordsEq (packDigest (blake3HashBytes w.vkBytes))
      (if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) ≠ 0)
    (hsys : (readSystem w.vkBytes).ok ≠ 0)
    (hclaims : (readClaims w.claimsBytes).ok ≠ 0)
    (hbatch : (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).ok ≠ 0)
    (hns : (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers == 0 ||
            shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers > 65536) = false)
    (hpl : (shardProofListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.proofs !=
            shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers) = false) :
    verifyChildDigestFast enforceFloor kind ap allowedDigest w =
      verifyChildWithAdm enforceFloor kind ap allowedDigest
        (readSystem w.vkBytes).val
        (analyzeVkCircuitsV2 (readSystem w.vkBytes).val.circuits
          (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers != 1))
        (readClaims w.claimsBytes)
        (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val
        (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers) := by
  unfold verifyChildDigestFast verifyChildBatchFast verifyBatchWithFloorFusedV2 verifyChildWithAdm
  dsimp only
  simp only [beq_false_of_ne hvk, beq_false_of_ne hsys, beq_false_of_ne hclaims,
    beq_false_of_ne hbatch, hns, hpl, Bool.false_eq_true, ↓reduceIte]
  by_cases hvb : ((verifyBatchWithAdm enforceFloor (readSystem w.vkBytes).val
      (analyzeVkCircuitsV2 (readSystem w.vkBytes).val.circuits
        (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers != 1))
      (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val
      (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers)).ok == 0) = true
  · simp only [hvb, ↓reduceIte, beq_self_eq_true]
  · simp only [hvb, Bool.false_eq_true, ↓reduceIte]
    by_cases hsc : (assertSameClaims
        (verifyBatchWithAdm enforceFloor (readSystem w.vkBytes).val
          (analyzeVkCircuitsV2 (readSystem w.vkBytes).val.circuits
            (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers != 1))
          (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val
          (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers)).claims
        (readClaims w.claimsBytes).val == 0) = true
    · simp only [hsc, ↓reduceIte, beq_self_eq_true]
    · simp only [hsc, Bool.false_eq_true, ↓reduceIte, beq_false_of_ne hclaims]
      unfold extractChildDigest
      simp only [beq_false_of_ne hclaims, Bool.false_eq_true, ↓reduceIte]

theorem verifyShapePairStructural_eq_shared_vk (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    AggregatePure.verifyShapePairStructural enforceFloor leftKind rightKind ap allowedDigest outClaimDigest w =
      verifyShapePairStructuralSharedVk enforceFloor leftKind rightKind ap allowedDigest outClaimDigest w := by
  have hbase :
      AggregatePure.verifyShapePairStructural enforceFloor leftKind rightKind ap allowedDigest outClaimDigest w =
      (let cL := verifyChildDigestFast enforceFloor leftKind ap allowedDigest w.child0
       if cL.ok == 0 then 0
       else
         let cR := verifyChildDigestFast enforceFloor rightKind ap allowedDigest w.child1
         if cR.ok == 0 then 0
         else verifyPairStructuralBody outClaimDigest cL.digest cR.digest w) := by
    unfold AggregatePure.verifyShapePairStructural verifyPairStructuralBody
    rw [verifyChildDigestFast_eq, verifyChildDigestFast_eq]
  rw [hbase]
  unfold verifyShapePairStructuralSharedVk verifyShapePairStructuralSameVkBody
  dsimp only
  by_cases hcond : (leftKind == rightKind && byteListEq8 w.child0.vkBytes w.child1.vkBytes) = true
  · simp only [hcond, ↓reduceIte]
    have hk : leftKind = rightKind := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hcond).1
    have hvkEq : w.child0.vkBytes = w.child1.vkBytes :=
      byteListEq8_eq _ _ (Bool.and_eq_true_iff.mp hcond).2
    by_cases hdig : digest32WordsEq (packDigest (blake3HashBytes w.child0.vkBytes))
        (if leftKind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) = 0
    · have hcL0 : (verifyChildDigestFast enforceFloor leftKind ap allowedDigest w.child0).ok = 0 := by
        unfold verifyChildDigestFast; simp only [hdig, beq_self_eq_true, ↓reduceIte]
      simp only [hdig, hcL0, beq_self_eq_true, ↓reduceIte]
    · simp only [beq_false_of_ne hdig, Bool.false_eq_true, ↓reduceIte]
      by_cases hsys : (readSystem w.child0.vkBytes).ok = 0
      · have hcL0 : (verifyChildDigestFast enforceFloor leftKind ap allowedDigest w.child0).ok = 0 :=
          verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
            unfold verifyChildBatchFast; simp only [hsys, beq_self_eq_true, ↓reduceIte])
        simp only [hsys, hcL0, beq_self_eq_true, ↓reduceIte]
      · simp only [beq_false_of_ne hsys, Bool.false_eq_true, ↓reduceIte]
        by_cases hclL : (readClaims w.child0.claimsBytes).ok = 0
        · have hcL0 : (verifyChildDigestFast enforceFloor leftKind ap allowedDigest w.child0).ok = 0 :=
            verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
              unfold verifyChildBatchFast
              simp only [beq_false_of_ne hsys, hclL, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte])
          simp only [hclL, hcL0, beq_self_eq_true, ↓reduceIte]
        · simp only [beq_false_of_ne hclL, Bool.false_eq_true, ↓reduceIte]
          by_cases hbtL : (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).ok = 0
          · have hcL0 : (verifyChildDigestFast enforceFloor leftKind ap allowedDigest w.child0).ok = 0 :=
              verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
                unfold verifyChildBatchFast
                simp only [beq_false_of_ne hsys, beq_false_of_ne hclL, hbtL,
                  Bool.false_eq_true, beq_self_eq_true, ↓reduceIte])
            simp only [hbtL, hcL0, beq_self_eq_true, ↓reduceIte]
          · simp only [beq_false_of_ne hbtL, Bool.false_eq_true, ↓reduceIte]
            by_cases hnsL : (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.headers == 0 ||
                shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.headers > 65536) = true
            · have hcL0 : (verifyChildDigestFast enforceFloor leftKind ap allowedDigest w.child0).ok = 0 :=
                verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
                  unfold verifyChildBatchFast verifyBatchWithFloorFusedV2
                  simp only [beq_false_of_ne hsys, beq_false_of_ne hclL, beq_false_of_ne hbtL,
                    hnsL, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte])
              simp only [hnsL, hcL0, beq_self_eq_true, ↓reduceIte]
            · have hnsLF := Bool.eq_false_iff.mpr hnsL
              simp only [hnsLF, Bool.false_eq_true, ↓reduceIte]
              by_cases hplL : (shardProofListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.proofs !=
                  shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.headers) = true
              · have hcL0 : (verifyChildDigestFast enforceFloor leftKind ap allowedDigest w.child0).ok = 0 :=
                  verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
                    unfold verifyChildBatchFast verifyBatchWithFloorFusedV2
                    simp only [beq_false_of_ne hsys, beq_false_of_ne hclL, beq_false_of_ne hbtL,
                      hnsLF, hplL, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte])
                simp only [hplL, hcL0, beq_self_eq_true, ↓reduceIte]
              · have hplLF := Bool.eq_false_iff.mpr hplL
                simp only [hplLF, Bool.false_eq_true, ↓reduceIte]
                have hcL := verifyChildDigestFast_expand enforceFloor leftKind ap allowedDigest
                  w.child0 hdig hsys hclL hbtL hnsLF hplLF
                rw [hcL]
                by_cases hcLok : ((verifyChildWithAdm enforceFloor leftKind ap allowedDigest
                    (readSystem w.child0.vkBytes).val
                    (analyzeVkCircuitsV2 (readSystem w.child0.vkBytes).val.circuits
                      (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.headers != 1))
                    (readClaims w.child0.claimsBytes)
                    (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val
                    (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.headers)).ok == 0) = true
                · simp only [hcLok, ↓reduceIte]
                · simp only [hcLok, Bool.false_eq_true, ↓reduceIte]
                  have hdigR : digest32WordsEq (packDigest (blake3HashBytes w.child1.vkBytes))
                      (if rightKind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) ≠ 0 := by
                    rw [← hvkEq, ← hk]; exact hdig
                  have hsysR : (readSystem w.child1.vkBytes).ok ≠ 0 := by
                    rw [← hvkEq]; exact hsys
                  by_cases hclR : (readClaims w.child1.claimsBytes).ok = 0
                  · have hcR0 : (verifyChildDigestFast enforceFloor rightKind ap allowedDigest w.child1).ok = 0 :=
                      verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
                        unfold verifyChildBatchFast
                        simp only [beq_false_of_ne hsysR, hclR, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte])
                    simp only [hclR, hcR0, beq_self_eq_true, ↓reduceIte]
                  · simp only [beq_false_of_ne hclR, Bool.false_eq_true, ↓reduceIte]
                    by_cases hbtR : (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).ok = 0
                    · have hbtR' : (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).ok = 0 := by
                        rw [← hvkEq]; exact hbtR
                      have hcR0 : (verifyChildDigestFast enforceFloor rightKind ap allowedDigest w.child1).ok = 0 :=
                        verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
                          unfold verifyChildBatchFast
                          simp only [beq_false_of_ne hsysR, beq_false_of_ne hclR, hbtR',
                            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte])
                      simp only [hbtR, hcR0, beq_self_eq_true, ↓reduceIte]
                    · simp only [beq_false_of_ne hbtR, Bool.false_eq_true, ↓reduceIte]
                      have hbtR' : (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).ok ≠ 0 := by
                        rw [← hvkEq]; exact hbtR
                      by_cases hnsR : (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).val.headers == 0 ||
                          shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).val.headers > 65536) = true
                      · have hnsR' : (shardHeaderListLen (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).val.headers == 0 ||
                            shardHeaderListLen (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).val.headers > 65536) = true := by
                          rw [← hvkEq]; exact hnsR
                        have hcR0 : (verifyChildDigestFast enforceFloor rightKind ap allowedDigest w.child1).ok = 0 :=
                          verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
                            unfold verifyChildBatchFast verifyBatchWithFloorFusedV2
                            simp only [beq_false_of_ne hsysR, beq_false_of_ne hclR, beq_false_of_ne hbtR',
                              hnsR', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte])
                        simp only [hnsR, hcR0, beq_self_eq_true, ↓reduceIte]
                      · have hnsRF := Bool.eq_false_iff.mpr hnsR
                        have hnsRF' : (shardHeaderListLen (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).val.headers == 0 ||
                            shardHeaderListLen (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).val.headers > 65536) = false := by
                          rw [← hvkEq]; exact hnsRF
                        simp only [hnsRF, Bool.false_eq_true, ↓reduceIte]
                        by_cases hplR : (shardProofListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).val.proofs !=
                            shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).val.headers) = true
                        · have hplR' : (shardProofListLen (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).val.proofs !=
                              shardHeaderListLen (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).val.headers) = true := by
                            rw [← hvkEq]; exact hplR
                          have hcR0 : (verifyChildDigestFast enforceFloor rightKind ap allowedDigest w.child1).ok = 0 :=
                            verifyChildDigestFast_ok_of_batch_ok_zero _ _ _ _ _ (by
                              unfold verifyChildBatchFast verifyBatchWithFloorFusedV2
                              simp only [beq_false_of_ne hsysR, beq_false_of_ne hclR, beq_false_of_ne hbtR',
                                hnsRF', hplR', Bool.false_eq_true, beq_self_eq_true, ↓reduceIte])
                          simp only [hplR, hcR0, beq_self_eq_true, ↓reduceIte]
                        · have hplRF := Bool.eq_false_iff.mpr hplR
                          have hplRF' : (shardProofListLen (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).val.proofs !=
                              shardHeaderListLen (readBatchProof (readSystem w.child1.vkBytes).val.params.pinning w.child1.proofBytes).val.headers) = false := by
                            rw [← hvkEq]; exact hplRF
                          simp only [hplRF, Bool.false_eq_true, ↓reduceIte]
                          have hcR := verifyChildDigestFast_expand enforceFloor rightKind ap allowedDigest
                            w.child1 hdigR hsysR hclR hbtR' hnsRF' hplRF'
                          rw [hcR]
                          have hadmEq :
                              (if ((shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).val.headers != 1) ==
                                    (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.headers != 1)) = true then
                                analyzeVkCircuitsV2 (readSystem w.child0.vkBytes).val.circuits
                                  (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.headers != 1)
                              else
                                analyzeVkCircuitsV2 (readSystem w.child0.vkBytes).val.circuits
                                  (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).val.headers != 1)) =
                              analyzeVkCircuitsV2 (readSystem w.child0.vkBytes).val.circuits
                                (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).val.headers != 1) := by
                            cases heq : ((shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child1.proofBytes).val.headers != 1) ==
                                (shardHeaderListLen (readBatchProof (readSystem w.child0.vkBytes).val.params.pinning w.child0.proofBytes).val.headers != 1)) with
                            | false => rfl
                            | true =>
                              simp only [↓reduceIte]
                              rw [beq_iff_eq.mp heq]
                          rw [hadmEq, ← hvkEq]
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]

/-! ### Optional precomputed `self_vk` admission (`OptVkAdm`) -/

/-- Monomorphic optional `VkAdmissionRes` for skipping `analyzeVkCircuitsV2` on pinned `kind = 1`
recursive aggregation children. -/
inductive OptVkAdm where
  | none
  | some (val : VkAdmissionRes)
  deriving BEq, DecidableEq, Repr

/-- Instantiate a multi-shard `VkAdmissionRes` (`checkUnseg = true`) for a batch with the given
`checkUnseg` flag (`hasUnseg` is cleared on single-shard batches). -/
@[circuit_inline]
def selfAdmForShards (admMulti : VkAdmissionRes) (checkUnseg : Bool) : VkAdmissionRes :=
  if checkUnseg then admMulti else { admMulti with hasUnseg := false }

private theorem analyzeOneVkCircuit_false (c : SysCircuit) :
    analyzeOneVkCircuit c false = { analyzeOneVkCircuit c true with hasUnseg := false } := by
  unfold analyzeOneVkCircuit
  dsimp only
  cases c.lookups with
  | nil => rfl
  | cons _ _ =>
    dsimp only
    by_cases hmw : ((circuitMemsegWidth c (buildAffs c.nodes .nil 0)).fst == 1) = true
    · simp only [hmw, ↓reduceIte]
    · simp only [hmw, Bool.false_eq_true, ↓reduceIte]

/-- `analyzeVkCircuitsV2 circuits checkUnseg` agrees with `analyzeVkCircuitsV2 circuits true`
on all fields except `hasUnseg`, which is `false` when `checkUnseg = false`. -/
theorem analyzeVkCircuitsV2_eq_selfAdmForShards (circuits : SysCircuitList) (checkUnseg : Bool) :
    analyzeVkCircuitsV2 circuits checkUnseg =
      selfAdmForShards (analyzeVkCircuitsV2 circuits true) checkUnseg := by
  cases checkUnseg with
  | true => rfl
  | false =>
    simp only [selfAdmForShards, Bool.false_eq_true, ↓reduceIte]
    rw [analyzeVkCircuitsV2_eq, analyzeVkCircuitsV2_eq]
    induction circuits with
    | nil => rfl
    | cons c rest ih =>
      unfold analyzeVkCircuits
      dsimp only
      rw [ih, analyzeOneVkCircuit_false c]
      simp only [Bool.or_false]

/-- Extract structural equality from a nonzero `digest32WordsEq` result. -/
theorem digest32WordsEq_eq_of_ne_zero {a b : Digest32Words}
    (h : digest32WordsEq a b ≠ 0) : a = b := by
  cases a; cases b
  unfold digest32WordsEq at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl
  · exact absurd rfl h

/-- Soundness predicate for an optional precomputed multi-shard `VkAdmissionRes` bound to
`selfVkDigest`: whenever present, every verifying key matching `selfVkDigest` that decodes via
`readSystem` yields that exact `analyzeVkCircuitsV2 _ true` result. -/
def SelfAdmSound (selfVkDigest : Digest32Words) (selfAdm? : OptVkAdm) : Prop :=
  match selfAdm? with
  | .none => True
  | .some adm =>
    ∀ vkBytes : ByteList,
      packDigest (blake3HashBytes vkBytes) = selfVkDigest →
      (readSystem vkBytes).ok ≠ 0 →
      adm = analyzeVkCircuitsV2 (readSystem vkBytes).val.circuits true

/-- Select precomputed `selfAdm?` for `kind ≠ 0` when present, otherwise run
`analyzeVkCircuitsV2`. -/
@[circuit_inline]
def resolveVkAdm (kind : Nat) (selfAdm? : OptVkAdm) (circuits : SysCircuitList)
    (checkUnseg : Bool) : VkAdmissionRes :=
  if kind == 0 then analyzeVkCircuitsV2 circuits checkUnseg
  else
    match selfAdm? with
    | .none => analyzeVkCircuitsV2 circuits checkUnseg
    | .some adm => selfAdmForShards adm checkUnseg

private theorem resolveVkAdm_eq (kind : Nat) (selfVkDigest : Digest32Words)
    (selfAdm? : OptVkAdm) (hSelf : SelfAdmSound selfVkDigest selfAdm?)
    (vkBytes : ByteList)
    (hdig : kind ≠ 0 → packDigest (blake3HashBytes vkBytes) = selfVkDigest)
    (hsys : (readSystem vkBytes).ok ≠ 0) (checkUnseg : Bool) :
    resolveVkAdm kind selfAdm? (readSystem vkBytes).val.circuits checkUnseg =
      analyzeVkCircuitsV2 (readSystem vkBytes).val.circuits checkUnseg := by
  unfold resolveVkAdm
  by_cases hk : kind = 0
  · simp only [hk, beq_self_eq_true, ↓reduceIte]
  · simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte]
    cases selfAdm? with
    | none => rfl
    | some adm =>
      rw [hSelf vkBytes (hdig hk) hsys]
      exact (analyzeVkCircuitsV2_eq_selfAdmForShards _ checkUnseg).symm

/-- Single-child digest verification that skips `analyzeVkCircuitsV2` on `kind ≠ 0` when
`selfAdm?` is provided. -/
@[circuit_noinline]
def verifyChildDigestWithSelfAdm (enforceFloor kind : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (allowedDigest : Digest32Words) (w : ChildProofWitness) :
    VerifyChildDigestOut :=
  let bad : VerifyChildDigestOut := { ok := 0, digest := zeroDigest32Words }
  let vkDig := packDigest (blake3HashBytes w.vkBytes)
  let expectedVk := if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest
  if digest32WordsEq vkDig expectedVk == 0 then bad
  else
    let pSys := readSystem w.vkBytes
    if pSys.ok == 0 then bad
    else
      let pClaims := readClaims w.claimsBytes
      if pClaims.ok == 0 then bad
      else
        let pBatch := readBatchProof pSys.val.params.pinning w.proofBytes
        if pBatch.ok == 0 then bad
        else
          let numShards := shardHeaderListLen pBatch.val.headers
          if numShards == 0 || numShards > 65536 then bad
          else if shardProofListLen pBatch.val.proofs != numShards then bad
          else
            let adm := resolveVkAdm kind selfAdm? pSys.val.circuits (numShards != 1)
            verifyChildWithAdm enforceFloor kind ap allowedDigest
              pSys.val adm pClaims pBatch.val numShards

theorem verifyChildDigestWithSelfAdm_eq (enforceFloor kind : Nat) (ap : AllowedParams)
    (selfAdm? : OptVkAdm) (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest : Digest32Words) (w : ChildProofWitness) :
    verifyChildDigestWithSelfAdm enforceFloor kind ap selfAdm? allowedDigest w =
      AggregatePure.verifyChildDigestWithFloor enforceFloor kind ap allowedDigest w := by
  rw [← verifyChildDigestFast_eq]
  unfold verifyChildDigestWithSelfAdm verifyChildDigestFast verifyChildBatchFast
    verifyBatchWithFloorFusedV2 verifyChildWithAdm
  dsimp only
  by_cases hdig : (digest32WordsEq (packDigest (blake3HashBytes w.vkBytes))
      (if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) == 0) = true
  · simp only [hdig, ↓reduceIte]
  · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
    have hdigNe : digest32WordsEq (packDigest (blake3HashBytes w.vkBytes))
        (if kind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) ≠ 0 := by
      intro h; rw [h] at hdig; exact hdig rfl
    have hdigSelf : kind ≠ 0 → packDigest (blake3HashBytes w.vkBytes) = ap.selfVkDigest := by
      intro hk
      have heq := digest32WordsEq_eq_of_ne_zero hdigNe
      simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at heq
      exact heq
    by_cases hsys : ((readSystem w.vkBytes).ok == 0) = true
    · simp only [hsys, ↓reduceIte, beq_self_eq_true]
    · simp only [hsys, Bool.false_eq_true, ↓reduceIte]
      have hsysNe : (readSystem w.vkBytes).ok ≠ 0 := by intro h; simp [h] at hsys
      by_cases hcl : ((readClaims w.claimsBytes).ok == 0) = true
      · simp only [hcl, ↓reduceIte, beq_self_eq_true]
      · simp only [hcl, Bool.false_eq_true, ↓reduceIte]
        by_cases hbt : ((readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).ok == 0) = true
        · simp only [hbt, ↓reduceIte, beq_self_eq_true]
        · simp only [hbt, Bool.false_eq_true, ↓reduceIte]
          by_cases hns : (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers == 0 ||
              shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers > 65536) = true
          · simp only [hns, ↓reduceIte, beq_self_eq_true]
          · simp only [hns, Bool.false_eq_true, ↓reduceIte]
            by_cases hpl : (shardProofListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.proofs !=
                shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers) = true
            · simp only [hpl, ↓reduceIte, beq_self_eq_true]
            · simp only [hpl, Bool.false_eq_true, ↓reduceIte]
              rw [resolveVkAdm_eq kind ap.selfVkDigest selfAdm? hSelf w.vkBytes hdigSelf hsysNe]
              by_cases hvb : ((verifyBatchWithAdm enforceFloor (readSystem w.vkBytes).val
                  (analyzeVkCircuitsV2 (readSystem w.vkBytes).val.circuits
                    (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers != 1))
                  (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val
                  (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers)).ok == 0) = true
              · simp only [hvb, ↓reduceIte, beq_self_eq_true]
              · simp only [hvb, Bool.false_eq_true, ↓reduceIte]
                by_cases hsc : (assertSameClaims
                    (verifyBatchWithAdm enforceFloor (readSystem w.vkBytes).val
                      (analyzeVkCircuitsV2 (readSystem w.vkBytes).val.circuits
                        (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers != 1))
                      (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val
                      (shardHeaderListLen (readBatchProof (readSystem w.vkBytes).val.params.pinning w.proofBytes).val.headers)).claims
                    (readClaims w.claimsBytes).val == 0) = true
                · simp only [hsc, ↓reduceIte, beq_self_eq_true]
                · simp only [hsc, Bool.false_eq_true, ↓reduceIte, hcl]
                  unfold extractChildDigest
                  simp only [hcl, Bool.false_eq_true, ↓reduceIte]

/-- Shared-VK structural pair-join body that skips `analyzeVkCircuitsV2` on `leftKind ≠ 0` when
`selfAdm?` is provided. -/
@[circuit_noinline]
def verifyShapePairStructuralSameVkBodyWithSelfAdm (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) : Nat :=
  let vkDig := packDigest (blake3HashBytes w.child0.vkBytes)
  let expectedVk := if leftKind == 0 then ap.ixvmVkDigest else ap.selfVkDigest
  if digest32WordsEq vkDig expectedVk == 0 then 0
  else
    let pSys := readSystem w.child0.vkBytes
    if pSys.ok == 0 then 0
    else
      let pClaimsL := readClaims w.child0.claimsBytes
      if pClaimsL.ok == 0 then 0
      else
        let pBatchL := readBatchProof pSys.val.params.pinning w.child0.proofBytes
        if pBatchL.ok == 0 then 0
        else
          let numShardsL := shardHeaderListLen pBatchL.val.headers
          if numShardsL == 0 || numShardsL > 65536 then 0
          else if shardProofListLen pBatchL.val.proofs != numShardsL then 0
          else
            let admL := resolveVkAdm leftKind selfAdm? pSys.val.circuits (numShardsL != 1)
            let cL := verifyChildWithAdm enforceFloor leftKind ap allowedDigest
              pSys.val admL pClaimsL pBatchL.val numShardsL
            if cL.ok == 0 then 0
            else
              let pClaimsR := readClaims w.child1.claimsBytes
              if pClaimsR.ok == 0 then 0
              else
                let pBatchR := readBatchProof pSys.val.params.pinning w.child1.proofBytes
                if pBatchR.ok == 0 then 0
                else
                  let numShardsR := shardHeaderListLen pBatchR.val.headers
                  if numShardsR == 0 || numShardsR > 65536 then 0
                  else if shardProofListLen pBatchR.val.proofs != numShardsR then 0
                  else
                    let admR :=
                      if (numShardsR != 1) == (numShardsL != 1) then admL
                      else resolveVkAdm leftKind selfAdm? pSys.val.circuits (numShardsR != 1)
                    let cR := verifyChildWithAdm enforceFloor rightKind ap allowedDigest
                      pSys.val admR pClaimsR pBatchR.val numShardsR
                    if cR.ok == 0 then 0
                    else verifyPairStructuralBody outClaimDigest cL.digest cR.digest w

theorem verifyShapePairStructuralSameVkBodyWithSelfAdm_eq (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapePairStructuralSameVkBodyWithSelfAdm enforceFloor leftKind rightKind ap selfAdm?
      allowedDigest outClaimDigest w =
      verifyShapePairStructuralSameVkBody enforceFloor leftKind rightKind ap allowedDigest
        outClaimDigest w := by
  unfold verifyShapePairStructuralSameVkBodyWithSelfAdm verifyShapePairStructuralSameVkBody
  dsimp only
  by_cases hdig : (digest32WordsEq (packDigest (blake3HashBytes w.child0.vkBytes))
      (if leftKind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) == 0) = true
  · simp only [hdig, ↓reduceIte]
  · simp only [hdig, Bool.false_eq_true, ↓reduceIte]
    have hdigNe : digest32WordsEq (packDigest (blake3HashBytes w.child0.vkBytes))
        (if leftKind == 0 then ap.ixvmVkDigest else ap.selfVkDigest) ≠ 0 := by
      intro h; rw [h] at hdig; exact hdig rfl
    have hdigSelf : leftKind ≠ 0 → packDigest (blake3HashBytes w.child0.vkBytes) = ap.selfVkDigest := by
      intro hk
      have heq := digest32WordsEq_eq_of_ne_zero hdigNe
      simp only [beq_false_of_ne hk, Bool.false_eq_true, ↓reduceIte] at heq
      exact heq
    by_cases hsys : ((readSystem w.child0.vkBytes).ok == 0) = true
    · simp only [hsys, ↓reduceIte]
    · simp only [hsys, Bool.false_eq_true, ↓reduceIte]
      have hsysNe : (readSystem w.child0.vkBytes).ok ≠ 0 := by intro h; simp [h] at hsys
      rw [resolveVkAdm_eq leftKind ap.selfVkDigest selfAdm? hSelf w.child0.vkBytes hdigSelf hsysNe,
        resolveVkAdm_eq leftKind ap.selfVkDigest selfAdm? hSelf w.child0.vkBytes hdigSelf hsysNe]

/-- Shared-VK structural pair join supporting optional precomputed `selfAdm?` for `kind ≠ 0`. -/
@[circuit_noinline]
def verifyShapePairStructuralSharedVkWithSelfAdm (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (allowedDigest outClaimDigest : Digest32Words)
    (w : AggrStepWitness) : Nat :=
  if leftKind == rightKind && byteListEq8 w.child0.vkBytes w.child1.vkBytes then
    verifyShapePairStructuralSameVkBodyWithSelfAdm enforceFloor leftKind rightKind ap selfAdm?
      allowedDigest outClaimDigest w
  else
    let cL := verifyChildDigestWithSelfAdm enforceFloor leftKind ap selfAdm? allowedDigest w.child0
    if cL.ok == 0 then 0
    else
      let cR := verifyChildDigestWithSelfAdm enforceFloor rightKind ap selfAdm? allowedDigest w.child1
      if cR.ok == 0 then 0
      else verifyPairStructuralBody outClaimDigest cL.digest cR.digest w

theorem verifyShapePairStructuralSharedVkWithSelfAdm_eq (enforceFloor leftKind rightKind : Nat)
    (ap : AllowedParams) (selfAdm? : OptVkAdm) (hSelf : SelfAdmSound ap.selfVkDigest selfAdm?)
    (allowedDigest outClaimDigest : Digest32Words) (w : AggrStepWitness) :
    verifyShapePairStructuralSharedVkWithSelfAdm enforceFloor leftKind rightKind ap selfAdm?
      allowedDigest outClaimDigest w =
      AggregatePure.verifyShapePairStructural enforceFloor leftKind rightKind ap allowedDigest
        outClaimDigest w := by
  rw [verifyShapePairStructural_eq_shared_vk]
  unfold verifyShapePairStructuralSharedVkWithSelfAdm verifyShapePairStructuralSharedVk
  rw [verifyShapePairStructuralSameVkBodyWithSelfAdm_eq enforceFloor leftKind rightKind ap selfAdm? hSelf,
    verifyChildDigestWithSelfAdm_eq enforceFloor leftKind ap selfAdm? hSelf,
    verifyChildDigestWithSelfAdm_eq enforceFloor rightKind ap selfAdm? hSelf,
    verifyChildDigestFast_eq, verifyChildDigestFast_eq]

private theorem byteListEq8_self : ∀ a : ByteList, byteListEq8 a a = true
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ ra))))))) => by
    simp only [byteListEq8, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact byteListEq8_self ra
  | .nil => rfl
  | .cons _ .nil => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ .nil) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ .nil)) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ (.cons _ .nil))) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))) => by simp [byteListEq8, byteListEq1]
  | .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil)))))) => by simp [byteListEq8, byteListEq1]

/-- O(1) shared-VK dispatch for `AggregatePure.verifyAggregateStep`: when both children share
the same `vkBytes`, structural same-kind pair joins (shapes 6 and 9) invoke
`verifyShapePairStructuralSameVkBody` directly without scanning `byteListEq8`. -/
@[circuit_noinline]
def verifyAggregateStepSameVk (a c : Digest32Words) (w : AggrStepWitness) : Nat :=
  if w.shape == 6 || w.shape == 9 then
    let pa := parseAllowedBlob a w.allowedBytes
    if pa.ok == 0 then 0
    else if w.shape == 6 then verifyShapePairStructuralSameVkBody 1 0 0 pa.val a c w
    else verifyShapePairStructuralSameVkBody 1 1 1 pa.val a c w
  else verifyAggregateStepWithFloor 1 a c w

theorem verifyAggregateStepSameVk_eq (a c : Digest32Words) (w : AggrStepWitness)
    (hvk : w.child0.vkBytes = w.child1.vkBytes) :
    verifyAggregateStep a c w = verifyAggregateStepSameVk a c w := by
  unfold verifyAggregateStep verifyAggregateStepSameVk
  by_cases h6 : w.shape = 6
  · unfold verifyAggregateStepWithFloor
    simp only [h6, beq_self_eq_true, Bool.true_or, ↓reduceIte,
      Nat.reduceBEq, Bool.false_eq_true]
    by_cases hpa : ((parseAllowedBlob a w.allowedBytes).ok == 0) = true
    · simp only [hpa, ↓reduceIte]
    · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
      rw [verifyShapePairStructural_eq_shared_vk]
      simp only [verifyShapePairStructuralSharedVk, hvk, beq_self_eq_true, byteListEq8_self,
        Bool.and_self, ↓reduceIte]
  · by_cases h9 : w.shape = 9
    · unfold verifyAggregateStepWithFloor
      simp only [h9, beq_self_eq_true, Bool.or_true, ↓reduceIte,
        Nat.reduceBEq, Bool.false_eq_true]
      by_cases hpa : ((parseAllowedBlob a w.allowedBytes).ok == 0) = true
      · simp only [hpa, ↓reduceIte]
      · simp only [hpa, Bool.false_eq_true, ↓reduceIte]
        rw [verifyShapePairStructural_eq_shared_vk]
        simp only [verifyShapePairStructuralSharedVk, hvk, beq_self_eq_true, byteListEq8_self,
          Bool.and_self, ↓reduceIte]
    · have hb6 : (w.shape == 6) = false := beq_false_of_ne h6
      have hb9 : (w.shape == 9) = false := beq_false_of_ne h9
      simp only [hb6, hb9, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-! ### Equation override table and axiom locks -/

/-- `(definition, equation theorem)` pairs for an `ix-compile --equations-out` sidecar. -/
def equationOverrides : List (String × String) :=
  [("CompressWrapPure.zwoClose", "FastBoolFacts.zwoClose_eq_fast"),
   ("CompressWrapPure.liftTags", "FastBoolFacts.liftTags_eq_fast"),
   ("CompressWrapPure.liftLeSums", "FastBoolFacts.liftLeSums_eq_fast"),
   ("CompressWrapPure.addPairsWith", "FastBoolFacts.addPairsWith_eq_fast"),
   ("CompressWrapPure.addCliquePairs", "FastBoolFacts.addCliquePairs_eq_fast"),
   ("CompressWrapPure.addCrossPairs", "FastBoolFacts.addCrossPairs_eq_fast"),
   ("CompressWrapPure.addZwoList", "FastBoolFacts.addZwoList_eq_fast"),
   ("CompressWrapPure.verifyBatchWithFloor", "FastBoolFacts.verifyBatchWithFloor_eq_fused_v2"),
   ("AggregatePure.verifyChildBatchWithFloor", "FastBoolFacts.verifyChildBatchWithFloor_eq_fast"),
   ("AggregatePure.verifyShapePairStructural", "FastBoolFacts.verifyShapePairStructural_eq_shared_vk")]

/-- info: 'FastBoolFacts.zwoClose_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zwoClose_eq_fast

/-- info: 'FastBoolFacts.liftTags_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms liftTags_eq_fast

/-- info: 'FastBoolFacts.liftLeSums_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms liftLeSums_eq_fast

/-- info: 'FastBoolFacts.addPairsWith_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addPairsWith_eq_fast

/-- info: 'FastBoolFacts.addCliquePairs_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addCliquePairs_eq_fast

/-- info: 'FastBoolFacts.addCrossPairs_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addCrossPairs_eq_fast

/-- info: 'FastBoolFacts.addZwoList_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addZwoList_eq_fast

/-- info: 'FastBoolFacts.verifyBatchWithFloor_eq_fused_v2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBatchWithFloor_eq_fused_v2

/-- info: 'FastBoolFacts.verifyChildBatchWithFloor_eq_fast' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyChildBatchWithFloor_eq_fast

/-- info: 'FastBoolFacts.verifyShapePairStructural_eq_shared_vk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyShapePairStructural_eq_shared_vk

/-- info: 'FastBoolFacts.verifyChildDigestWithSelfAdm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyChildDigestWithSelfAdm_eq

/-- info: 'FastBoolFacts.verifyShapePairStructuralSharedVkWithSelfAdm_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyShapePairStructuralSharedVkWithSelfAdm_eq

/-- info: 'FastBoolFacts.verifyAggregateStepSameVk_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyAggregateStepSameVk_eq

end FastBoolFacts
