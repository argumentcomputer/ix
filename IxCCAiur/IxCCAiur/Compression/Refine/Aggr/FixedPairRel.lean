import IxCCAiur.Compression.Refine.Aggr.FixedShapesSpec
import IxCCAiur.Compression.Refine.Aggr.ShapesStructuralDiff
import IxCCAiur.Compression.Refine.AggrTreePinned
import Ix.Aggr.TreeOrder

/-! # Pair-shape witness conversion, collision bridges, and semantic join relations

Connects the heap-free fixed-key pair specifications in `Refine.Aggr.FixedShapesSpec`
(`PairFlatRel`, `PairStructuralRel`, `PairFlatSpec`, `PairStructuralSpec`, and `ShapeSpec`
for shapes `2–9`) to the witness and address-level join-relation theorems in
`Refine.Aggregation` (`ShapesStructuralDiff`) and `AggregateSpec` (`AggrTreePinned`):

* **Preimage & collision bridge:** maps finite `ByteArray` preimage tables to `ByteList`
  lists (`preimagesToByteLists`), lifts `¬ Refine.Range.Collision hashed` to `Address.blake3Pure`
  injectivity via `Refine.Aggregation.no_address_collision_of_byteList` (discharging the
  `≤ 1024 * 2^64` byte-length bound automatically for 33- and 65-byte Merkle preimages), and
  constructs `AggregateSpec.Blake3BindingOn` when no 33/65-byte Merkle preimage in the table
  hashes to `0^32` (`dummyDigestBytes`).
* **Witness packing:** proves `pairFlatRel_iff_witness` and `pairStructuralRel_iff_witness`,
  packing `PairFlatRel` into `Refine.Aggregation.FlatPairWitness` and `PairStructuralRel` into
  `Refine.Aggregation.StructuralPairWitness` while normalizing unused optional-tree and
  short-circuited axiom-merge witness byte streams to `[]`.
* **Semantic joins:** derives `_root_.Aggr.JoinRel` (shapes `2–5`),
  `_root_.Aggr.StructuralJoinRel` (shapes `6–9`), and `_root_.Aggr.AxiomMergeRel` on
  `_root_.Address` both parametrically for any witness-local root decoder and concretely for
  `AggregateSpec.canonicalAddrSetOn preTbl` under `AggregateSpec.Blake3BindingOn preTbl`, as
  well as directly from `FixedShapesSpec.PairFlatSpec`, `FixedShapesSpec.PairStructuralSpec`,
  and `FixedShapesSpec.ShapeSpec`.

Note: `Refine.Aggregation` and `Refine.Aggr.FixedBindingPrim` share four short declaration names
(`assert_structural_difference_refines`, `assert_structural_difference_refines'`,
`discharge_choice_refines`, `fold_path_refines`); neither namespace is opened unqualified here.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Refine.Aggr.FixedPairRel

open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Refine.Range (Collision)
open Refine.Aggr (keyDigest)
open Refine.Aggr.FixedParent (Child)
open Refine.Aggregation
  (FlatPairWitness StructuralPairWitness CanTreeBound OptTreeBound
   ofL ofL_toL axiomsMerge_sound no_address_collision_of_byteList)
open AggregateSpec
  (PreimagesIn optAddrSet digestBytesToAddress aggrCanonicalTreePreimages aggrTreeBytesLeaves
   AggrMerklePathToOn aggrNodePreimage aggrLeafPreimage Blake3BindingOn canonicalAggrDecodersOn
   canonicalAggrDecodersOn_commitments canonicalAddrSetOn AggrTreeCommitments
   preimagesIn_refl preimagesIn_append_left preimagesIn_append_right)

/-! ## Section 1: Preimage tables, size bounds, and collision bridges -/

/-- Convert a finite `ByteArray` preimage table into the `ByteList` representation tracked by
`Refine.Range.Collision`. -/
def preimagesToByteLists (pre : List ByteArray) : List ByteList :=
  pre.map (fun ba => ofBytes ba.data.toList)

theorem byteListToUInt8List_ofBytes : ∀ bs : List UInt8,
    CompressWrapSpec.byteListToUInt8List (ofBytes bs) = bs
  | [] => rfl
  | b :: rest => by
    simp only [ofBytes, CompressWrapSpec.byteListToUInt8List, byteListToUInt8List_ofBytes rest,
      List.cons.injEq, and_true]
    exact UInt8.ofNat_toNat

/-- `byteListToByteArray` inverts `ofBytes` on every `List UInt8`. -/
theorem byteListToByteArray_ofBytes (bs : List UInt8) :
    CompressWrapSpec.byteListToByteArray (ofBytes bs) = ⟨bs.toArray⟩ := by
  unfold CompressWrapSpec.byteListToByteArray
  rw [byteListToUInt8List_ofBytes]

/-- `ofBytes` is injective on `List UInt8`. -/
theorem list_eq_of_ofBytes_eq : ∀ {xs ys : List UInt8},
    ofBytes xs = ofBytes ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | _ :: _, _ :: _, h => by
    simp only [ofBytes, ByteList.cons.injEq] at h
    exact congrArg₂ List.cons (UInt8.ext h.1) (list_eq_of_ofBytes_eq h.2)

/-- `keyDigest` unfolds directly to `packDigest (blake3HashBytes (ofBytes bs))`. -/
theorem keyDigest_eq_packDigest (bs : List UInt8) :
    keyDigest bs = packDigest (blake3HashBytes (ofBytes bs)) := rfl

theorem preimagesToByteLists_mem {ba : ByteArray} {pre : List ByteArray} (h : ba ∈ pre) :
    ofBytes ba.data.toList ∈ preimagesToByteLists pre :=
  List.mem_map_of_mem h

theorem preimagesToByteLists_mono {a b : List ByteArray} (h : PreimagesIn a b) :
    preimagesToByteLists a ⊆ preimagesToByteLists b := by
  intro x hx
  obtain ⟨ba, hba, rfl⟩ := List.mem_map.mp hx
  exact List.mem_map_of_mem (h ba hba)

theorem preimagesToByteLists_append (a b : List ByteArray) :
    preimagesToByteLists (a ++ b) = preimagesToByteLists a ++ preimagesToByteLists b :=
  List.map_append

/-- Without a `Refine.Range.Collision` on `hashed`, any two byte arrays in `preTbl` whose `ofBytes`
encodings appear in `hashed` and whose sizes are at most `1024 * 2^64` are equal whenever their
`Address.blake3Pure` digests agree. -/
theorem no_address_collision_of_noCollision {preTbl : List ByteArray} {hashed : List ByteList}
    (hsub : preimagesToByteLists preTbl ⊆ hashed)
    (nc : ¬ Collision hashed)
    {a b : ByteArray} (ha : a ∈ preTbl) (hb : b ∈ preTbl)
    (hsa : a.size ≤ 1024 * 2 ^ 64) (hsb : b.size ≤ 1024 * 2 ^ 64)
    (heq : _root_.Address.blake3Pure a = _root_.Address.blake3Pure b) : a = b :=
  no_address_collision_of_byteList
    (fun _ hx _ hy hh => Refine.Range.eq_of_noCollision nc (hsub hx) (hsub hy) hh)
    ha hb hsa hsb heq

/-- Without a `Refine.Range.Collision` on `hashed`, `Address.blake3Pure` is injective on all
33/65-byte entries of `FlatPairWitness.preimages` once included in `hashed`. -/
theorem flatPair_preimages_no_address_collision {w : FlatPairWitness} {hashed : List ByteList}
    (hsub : preimagesToByteLists w.preimages ⊆ hashed)
    (nc : ¬ Collision hashed)
    {a b : ByteArray} (ha : a ∈ w.preimages) (hb : b ∈ w.preimages)
    (heq : _root_.Address.blake3Pure a = _root_.Address.blake3Pure b) : a = b := by
  have hsa : a.size ≤ 1024 * 2 ^ 64 := by
    rcases w.preimages_size ha with h | h <;> omega
  have hsb : b.size ≤ 1024 * 2 ^ 64 := by
    rcases w.preimages_size hb with h | h <;> omega
  exact no_address_collision_of_noCollision hsub nc ha hb hsa hsb heq

/-- Without a `Refine.Range.Collision` on `hashed`, `Address.blake3Pure` is injective on all
33/65-byte entries of `StructuralPairWitness.preimages` once included in `hashed`. -/
theorem structuralPair_preimages_no_address_collision {pL pR : ParseCheckEnvOut}
    {w : StructuralPairWitness} {hashed : List ByteList}
    (hsub : preimagesToByteLists (w.preimages pL pR) ⊆ hashed)
    (nc : ¬ Collision hashed)
    {a b : ByteArray} (ha : a ∈ w.preimages pL pR) (hb : b ∈ w.preimages pL pR)
    (heq : _root_.Address.blake3Pure a = _root_.Address.blake3Pure b) : a = b := by
  have hsa : a.size ≤ 1024 * 2 ^ 64 := by
    rcases w.preimages_size pL pR ha with h | h <;> omega
  have hsb : b.size ≤ 1024 * 2 ^ 64 := by
    rcases w.preimages_size pL pR hb with h | h <;> omega
  exact no_address_collision_of_noCollision hsub nc ha hb hsa hsb heq

/-- Without a `Refine.Range.Collision` on `hashed`, equal `keyDigest` values imply equal byte
lists whenever both `ofBytes` encodings lie in `hashed`. -/
theorem eq_of_keyDigest_eq_noCollision {hashed : List ByteList}
    (nc : ¬ Collision hashed) {l₁ l₂ : List UInt8}
    (h₁ : ofBytes l₁ ∈ hashed) (h₂ : ofBytes l₂ ∈ hashed)
    (heq : keyDigest l₁ = keyDigest l₂) : l₁ = l₂ :=
  list_eq_of_ofBytes_eq
    (Refine.Range.eq_of_noCollision nc h₁ h₂ (Refine.Range.packDigest_inj heq))

/-- Finite-domain zero-preimage-resistance side condition required alongside collision-freedom
for `AggregateSpec.Blake3BindingOn` (needed because odd Merkle levels are padded with
`dummyDigestBytes = 0^32`). -/
def NoZeroMerkleOn (preTbl : List ByteArray) : Prop :=
  ∀ a ∈ preTbl, (a.size = 33 ∨ a.size = 65) →
    _root_.Address.blake3Pure a ≠ digestBytesToAddress dummyDigestBytes

/-- Build `AggregateSpec.Blake3BindingOn preTbl` from absence of a `Refine.Range.Collision` on an
enclosing `hashed : List ByteList`, the BLAKE3 length bound `≤ 1024 * 2^64` on every entry of
`preTbl`, and `NoZeroMerkleOn preTbl`. -/
theorem blake3BindingOn_of_noCollision {preTbl : List ByteArray} {hashed : List ByteList}
    (hsub : preimagesToByteLists preTbl ⊆ hashed)
    (nc : ¬ Collision hashed)
    (hsizes : ∀ a ∈ preTbl, a.size ≤ 1024 * 2 ^ 64)
    (hnoZero : NoZeroMerkleOn preTbl) :
    Blake3BindingOn preTbl where
  no_collision _ ha _ hb heq :=
    no_address_collision_of_noCollision hsub nc ha hb (hsizes _ ha) (hsizes _ hb) heq
  no_zero_merkle := hnoZero

private theorem pairHashesPreimages_size : ∀ xs : DigestBytesList,
    ∀ ba ∈ AggregateSpec.aggrPairHashesPreimages xs, ba.size = 33 ∨ ba.size = 65
  | .nil, _, h => by cases h
  | .cons _ .nil, ba, h => by
    simp only [AggregateSpec.aggrPairHashesPreimages, List.mem_singleton] at h
    exact .inr (h ▸ Refine.Aggregation.aggrNodePreimage_size _ _)
  | .cons _ (.cons _ tail), ba, h => by
    simp only [AggregateSpec.aggrPairHashesPreimages, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inr (Refine.Aggregation.aggrNodePreimage_size _ _)
    · exact pairHashesPreimages_size tail ba htl

private theorem reduceHashesPreimages_size : ∀ (n : Nat) (xs : DigestBytesList)
    (ba : ByteArray), ba ∈ AggregateSpec.aggrReduceHashesPreimages n xs → ba.size = 33 ∨ ba.size = 65
  | 0, _, _, h => by cases h
  | _ + 1, .nil, _, h => by cases h
  | _ + 1, .cons _ .nil, _, h => by cases h
  | n + 1, .cons _ (.cons _ _), ba, h => by
    simp only [AggregateSpec.aggrReduceHashesPreimages, List.mem_append] at h
    exact h.elim (pairHashesPreimages_size _ ba) (reduceHashesPreimages_size n _ ba)

private theorem leafHashesPreimages_size : ∀ xs : DigestBytesList,
    ∀ ba ∈ AggregateSpec.aggrLeafHashesPreimages xs, ba.size = 33 ∨ ba.size = 65
  | .nil, _, h => by cases h
  | .cons _ rest, ba, h => by
    simp only [AggregateSpec.aggrLeafHashesPreimages, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inl (Refine.Aggregation.aggrLeafPreimage_size _)
    · exact leafHashesPreimages_size rest ba htl

/-- Every entry of `aggrCanonicalTreePreimages xs` is a 33-byte leaf or 65-byte node preimage. -/
theorem canonicalTreePreimages_size (xs : DigestBytesList) {ba : ByteArray}
    (h : ba ∈ aggrCanonicalTreePreimages xs) : ba.size = 33 ∨ ba.size = 65 := by
  simp only [aggrCanonicalTreePreimages, List.mem_append] at h
  exact h.elim (leafHashesPreimages_size xs ba) (reduceHashesPreimages_size _ _ ba)

/-- Every entry of `aggrCanonicalTreePreimages xs` satisfies the BLAKE3 length bound `≤ 1024 * 2^64`. -/
theorem canonicalTreePreimages_size_le (xs : DigestBytesList) {ba : ByteArray}
    (h : ba ∈ aggrCanonicalTreePreimages xs) : ba.size ≤ 1024 * 2 ^ 64 := by
  rcases canonicalTreePreimages_size xs h with hs | hs <;> omega

/-- `aggrLinkedEntryPreimage` has exact size `210`. -/
theorem linkedEntryPreimage_size (vkDigest : DigestBytes) (entryIdx codec : U64Bytes)
    (targetConst certConst evalType spec binding : DigestBytes) :
    (AggregateSpec.aggrLinkedEntryPreimage vkDigest entryIdx codec targetConst certConst
      evalType spec binding).size = 210 := rfl

/-- `aggrAssertSameContextBase a b = 1` enforces equality of `spec`, `binding`, and `validator`. -/
theorem sameContextBase_eq {a b : CheckEnvCtx} (h : aggrAssertSameContextBase a b = 1) :
    a.spec = b.spec ∧ a.binding = b.binding ∧ a.validator = b.validator := by
  unfold aggrAssertSameContextBase at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨(CompressWrapSpec.digestBytesEq_eq_one_iff _ _).mp hc.1.1,
      (CompressWrapSpec.digestBytesEq_eq_one_iff _ _).mp hc.1.2, hc.2⟩
  · cases h

/-- Normalize optional-tree witness bytes to `[]` when `opt = .none`. -/
def normOptTreeBytes (opt : OptAddr) (bs : List UInt8) : List UInt8 :=
  match opt with
  | .none => []
  | .some _ => bs

/-- Normalize axiom-merge witness byte triples to `([], [], [])` whenever `aggrAssertAxiomsMerge`
takes its short-circuit branch (`left = .none`, `right = .none`, or equal roots). -/
def normAxiomMergeBytes (l r : OptAddr) (tl tr to_ : List UInt8) :
    List UInt8 × List UInt8 × List UInt8 :=
  match l, r with
  | .some la, .some ra =>
    if digestBytesEq la ra == 1 then ([], [], []) else (tl, tr, to_)
  | _, _ => ([], [], [])

/-- Normalize linked-merge witness byte pairs to `([], [])` whenever `aggrAssertLinkedMerge`
takes its short-circuit branch (`prev = .none` or `prev = .some (aggrLeafHash e)`). -/
def normLinkedMergeBytes (prev : OptAddr) (e : DigestBytes) (pl ol : List UInt8) :
    List UInt8 × List UInt8 :=
  match prev with
  | .none => ([], [])
  | .some pr =>
    if digestBytesEq pr (aggrLeafHash e) == 1 then ([], []) else (pl, ol)

theorem checkOptionalTree_normOptTreeBytes {opt : OptAddr} {bs : List UInt8}
    {L : DigestBytesList} (h : aggrCheckOptionalTree opt (ofBytes bs) = ⟨1, L, .nil⟩) :
    aggrCheckOptionalTree opt (ofBytes (normOptTreeBytes opt bs)) = ⟨1, L, .nil⟩ := by
  cases opt with
  | none => simpa [aggrCheckOptionalTree, normOptTreeBytes] using h
  | some _ => exact h

theorem assertAxiomsMerge_norm {l r o : OptAddr} {tl tr to_ : List UInt8}
    (h : aggrAssertAxiomsMerge l r o (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) :
    let n := normAxiomMergeBytes l r tl tr to_
    aggrAssertAxiomsMerge l r o (ofBytes n.1) (ofBytes n.2.1) (ofBytes n.2.2) = 1 := by
  cases l with
  | none => simpa [aggrAssertAxiomsMerge, normAxiomMergeBytes] using h
  | some la =>
    cases r with
    | none => simpa [aggrAssertAxiomsMerge, normAxiomMergeBytes] using h
    | some ra =>
      dsimp only [normAxiomMergeBytes]
      by_cases heq : digestBytesEq la ra = 1
      · simp only [heq, beq_self_eq_true, ↓reduceIte] at h ⊢
        simpa [aggrAssertAxiomsMerge, heq] using h
      · have hf : (digestBytesEq la ra == 1) = false := beq_false_of_ne heq
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact h

theorem assertLinkedMerge_norm {prev out : OptAddr} {e : DigestBytes} {pl ol : List UInt8}
    (h : aggrAssertLinkedMerge prev (.some e) out (ofBytes pl) (ofBytes ol) = 1) :
    let n := normLinkedMergeBytes prev e pl ol
    aggrAssertLinkedMerge prev (.some e) out (ofBytes n.1) (ofBytes n.2) = 1 := by
  cases out with
  | none => cases prev <;> simp [aggrAssertLinkedMerge] at h
  | some outRoot =>
    cases prev with
    | none => simpa [aggrAssertLinkedMerge, normLinkedMergeBytes] using h
    | some pr =>
      dsimp only [normLinkedMergeBytes]
      by_cases heq : digestBytesEq pr (aggrLeafHash e) = 1
      · simp only [heq, beq_self_eq_true, ↓reduceIte]
        simpa [aggrAssertLinkedMerge, heq] using h
      · have hf : (digestBytesEq pr (aggrLeafHash e) == 1) = false := beq_false_of_ne heq
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        exact h

/-- Preimages hashed across the three canonical-tree arguments of `aggrAssertAxiomsMerge`. -/
def axiomMergePreimages (tl tr to_ : List UInt8) : List ByteArray :=
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tl)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes tr)) ++
  aggrCanonicalTreePreimages (aggrTreeBytesLeaves (ofBytes to_))

theorem axiomMergePreimages_size {tl tr to_ : List UInt8} {ba : ByteArray}
    (h : ba ∈ axiomMergePreimages tl tr to_) : ba.size = 33 ∨ ba.size = 65 := by
  simp only [axiomMergePreimages, List.mem_append] at h
  rcases h with (h | h) | h <;> exact canonicalTreePreimages_size _ h

theorem axiomMergePreimages_empty : axiomMergePreimages [] [] [] = [] := rfl

/-! ## Witness-local Merkle decoder conditions -/

/-- Canonical-tree faithfulness hypothesis matching `AggrTreeCommitments.addrSet_canonical`. -/
def CanonicalAddrSetSound (preTbl : List ByteArray)
    (S : DigestBytes → (_root_.Address → Prop)) : Prop :=
  ∀ {r bs}, (aggrCheckCanonicalTree r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages (aggrCheckCanonicalTree r bs).val) preTbl →
    ∀ x, S r x ↔ ∃ d, AggregateSpec.digestBytesListMem d (aggrCheckCanonicalTree r bs).val ∧
      digestBytesToAddress d = x

/-- Structural node-hash soundness hypothesis matching `AggrTreeCommitments.addrSet_nodeHash`. -/
def NodeHashAddrSetSound (preTbl : List ByteArray)
    (S : DigestBytes → (_root_.Address → Prop)) : Prop :=
  ∀ {l r x}, aggrNodePreimage l r ∈ preTbl → (S (aggrNodeHash l r) x ↔ S l x ∨ S r x)

/-- Merkle inclusion-path soundness hypothesis matching `AggrTreeCommitments.addrSet_merklePath`. -/
def MerklePathAddrSetSound (preTbl : List ByteArray)
    (S : DigestBytes → (_root_.Address → Prop)) : Prop :=
  ∀ {r d}, aggrLeafPreimage d ∈ preTbl →
    AggrMerklePathToOn preTbl r (aggrLeafHash d) → S r (digestBytesToAddress d)

/-- Any `AggrTreeCommitments preTbl dec` supplies all three decoder soundness predicates. -/
theorem addrSetSound_of_commitments {preTbl : List ByteArray}
    {dec : AggregateSpec.AggrTreeDecoders} (com : AggrTreeCommitments preTbl dec) :
    CanonicalAddrSetSound preTbl dec.addrSet ∧
    NodeHashAddrSetSound preTbl dec.addrSet ∧
    MerklePathAddrSetSound preTbl dec.addrSet :=
  ⟨com.addrSet_canonical, com.addrSet_nodeHash, com.addrSet_merklePath⟩

/-- Under `Blake3BindingOn preTbl`, `canonicalAddrSetOn preTbl` satisfies all three decoder
soundness predicates. -/
theorem canonicalAddrSetOn_sound {preTbl : List ByteArray} (hB : Blake3BindingOn preTbl) :
    CanonicalAddrSetSound preTbl (canonicalAddrSetOn preTbl) ∧
    NodeHashAddrSetSound preTbl (canonicalAddrSetOn preTbl) ∧
    MerklePathAddrSetSound preTbl (canonicalAddrSetOn preTbl) :=
  addrSetSound_of_commitments (canonicalAggrDecodersOn_commitments hB)

/-- Wrapper around `Refine.Aggregation.axiomsMerge_sound` taking `axiomMergePreimages`. -/
theorem axiomsMerge_sound_of_preimages {preTbl : List ByteArray}
    {S : DigestBytes → (_root_.Address → Prop)} (hCan : CanonicalAddrSetSound preTbl S)
    {l r o : OptAddr} {tl tr to_ : List UInt8}
    (hsub : PreimagesIn (axiomMergePreimages tl tr to_) preTbl)
    (hok : aggrAssertAxiomsMerge l r o (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) :
    _root_.Aggr.AxiomMergeRel (optAddrSet S l) (optAddrSet S r) (optAddrSet S o) :=
  axiomsMerge_sound hCan
    (preimagesIn_append_left (preimagesIn_append_left hsub))
    (preimagesIn_append_right (preimagesIn_append_left hsub))
    (preimagesIn_append_right hsub)
    hok

/-! ## Section 2: Packing `PairFlatRel` and `PairStructuralRel` into pair witnesses -/

/-- Pack `FixedShapesSpec.PairFlatRel l r o` into parsed validity and a valid
`Refine.Aggregation.FlatPairWitness` (with unused optional-tree and short-circuited axiom-merge
bytes normalized to `[]`). -/
theorem pairFlatRel_witness {l r o : List UInt8} (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO := by
  obtain ⟨okL, okR, okO, sbLR, sbLO, ⟨tl, tr, to_, hax⟩,
    tLS, tRS, tLA, tRA, tOS, tOA, SL, SR, AL, AR, SO, AO,
    hLS, hRS, hLA, hRA, hOS, hOA, hdL, hdR, hdu, hdf⟩ := h
  set pL := aggrParseCheckEnv (ofBytes l)
  set pR := aggrParseCheckEnv (ofBytes r)
  set pO := aggrParseCheckEnv (ofBytes o)
  set nAx := normAxiomMergeBytes pL.ctx.axioms pR.ctx.axioms tl tr to_
  refine ⟨okL, okR, okO,
    { leftAxBytes := nAx.1
      rightAxBytes := nAx.2.1
      outAxBytes := nAx.2.2
      leftSubjBytes := tLS
      rightSubjBytes := tRS
      leftAsmBytes := normOptTreeBytes pL.assumptions tLA
      rightAsmBytes := normOptTreeBytes pR.assumptions tRA
      outSubjBytes := tOS
      outAsmBytes := normOptTreeBytes pO.assumptions tOA
      leftSubjects := SL.toL
      rightSubjects := SR.toL
      leftAssumptions := AL.toL
      rightAssumptions := AR.toL
      outSubjects := SO.toL
      outAssumptions := AO.toL }, ?_⟩
  exact
    { sameBaseLR := sbLR
      sameBaseLO := sbLO
      axiomsMerge := assertAxiomsMerge_norm hax
      leftSubj := by simpa [ofL_toL] using hLS
      rightSubj := by simpa [ofL_toL] using hRS
      leftAsm := by simpa [ofL_toL] using checkOptionalTree_normOptTreeBytes hLA
      rightAsm := by simpa [ofL_toL] using checkOptionalTree_normOptTreeBytes hRA
      outSubj := by simpa [ofL_toL] using hOS
      outAsm := by simpa [ofL_toL] using checkOptionalTree_normOptTreeBytes hOA
      disjointL := by simpa [ofL_toL] using hdL
      disjointR := by simpa [ofL_toL] using hdR
      disjointUnion := by simpa [ofL_toL] using hdu
      diff := by simpa [ofL_toL] using hdf }

/-- Unpack parsed validity and a valid `FlatPairWitness` back to `FixedShapesSpec.PairFlatRel`. -/
theorem pairFlatRel_of_witness {l r o : List UInt8}
    (okL : (aggrParseCheckEnv (ofBytes l)).ok = 1)
    (okR : (aggrParseCheckEnv (ofBytes r)).ok = 1)
    (okO : (aggrParseCheckEnv (ofBytes o)).ok = 1)
    {w : FlatPairWitness}
    (hv : w.Valid (aggrParseCheckEnv (ofBytes l))
      (aggrParseCheckEnv (ofBytes r)) (aggrParseCheckEnv (ofBytes o))) :
    FixedShapesSpec.PairFlatRel l r o :=
  ⟨okL, okR, okO, hv.sameBaseLR, hv.sameBaseLO,
    ⟨w.leftAxBytes, w.rightAxBytes, w.outAxBytes, hv.axiomsMerge⟩,
    w.leftSubjBytes, w.rightSubjBytes, w.leftAsmBytes, w.rightAsmBytes,
    w.outSubjBytes, w.outAsmBytes,
    ofL w.leftSubjects, ofL w.rightSubjects, ofL w.leftAssumptions, ofL w.rightAssumptions,
    ofL w.outSubjects, ofL w.outAssumptions,
    hv.leftSubj, hv.rightSubj, hv.leftAsm, hv.rightAsm, hv.outSubj, hv.outAsm,
    hv.disjointL, hv.disjointR, hv.disjointUnion, hv.diff⟩

/-- Exact equivalence between `FixedShapesSpec.PairFlatRel` and parsed validity plus a valid
`Refine.Aggregation.FlatPairWitness`. -/
theorem pairFlatRel_iff_witness {l r o : List UInt8} :
    FixedShapesSpec.PairFlatRel l r o ↔
      let pL := aggrParseCheckEnv (ofBytes l)
      let pR := aggrParseCheckEnv (ofBytes r)
      let pO := aggrParseCheckEnv (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      ∃ w : FlatPairWitness, w.Valid pL pR pO :=
  ⟨pairFlatRel_witness, fun ⟨okL, okR, okO, _, hv⟩ => pairFlatRel_of_witness okL okR okO hv⟩

/-- Pack `FixedShapesSpec.PairStructuralRel l r o` into parsed validity and a valid
`Refine.Aggregation.StructuralPairWitness` (with unused optional-tree and short-circuited
axiom-merge bytes normalized to `[]`). -/
theorem pairStructuralRel_witness {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO := by
  obtain ⟨okL, okR, okO, sbLR, sbLO, ⟨tl, tr, to_, hax⟩,
    hne, hout, tLA, tRA, tOA, AL, AR, AO, paths, hLA, hRA, hOA, hsd⟩ := h
  set pL := aggrParseCheckEnv (ofBytes l)
  set pR := aggrParseCheckEnv (ofBytes r)
  set pO := aggrParseCheckEnv (ofBytes o)
  set nAx := normAxiomMergeBytes pL.ctx.axioms pR.ctx.axioms tl tr to_
  refine ⟨okL, okR, okO,
    { leftAxBytes := nAx.1
      rightAxBytes := nAx.2.1
      outAxBytes := nAx.2.2
      leftAsmBytes := normOptTreeBytes pL.assumptions tLA
      rightAsmBytes := normOptTreeBytes pR.assumptions tRA
      outAsmBytes := normOptTreeBytes pO.assumptions tOA
      leftAssumptions := AL.toL
      rightAssumptions := AR.toL
      outAssumptions := AO.toL
      paths := paths }, ?_⟩
  exact
    { sameBaseLR := sbLR
      sameBaseLO := sbLO
      axiomsMerge := assertAxiomsMerge_norm hax
      rootsNe := hne
      outRootEq := hout
      leftAsm := by simpa [ofL_toL] using checkOptionalTree_normOptTreeBytes hLA
      rightAsm := by simpa [ofL_toL] using checkOptionalTree_normOptTreeBytes hRA
      outAsm := by simpa [ofL_toL] using checkOptionalTree_normOptTreeBytes hOA
      diff := by simpa [ofL_toL] using hsd }

/-- Unpack parsed validity and a valid `StructuralPairWitness` back to
`FixedShapesSpec.PairStructuralRel`. -/
theorem pairStructuralRel_of_witness {l r o : List UInt8}
    (okL : (aggrParseCheckEnv (ofBytes l)).ok = 1)
    (okR : (aggrParseCheckEnv (ofBytes r)).ok = 1)
    (okO : (aggrParseCheckEnv (ofBytes o)).ok = 1)
    {w : StructuralPairWitness}
    (hv : w.Valid (aggrParseCheckEnv (ofBytes l))
      (aggrParseCheckEnv (ofBytes r)) (aggrParseCheckEnv (ofBytes o))) :
    FixedShapesSpec.PairStructuralRel l r o :=
  ⟨okL, okR, okO, hv.sameBaseLR, hv.sameBaseLO,
    ⟨w.leftAxBytes, w.rightAxBytes, w.outAxBytes, hv.axiomsMerge⟩,
    hv.rootsNe, hv.outRootEq,
    w.leftAsmBytes, w.rightAsmBytes, w.outAsmBytes,
    ofL w.leftAssumptions, ofL w.rightAssumptions, ofL w.outAssumptions, w.paths,
    hv.leftAsm, hv.rightAsm, hv.outAsm, hv.diff⟩

/-- Exact equivalence between `FixedShapesSpec.PairStructuralRel` and parsed validity plus a valid
`Refine.Aggregation.StructuralPairWitness`. -/
theorem pairStructuralRel_iff_witness {l r o : List UInt8} :
    FixedShapesSpec.PairStructuralRel l r o ↔
      let pL := aggrParseCheckEnv (ofBytes l)
      let pR := aggrParseCheckEnv (ofBytes r)
      let pO := aggrParseCheckEnv (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      ∃ w : StructuralPairWitness, w.Valid pL pR pO :=
  ⟨pairStructuralRel_witness, fun ⟨okL, okR, okO, _, hv⟩ => pairStructuralRel_of_witness okL okR okO hv⟩

/-- Context-base equality and validator domain `{3, 4, 5}` from `PairFlatRel`. -/
theorem pairFlatRel_contextBase {l r o : List UInt8} (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 4 ∨ pL.ctx.validator = 5) ∧
    pL.ctx.spec = pR.ctx.spec ∧ pL.ctx.binding = pR.ctx.binding ∧ pL.ctx.validator = pR.ctx.validator ∧
    pL.ctx.spec = pO.ctx.spec ∧ pL.ctx.binding = pO.ctx.binding ∧ pL.ctx.validator = pO.ctx.validator := by
  obtain ⟨okL, _, _, sbLR, sbLO, -⟩ := h
  obtain ⟨s1, b1, v1⟩ := sameContextBase_eq sbLR
  obtain ⟨s2, b2, v2⟩ := sameContextBase_eq sbLO
  exact ⟨FixedBindingPrim.aggrParseCheckEnv_validator_mem okL, s1, b1, v1, s2, b2, v2⟩

/-- Context-base equality and validator domain `{3, 4, 5}` from `PairStructuralRel`. -/
theorem pairStructuralRel_contextBase {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 4 ∨ pL.ctx.validator = 5) ∧
    pL.ctx.spec = pR.ctx.spec ∧ pL.ctx.binding = pR.ctx.binding ∧ pL.ctx.validator = pR.ctx.validator ∧
    pL.ctx.spec = pO.ctx.spec ∧ pL.ctx.binding = pO.ctx.binding ∧ pL.ctx.validator = pO.ctx.validator := by
  obtain ⟨okL, _, _, sbLR, sbLO, -⟩ := h
  obtain ⟨s1, b1, v1⟩ := sameContextBase_eq sbLR
  obtain ⟨s2, b2, v2⟩ := sameContextBase_eq sbLO
  exact ⟨FixedBindingPrim.aggrParseCheckEnv_validator_mem okL, s1, b1, v1, s2, b2, v2⟩

/-! ## Section 3: Address-level `JoinRel`, `StructuralJoinRel`, and `AxiomMergeRel` -/

/-- Pure `DigestBytes`-level `Aggr.JoinRel`, tree bounds, and disjointness from `PairFlatRel`
(zero collision assumptions). -/
theorem pairFlatRel_digestJoinRel {l r o : List UInt8} (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO ∧
      CanTreeBound pL.root w.leftSubjects ∧
      CanTreeBound pR.root w.rightSubjects ∧
      CanTreeBound pO.root w.outSubjects ∧
      OptTreeBound pL.assumptions w.leftAssumptions ∧
      OptTreeBound pR.assumptions w.rightAssumptions ∧
      OptTreeBound pO.assumptions w.outAssumptions ∧
      (∀ x ∈ w.leftSubjects, x ∉ w.leftAssumptions) ∧
      (∀ x ∈ w.rightSubjects, x ∉ w.rightAssumptions) ∧
      (∀ x ∈ w.leftSubjects, x ∉ w.rightSubjects) ∧
      _root_.Aggr.JoinRel (· ∈ w.leftSubjects) (· ∈ w.leftAssumptions)
        (· ∈ w.rightSubjects) (· ∈ w.rightAssumptions)
        (· ∈ w.outSubjects) (· ∈ w.outAssumptions) := by
  obtain ⟨okL, okR, okO, w, hv⟩ := pairFlatRel_witness h
  exact ⟨okL, okR, okO, w, hv, hv.digestJoinRel⟩

/-- Address-level `_root_.Aggr.JoinRel` and `_root_.Aggr.AxiomMergeRel` from `PairFlatRel`,
recovering a valid `FlatPairWitness` whose 33/65-byte preimages discharge the join on any
enclosing preimage table `preTbl` and canonical-tree-sound decoder `S`. -/
theorem pairFlatRel_addrJoinRel {l r o : List UInt8} (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages, ba.size = 33 ∨ ba.size = 65) ∧
      ∀ {preTbl : List ByteArray} {S : DigestBytes → (_root_.Address → Prop)},
        PreimagesIn w.preimages preTbl →
        CanonicalAddrSetSound preTbl S →
        _root_.Aggr.JoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv⟩ := pairFlatRel_witness h
  exact ⟨okL, okR, okO, w, hv, fun _ hba => w.preimages_size hba,
    fun hsub hCan => hv.addrJoinRel hCan hsub⟩

/-- Canonical `canonicalAddrSetOn preTbl` specialization of `pairFlatRel_addrJoinRel` driven
directly by `Blake3BindingOn preTbl`. -/
theorem pairFlatRel_canonical_addrJoinRel {l r o : List UInt8}
    (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO ∧
      ∀ {preTbl : List ByteArray},
        PreimagesIn w.preimages preTbl →
        Blake3BindingOn preTbl →
        let S := canonicalAddrSetOn preTbl
        _root_.Aggr.JoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv, _, hrel⟩ := pairFlatRel_addrJoinRel h
  exact ⟨okL, okR, okO, w, hv, fun hsub hB => hrel hsub (canonicalAddrSetOn_sound hB).1⟩

/-- Pure `DigestBytes`-level discharge and optional-tree bounds from `PairStructuralRel`
(zero collision assumptions). -/
theorem pairStructuralRel_digestDischarge {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO ∧
      OptTreeBound pL.assumptions w.leftAssumptions ∧
      OptTreeBound pR.assumptions w.rightAssumptions ∧
      OptTreeBound pO.assumptions w.outAssumptions ∧
      pL.root ≠ pR.root ∧
      pO.root = aggrNodeHash pL.root pR.root ∧
      (∀ x ∈ w.leftAssumptions, x ∈ w.outAssumptions) ∧
      (∀ x ∈ w.rightAssumptions, x ∉ w.outAssumptions →
        AggregateSpec.AggrMerklePathTo pL.root (aggrLeafHash x) ∧
        aggrLeafPreimage x ∈ AggregateSpec.aggrPathTablePreimages w.paths ∧
        AggrMerklePathToOn (AggregateSpec.aggrPathTablePreimages w.paths)
          pL.root (aggrLeafHash x)) ∧
      (∀ x ∈ w.outAssumptions, x ∈ w.leftAssumptions ∨ x ∈ w.rightAssumptions) := by
  obtain ⟨okL, okR, okO, w, hv⟩ := pairStructuralRel_witness h
  exact ⟨okL, okR, okO, w, hv, hv.digestDischarge⟩

/-- Address-level `_root_.Aggr.StructuralJoinRel` and `_root_.Aggr.AxiomMergeRel` from
`PairStructuralRel`, recovering a valid `StructuralPairWitness` whose 33/65-byte preimages
discharge the structural join on any enclosing preimage table `preTbl` and sound decoder `S`. -/
theorem pairStructuralRel_addrStructuralJoinRel {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages pL pR, ba.size = 33 ∨ ba.size = 65) ∧
      ∀ {preTbl : List ByteArray} {S : DigestBytes → (_root_.Address → Prop)},
        PreimagesIn (w.preimages pL pR) preTbl →
        CanonicalAddrSetSound preTbl S →
        NodeHashAddrSetSound preTbl S →
        MerklePathAddrSetSound preTbl S →
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv⟩ := pairStructuralRel_witness h
  exact ⟨okL, okR, okO, w, hv, fun _ hba => w.preimages_size _ _ hba,
    fun hsub hCan hNode hPath => hv.addrStructuralJoinRel hCan hNode hPath hsub⟩

/-- Canonical `canonicalAddrSetOn preTbl` specialization of
`pairStructuralRel_addrStructuralJoinRel` driven directly by `Blake3BindingOn preTbl`. -/
theorem pairStructuralRel_canonical_addrStructuralJoinRel {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO ∧
      ∀ {preTbl : List ByteArray},
        PreimagesIn (w.preimages pL pR) preTbl →
        Blake3BindingOn preTbl →
        let S := canonicalAddrSetOn preTbl
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv, _, hrel⟩ := pairStructuralRel_addrStructuralJoinRel h
  exact ⟨okL, okR, okO, w, hv, fun hsub hB =>
    let hs := canonicalAddrSetOn_sound hB
    hrel hsub hs.1 hs.2.1 hs.2.2⟩

/-- Lift `FixedShapesSpec.PairFlatSpec` directly to child witnesses, a valid `FlatPairWitness`,
and address-level `_root_.Aggr.JoinRel` + `_root_.Aggr.AxiomMergeRel`. -/
theorem pairFlatSpec_addrJoinRel {kb : ByteArray} {ap : AllowedParams} {ad od : Digest32Words}
    {left right : Bool} (h : FixedShapesSpec.PairFlatSpec kb ap ad od left right) :
    ∃ (l r o : List UInt8) (w : FlatPairWitness),
      od = keyDigest o ∧
      Child kb ap ad left (keyDigest l) ∧
      Child kb ap ad right (keyDigest r) ∧
      let pL := aggrParseCheckEnv (ofBytes l)
      let pR := aggrParseCheckEnv (ofBytes r)
      let pO := aggrParseCheckEnv (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages, ba.size = 33 ∨ ba.size = 65) ∧
      ∀ {preTbl : List ByteArray} {S : DigestBytes → (_root_.Address → Prop)},
        PreimagesIn w.preimages preTbl →
        CanonicalAddrSetSound preTbl S →
        _root_.Aggr.JoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨l, r, o, ho, hl, hr, hrel⟩ := h
  obtain ⟨okL, okR, okO, w, hv, hsz, hj⟩ := pairFlatRel_addrJoinRel hrel
  exact ⟨l, r, o, w, ho, hl, hr, okL, okR, okO, hv, hsz, hj⟩

/-- Lift `FixedShapesSpec.PairStructuralSpec` directly to child witnesses, a valid
`StructuralPairWitness`, and address-level `_root_.Aggr.StructuralJoinRel` +
`_root_.Aggr.AxiomMergeRel`. -/
theorem pairStructuralSpec_addrStructuralJoinRel {kb : ByteArray} {ap : AllowedParams}
    {ad od : Digest32Words} {left right : Bool}
    (h : FixedShapesSpec.PairStructuralSpec kb ap ad od left right) :
    ∃ (l r o : List UInt8) (w : StructuralPairWitness),
      od = keyDigest o ∧
      Child kb ap ad left (keyDigest l) ∧
      Child kb ap ad right (keyDigest r) ∧
      let pL := aggrParseCheckEnv (ofBytes l)
      let pR := aggrParseCheckEnv (ofBytes r)
      let pO := aggrParseCheckEnv (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages pL pR, ba.size = 33 ∨ ba.size = 65) ∧
      ∀ {preTbl : List ByteArray} {S : DigestBytes → (_root_.Address → Prop)},
        PreimagesIn (w.preimages pL pR) preTbl →
        CanonicalAddrSetSound preTbl S →
        NodeHashAddrSetSound preTbl S →
        MerklePathAddrSetSound preTbl S →
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨l, r, o, ho, hl, hr, hrel⟩ := h
  obtain ⟨okL, okR, okO, w, hv, hsz, hj⟩ := pairStructuralRel_addrStructuralJoinRel hrel
  exact ⟨l, r, o, w, ho, hl, hr, okL, okR, okO, hv, hsz, hj⟩

/-- Left-child recursiveness bit for pair shapes `2–9` (`false` = IxVM leaf, `true` = recursive). -/
def pairLeftKind : Nat → Bool
  | 4 | 5 | 8 | 9 => true
  | _ => false

/-- Right-child recursiveness bit for pair shapes `2–9` (`false` = IxVM leaf, `true` = recursive). -/
def pairRightKind : Nat → Bool
  | 3 | 5 | 7 | 9 => true
  | _ => false

/-- Lift `FixedShapesSpec.ShapeSpec` on flat-pair shapes `2–5` directly to `FlatPairWitness` and
address-level `_root_.Aggr.JoinRel` + `_root_.Aggr.AxiomMergeRel`. -/
theorem shapeSpec_pairFlat_addrJoinRel {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad od : Digest32Words} {shape : Nat}
    (hsh : 2 ≤ shape ∧ shape ≤ 5)
    (h : FixedShapesSpec.ShapeSpec kb ixvmTbl ap ad od shape) :
    ∃ (l r o : List UInt8) (w : FlatPairWitness),
      od = keyDigest o ∧
      Child kb ap ad (pairLeftKind shape) (keyDigest l) ∧
      Child kb ap ad (pairRightKind shape) (keyDigest r) ∧
      let pL := aggrParseCheckEnv (ofBytes l)
      let pR := aggrParseCheckEnv (ofBytes r)
      let pO := aggrParseCheckEnv (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages, ba.size = 33 ∨ ba.size = 65) ∧
      ∀ {preTbl : List ByteArray} {S : DigestBytes → (_root_.Address → Prop)},
        PreimagesIn w.preimages preTbl →
        CanonicalAddrSetSound preTbl S →
        _root_.Aggr.JoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨hlo, hhi⟩ := hsh
  interval_cases shape <;> exact pairFlatSpec_addrJoinRel h

/-- Lift `FixedShapesSpec.ShapeSpec` on structural-pair shapes `6–9` directly to
`StructuralPairWitness` and address-level `_root_.Aggr.StructuralJoinRel` +
`_root_.Aggr.AxiomMergeRel`. -/
theorem shapeSpec_pairStructural_addrStructuralJoinRel {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams} {ad od : Digest32Words} {shape : Nat}
    (hsh : 6 ≤ shape ∧ shape ≤ 9)
    (h : FixedShapesSpec.ShapeSpec kb ixvmTbl ap ad od shape) :
    ∃ (l r o : List UInt8) (w : StructuralPairWitness),
      od = keyDigest o ∧
      Child kb ap ad (pairLeftKind shape) (keyDigest l) ∧
      Child kb ap ad (pairRightKind shape) (keyDigest r) ∧
      let pL := aggrParseCheckEnv (ofBytes l)
      let pR := aggrParseCheckEnv (ofBytes r)
      let pO := aggrParseCheckEnv (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages pL pR, ba.size = 33 ∨ ba.size = 65) ∧
      ∀ {preTbl : List ByteArray} {S : DigestBytes → (_root_.Address → Prop)},
        PreimagesIn (w.preimages pL pR) preTbl →
        CanonicalAddrSetSound preTbl S →
        NodeHashAddrSetSound preTbl S →
        MerklePathAddrSetSound preTbl S →
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨hlo, hhi⟩ := hsh
  interval_cases shape <;> exact pairStructuralSpec_addrStructuralJoinRel h

/-- Convenience corollary yielding `Blake3BindingOn w.preimages` directly for a single flat pair
once its preimages lie in a collision-free `hashed` list with no zero Merkle digest. -/
theorem flatPair_blake3BindingOn {w : FlatPairWitness} {hashed : List ByteList}
    (hsub : preimagesToByteLists w.preimages ⊆ hashed)
    (nc : ¬ Collision hashed)
    (hnoZero : NoZeroMerkleOn w.preimages) :
    Blake3BindingOn w.preimages :=
  blake3BindingOn_of_noCollision hsub nc
    (fun _ hba => by rcases w.preimages_size hba with h | h <;> omega) hnoZero

/-- Convenience corollary yielding `Blake3BindingOn (w.preimages pL pR)` directly for a single
structural pair once its preimages lie in a collision-free `hashed` list with no zero Merkle digest. -/
theorem structuralPair_blake3BindingOn {pL pR : ParseCheckEnvOut} {w : StructuralPairWitness}
    {hashed : List ByteList}
    (hsub : preimagesToByteLists (w.preimages pL pR) ⊆ hashed)
    (nc : ¬ Collision hashed)
    (hnoZero : NoZeroMerkleOn (w.preimages pL pR)) :
    Blake3BindingOn (w.preimages pL pR) :=
  blake3BindingOn_of_noCollision hsub nc
    (fun _ hba => by rcases w.preimages_size pL pR hba with h | h <;> omega) hnoZero

/-- Directly obtain `JoinRel` and `AxiomMergeRel` on `w.preimages` from `PairFlatRel` without
naming an external decoder `S`, under `¬ Collision hashed` and `NoZeroMerkleOn`. -/
theorem pairFlatRel_addrJoinRel_of_noCollision {l r o : List UInt8}
    (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO ∧
      ∀ {hashed : List ByteList},
        preimagesToByteLists w.preimages ⊆ hashed →
        ¬ Collision hashed →
        NoZeroMerkleOn w.preimages →
        let S := canonicalAddrSetOn w.preimages
        _root_.Aggr.JoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv, hrel⟩ := pairFlatRel_canonical_addrJoinRel h
  exact ⟨okL, okR, okO, w, hv, fun hsub nc hz =>
    hrel (preimagesIn_refl _) (flatPair_blake3BindingOn hsub nc hz)⟩

/-- Directly obtain `StructuralJoinRel` and `AxiomMergeRel` on `w.preimages pL pR` from
`PairStructuralRel` without naming an external decoder `S`, under `¬ Collision hashed` and
`NoZeroMerkleOn`. -/
theorem pairStructuralRel_addrStructuralJoinRel_of_noCollision {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO ∧
      ∀ {hashed : List ByteList},
        preimagesToByteLists (w.preimages pL pR) ⊆ hashed →
        ¬ Collision hashed →
        NoZeroMerkleOn (w.preimages pL pR) →
        let S := canonicalAddrSetOn (w.preimages pL pR)
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddrSet S pL.assumptions)
          (S pR.root) (optAddrSet S pR.assumptions)
          (S pO.root) (optAddrSet S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddrSet S pL.ctx.axioms)
          (optAddrSet S pR.ctx.axioms) (optAddrSet S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv, hrel⟩ := pairStructuralRel_canonical_addrStructuralJoinRel h
  exact ⟨okL, okR, okO, w, hv, fun hsub nc hz =>
    hrel (preimagesIn_refl _) (structuralPair_blake3BindingOn hsub nc hz)⟩

end Refine.Aggr.FixedPairRel
