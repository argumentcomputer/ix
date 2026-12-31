import IxCCAiur.Compression.Refine.Aggr.FixedShapesSpec
import IxCCAiur.Compression.Refine.Aggr.ShapesStructuralDiff
import IxCCAiur.Compression.AggregateSpec
import Ix.Aggr.TreeOrder

/-! # 64-byte `B2M16` pair-shape witness conversion, collision bridges, canonical decoders, and semantic join relations

Connects the heap-free fixed-key 64-byte `B2M16` pair specifications in
`Refine.Aggr.FixedShapesSpec` (`PairFlatRel`, `PairStructuralRel`, `PairFlatSpec`,
`PairStructuralSpec`, and `ShapeSpec` for shapes `2–9`) to the witness and address-level
join-relation theorems in `Refine.Aggregation` (`ShapesStructuralDiff`) and `_root_.Aggr`:

* **Preimage & collision bridge:** maps finite `ByteArray` preimage tables to `ByteList`
  lists (`preimagesToByteLists`), lifts `¬ Refine.Range.Collision64 hashed` unconditionally to
  `Address.b2m16Pure` and `b2m16KeyDigest` injectivity, and constructs `B2M16BindingOn` when no
  65/129-byte Merkle preimage in the table hashes to `0^64` (`zeroAddr64`).
* **Witness-local 64-byte canonical decoders:** defines `AggrLeafInOn64`, `AggrTreeDecoders64`,
  `AggrTreeCommitments64`, `AggrTreeWireStmts64`, and the computable `canonicalAggrDecodersOn64`
  with full constructive commitment and wire-statement proofs under `B2M16BindingOn tbl` (with
  zero global hash-injectivity assumptions and zero byte-length caps).
* **Witness packing:** proves `pairFlatRel_iff_witness` and `pairStructuralRel_iff_witness`,
  packing `PairFlatRel` into `Refine.Aggregation.FlatPairWitness` and `PairStructuralRel` into
  `Refine.Aggregation.StructuralPairWitness` while normalizing unused optional-tree and
  short-circuited axiom-merge witness byte streams to `[]`.
* **Semantic joins:** derives `_root_.Aggr.JoinRel` (shapes `2–5`),
  `_root_.Aggr.StructuralJoinRel` (shapes `6–9`), and `_root_.Aggr.AxiomMergeRel` on
  `_root_.Address` both parametrically for any witness-local root decoder and concretely for
  `canonicalAddrSetOn64 preTbl` under `B2M16BindingOn preTbl`, as well as directly from
  `FixedShapesSpec.PairFlatSpec`, `FixedShapesSpec.PairStructuralSpec`, and
  `FixedShapesSpec.ShapeSpec`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 1000000

namespace Refine.Aggr.FixedPairRel

open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Refine.Range (Collision64)
open Refine.Aggr.B2M16
  (Addr64 CheckEnvCtx64 ParseCheckEnvOut64 AllowedParams64 ParseRangeOut64
   zeroAddr64 addr64OfList addr64_toList_inj
   b2m16Addr b2m16BytesToAddr b2m16Prefix32 b2m16Prefix32Bytes b2m16KeyDigest b2m16StmtDigest
   b2m16Addr_eq_b2m16Pure b2m16Prefix32_of_addr_eq b2m16Prefix32Bytes_of_bytesToAddr_eq
   b2m16KeyDigest_ofBytes b2m16BytesToAddr_ofBytes
   readAddr64 readAddr64_ofBytes readOptAddr64 parseCheckEnv64 parseRange64 assertSameContextBase64)
open Refine.Aggr.FixedParent (Child)
open Refine.Aggregation
  (FlatPairWitness StructuralPairWitness CanTreeBound OptTreeBound
   aggrLeafBytes64 aggrNodeBytes64 aggrLeafPreimage64 aggrNodePreimage64
   aggrLeafPreimage64_size aggrNodePreimage64_size
   aggrLeafHash64 aggrNodeHash64 aggrLeafHashes64 aggrPairHashes64 aggrReduceHashes64Fuel
   aggrCanonicalRoot64
   aggrLeafHashesPreimages64 aggrPairHashesPreimages64 aggrReduceHashesPreimages64
   aggrCanonicalTreePreimages64 aggrTreeBytesLeaves64
   aggrCheckCanonicalTree64 aggrCheckCanonicalTree64_sound
   aggrCheckOptionalTree64 aggrAssertAxiomsMerge64 optAddr64Eq
   AggrMerklePathTo64 AggrMerklePathToOn64 aggrPathTablePreimages64
   addr64ToAddress addr64ToAddress_inj optAddr64Set
   axiomsMerge_sound no_address_collision_of_byteList)
open Refine.Aggr.FixedBindingPrim
  (ParseBindingOut64 ParseCatalogOut64 OptBridge64 ParseDynamicLinkOut64
   OptCircuitRef64 ParseEvalAssumptionOut64 ParseEvalAssumedOut64 ParseEvalDischargeOut64
   parseBinding64 parseCatalog64 parseCheck64 parseDynamicLink64
   parseEvalAssumption64 parseEvalAssumed64 parseEvalDischargeOut64
   parseEvalDischargeOut64_isolation parseCheckEnv64_validator_mem
   u64ToBytes aggrLinkedEntryBytes64 aggrLinkedEntryPreimage64 aggrLinkedEntryPreimage64_size
   aggrLinkedEntryAddr64 aggrAssertLinkedMerge64)
open AggregateSpec
  (PreimagesIn checkEnvModeOf extGlToK
   preimagesIn_refl preimagesIn_append_left preimagesIn_append_right)

/-! ## Section 1: Preimage tables, size lemmas, and 64-byte `B2M16` collision bridges -/

/-- Construct a `ByteArray` directly from a `List UInt8` with `(baOf bs).data.toList = bs`
definitionally. -/
def baOf (bs : List UInt8) : ByteArray := ⟨⟨bs⟩⟩

@[simp] theorem baOf_data_toList (bs : List UInt8) : (baOf bs).data.toList = bs := rfl

/-- Convert a finite `ByteArray` preimage table into the `ByteList` representation tracked by
`Refine.Range.Collision64`. -/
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
    CompressWrapSpec.byteListToByteArray (ofBytes bs) = baOf bs := by
  unfold CompressWrapSpec.byteListToByteArray baOf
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

/-- `b2m16KeyDigest` unfolds directly to `packDigest (b2m16Prefix32 bs)`. -/
theorem b2m16KeyDigest_eq_packDigest (bs : List UInt8) :
    b2m16KeyDigest bs = packDigest (b2m16Prefix32 bs) := rfl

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

/-- `addr64ToAddress (b2m16Addr ba.data.toList)` agrees unconditionally with
`_root_.Address.b2m16Pure ba`. -/
theorem addr64ToAddress_b2m16Addr (ba : ByteArray) :
    addr64ToAddress (b2m16Addr ba.data.toList) = _root_.Address.b2m16Pure ba := by
  have h := b2m16Addr_eq_b2m16Pure ba
  unfold addr64ToAddress
  cases hp : _root_.Address.b2m16Pure ba with
  | mk arr =>
    cases arr with
    | mk data =>
      rw [hp] at h
      have harr : (b2m16Addr ba.data.toList).toArray = data :=
        Array.ext' (by simpa [Vector.toList] using h)
      rw [harr]

/-- Without a `Refine.Range.Collision64` on `hashed`, any two byte arrays in `preTbl` whose
`ofBytes` encodings appear in `hashed` are equal whenever their `Address.b2m16Pure` digests
agree (unconditional on byte length). -/
theorem no_address_collision_of_noCollision64 {preTbl : List ByteArray} {hashed : List ByteList}
    (hsub : preimagesToByteLists preTbl ⊆ hashed)
    (nc : ¬ Collision64 hashed)
    {a b : ByteArray} (ha : a ∈ preTbl) (hb : b ∈ preTbl)
    (heq : _root_.Address.b2m16Pure a = _root_.Address.b2m16Pure b) : a = b :=
  Refine.Aggregation.no_address_collision_of_noCollision64 hsub nc ha hb heq

/-- Without a `Refine.Range.Collision64` on `hashed`, `Address.b2m16Pure` is injective on all
65/129-byte entries of `FlatPairWitness.preimages` once included in `hashed`. -/
theorem flatPair_preimages_no_address_collision {w : FlatPairWitness} {hashed : List ByteList}
    (hsub : preimagesToByteLists w.preimages ⊆ hashed)
    (nc : ¬ Collision64 hashed)
    {a b : ByteArray} (ha : a ∈ w.preimages) (hb : b ∈ w.preimages)
    (heq : _root_.Address.b2m16Pure a = _root_.Address.b2m16Pure b) : a = b :=
  no_address_collision_of_noCollision64 hsub nc ha hb heq

/-- Without a `Refine.Range.Collision64` on `hashed`, `Address.b2m16Pure` is injective on all
65/129-byte entries of `StructuralPairWitness.preimages` once included in `hashed`. -/
theorem structuralPair_preimages_no_address_collision {pL pR : ParseCheckEnvOut64}
    {w : StructuralPairWitness} {hashed : List ByteList}
    (hsub : preimagesToByteLists (w.preimages pL pR) ⊆ hashed)
    (nc : ¬ Collision64 hashed)
    {a b : ByteArray} (ha : a ∈ w.preimages pL pR) (hb : b ∈ w.preimages pL pR)
    (heq : _root_.Address.b2m16Pure a = _root_.Address.b2m16Pure b) : a = b :=
  no_address_collision_of_noCollision64 hsub nc ha hb heq

/-- Without a `Refine.Range.Collision64` on `hashed`, equal `b2m16KeyDigest` values imply equal
byte lists whenever both `ofBytes` encodings lie in `hashed`. -/
theorem eq_of_b2m16KeyDigest_eq_noCollision64 {hashed : List ByteList}
    (nc : ¬ Collision64 hashed) {l₁ l₂ : List UInt8}
    (h₁ : ofBytes l₁ ∈ hashed) (h₂ : ofBytes l₂ ∈ hashed)
    (heq : b2m16KeyDigest l₁ = b2m16KeyDigest l₂) : l₁ = l₂ := by
  have hp : b2m16Prefix32 l₁ = b2m16Prefix32 l₂ := Refine.Range.packDigest_inj heq
  have hpb : b2m16Prefix32Bytes (ofBytes l₁) = b2m16Prefix32Bytes (ofBytes l₂) := by
    simpa [b2m16Prefix32Bytes, byteListToUInt8List_ofBytes] using hp
  exact list_eq_of_ofBytes_eq (Refine.Range.eq_of_noCollision64 nc h₁ h₂ hpb)

/-- Finite-domain zero-preimage-resistance side condition required alongside collision-freedom
for `B2M16BindingOn` (needed because odd Merkle levels are padded with `zeroAddr64 = 0^64`). -/
def NoZeroMerkleOn (preTbl : List ByteArray) : Prop :=
  ∀ a ∈ preTbl, (a.size = 65 ∨ a.size = 129) →
    _root_.Address.b2m16Pure a ≠ addr64ToAddress zeroAddr64

/-- Witness-local finite-domain 64-byte `B2M16` binding on a finite preimage table `tbl`:
no two distinct byte arrays in `tbl` collide on their first 32-byte `B2M16` prefix (implying
both full 64-byte `Address.b2m16Pure` injectivity and packed 8-word `b2m16KeyDigest`
injectivity), and no 65/129-byte Merkle preimage in `tbl` hashes to `0^64` (`zeroAddr64`). -/
structure B2M16BindingOn (tbl : List ByteArray) : Prop where
  no_prefix_collision : ∀ a ∈ tbl, ∀ b ∈ tbl,
    b2m16Prefix32 a.data.toList = b2m16Prefix32 b.data.toList → a = b
  no_zero_merkle : NoZeroMerkleOn tbl

theorem B2M16BindingOn.no_collision {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    {a b : ByteArray} (ha : a ∈ tbl) (hb : b ∈ tbl)
    (heq : _root_.Address.b2m16Pure a = _root_.Address.b2m16Pure b) : a = b := by
  have hlist : (b2m16Addr a.data.toList).toList = (b2m16Addr b.data.toList).toList := by
    rw [b2m16Addr_eq_b2m16Pure, b2m16Addr_eq_b2m16Pure, heq]
  exact hB.no_prefix_collision a ha b hb (b2m16Prefix32_of_addr_eq (addr64_toList_inj hlist))

theorem B2M16BindingOn.no_keyDigest_collision {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    {a b : ByteArray} (ha : a ∈ tbl) (hb : b ∈ tbl)
    (heq : b2m16KeyDigest a.data.toList = b2m16KeyDigest b.data.toList) : a = b :=
  hB.no_prefix_collision a ha b hb (Refine.Range.packDigest_inj heq)

theorem b2m16BindingOn_mono {tbl₁ tbl₂ : List ByteArray}
    (hsub : PreimagesIn tbl₁ tbl₂) (hB : B2M16BindingOn tbl₂) :
    B2M16BindingOn tbl₁ where
  no_prefix_collision a ha b hb h := hB.no_prefix_collision a (hsub a ha) b (hsub b hb) h
  no_zero_merkle a ha hsz := hB.no_zero_merkle a (hsub a ha) hsz

/-- Build `B2M16BindingOn preTbl` directly from absence of a `Refine.Range.Collision64` on an
enclosing `hashed : List ByteList` and `NoZeroMerkleOn preTbl` (no byte-length cap). -/
theorem b2m16BindingOn_of_noCollision64 {preTbl : List ByteArray} {hashed : List ByteList}
    (hsub : preimagesToByteLists preTbl ⊆ hashed)
    (nc : ¬ Collision64 hashed)
    (hnoZero : NoZeroMerkleOn preTbl) :
    B2M16BindingOn preTbl where
  no_prefix_collision a ha b hb hpref := by
    have hpb : b2m16Prefix32Bytes (ofBytes a.data.toList) =
        b2m16Prefix32Bytes (ofBytes b.data.toList) := by
      simpa [b2m16Prefix32Bytes, byteListToUInt8List_ofBytes] using hpref
    have hof := Refine.Range.eq_of_noCollision64 nc
      (hsub (preimagesToByteLists_mem ha)) (hsub (preimagesToByteLists_mem hb)) hpb
    have hlist := list_eq_of_ofBytes_eq hof
    cases a with | mk ad => cases b with | mk bd => cases ad; cases bd; subst hlist; rfl
  no_zero_merkle := hnoZero

private theorem pairHashesPreimages64_size : ∀ xs : List Addr64,
    ∀ ba ∈ aggrPairHashesPreimages64 xs, ba.size = 65 ∨ ba.size = 129
  | [], _, h => by cases h
  | [l], ba, h => by
    simp only [aggrPairHashesPreimages64, List.mem_singleton] at h
    exact .inr (h ▸ aggrNodePreimage64_size l zeroAddr64)
  | l :: r :: tail, ba, h => by
    simp only [aggrPairHashesPreimages64, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inr (aggrNodePreimage64_size l r)
    · exact pairHashesPreimages64_size tail ba htl

private theorem reduceHashesPreimages64_size : ∀ (n : Nat) (xs : List Addr64)
    (ba : ByteArray), ba ∈ aggrReduceHashesPreimages64 n xs → ba.size = 65 ∨ ba.size = 129
  | 0, _, _, h => by cases h
  | _ + 1, [], _, h => by cases h
  | _ + 1, [_], _, h => by cases h
  | n + 1, a :: b :: tail, ba, h => by
    simp only [aggrReduceHashesPreimages64, List.mem_append] at h
    exact h.elim (pairHashesPreimages64_size _ ba) (reduceHashesPreimages64_size n _ ba)

private theorem leafHashesPreimages64_size : ∀ xs : List Addr64,
    ∀ ba ∈ aggrLeafHashesPreimages64 xs, ba.size = 65 ∨ ba.size = 129
  | [], _, h => by cases h
  | a :: rest, ba, h => by
    simp only [aggrLeafHashesPreimages64, List.mem_cons] at h
    rcases h with rfl | htl
    · exact .inl (aggrLeafPreimage64_size a)
    · exact leafHashesPreimages64_size rest ba htl

/-- Every entry of `aggrCanonicalTreePreimages64 xs` is a 65-byte leaf or 129-byte node preimage. -/
theorem canonicalTreePreimages64_size (xs : List Addr64) {ba : ByteArray}
    (h : ba ∈ aggrCanonicalTreePreimages64 xs) : ba.size = 65 ∨ ba.size = 129 := by
  simp only [aggrCanonicalTreePreimages64, List.mem_append] at h
  exact h.elim (leafHashesPreimages64_size xs ba) (reduceHashesPreimages64_size _ _ ba)

/-- `assertSameContextBase64 a b = 1` enforces equality of `spec`, `binding`, and `validator`. -/
theorem sameContextBase64_eq {a b : CheckEnvCtx64} (h : assertSameContextBase64 a b = 1) :
    a.spec = b.spec ∧ a.binding = b.binding ∧ a.validator = b.validator := by
  unfold assertSameContextBase64 at h
  split_ifs at h with hc
  exact hc

/-- Normalize optional-tree witness bytes to `[]` when `opt = none`. -/
def normOptTreeBytes64 (opt : Option Addr64) (bs : List UInt8) : List UInt8 :=
  match opt with
  | none => []
  | some _ => bs

/-- Normalize axiom-merge witness byte triples to `([], [], [])` whenever `aggrAssertAxiomsMerge64`
takes its short-circuit branch (`left = none`, `right = none`, or equal roots). -/
def normAxiomMergeBytes64 (l r : Option Addr64) (tl tr to_ : List UInt8) :
    List UInt8 × List UInt8 × List UInt8 :=
  match l, r with
  | some la, some ra =>
    if la = ra then ([], [], []) else (tl, tr, to_)
  | _, _ => ([], [], [])

/-- Normalize linked-merge witness byte pairs to `([], [])` whenever `aggrAssertLinkedMerge64`
takes its short-circuit branch (`prev = none` or `prev = some (aggrLeafHash64 e)`). -/
def normLinkedMergeBytes64 (prev : Option Addr64) (e : Addr64) (pl ol : List UInt8) :
    List UInt8 × List UInt8 :=
  match prev with
  | none => ([], [])
  | some pr =>
    if pr = aggrLeafHash64 e then ([], []) else (pl, ol)

theorem checkOptionalTree64_normOptTreeBytes64 {opt : Option Addr64} {bs : List UInt8}
    {L : List Addr64} (h : aggrCheckOptionalTree64 opt (ofBytes bs) = ⟨1, L, .nil⟩) :
    aggrCheckOptionalTree64 opt (ofBytes (normOptTreeBytes64 opt bs)) = ⟨1, L, .nil⟩ := by
  cases opt with
  | none => simpa [aggrCheckOptionalTree64, normOptTreeBytes64] using h
  | some _ => exact h

theorem assertAxiomsMerge64_norm {l r o : Option Addr64} {tl tr to_ : List UInt8}
    (h : aggrAssertAxiomsMerge64 l r o (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) :
    let n := normAxiomMergeBytes64 l r tl tr to_
    aggrAssertAxiomsMerge64 l r o (ofBytes n.1) (ofBytes n.2.1) (ofBytes n.2.2) = 1 := by
  cases l with
  | none => simpa [aggrAssertAxiomsMerge64, normAxiomMergeBytes64] using h
  | some la =>
    cases r with
    | none => simpa [aggrAssertAxiomsMerge64, normAxiomMergeBytes64] using h
    | some ra =>
      dsimp only [normAxiomMergeBytes64]
      by_cases heq : la = ra
      · simp only [heq, ↓reduceIte] at h ⊢
        simpa [aggrAssertAxiomsMerge64, heq] using h
      · simp only [heq, ↓reduceIte]
        exact h

theorem assertLinkedMerge64_norm {prev out : Option Addr64} {e : Addr64} {pl ol : List UInt8}
    (h : aggrAssertLinkedMerge64 prev (some e) out (ofBytes pl) (ofBytes ol) = 1) :
    let n := normLinkedMergeBytes64 prev e pl ol
    aggrAssertLinkedMerge64 prev (some e) out (ofBytes n.1) (ofBytes n.2) = 1 := by
  cases out with
  | none => cases prev <;> simp [aggrAssertLinkedMerge64] at h
  | some outRoot =>
    cases prev with
    | none => simpa [aggrAssertLinkedMerge64, normLinkedMergeBytes64] using h
    | some pr =>
      dsimp only [normLinkedMergeBytes64]
      by_cases heq : pr = aggrLeafHash64 e
      · simp only [heq, ↓reduceIte]
        simpa [aggrAssertLinkedMerge64, heq] using h
      · simp only [heq, ↓reduceIte]
        exact h

/-- Preimages hashed across the three canonical-tree arguments of `aggrAssertAxiomsMerge64`. -/
def axiomMergePreimages64 (tl tr to_ : List UInt8) : List ByteArray :=
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tl)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes tr)) ++
  aggrCanonicalTreePreimages64 (aggrTreeBytesLeaves64 (ofBytes to_))

theorem axiomMergePreimages64_size {tl tr to_ : List UInt8} {ba : ByteArray}
    (h : ba ∈ axiomMergePreimages64 tl tr to_) : ba.size = 65 ∨ ba.size = 129 := by
  simp only [axiomMergePreimages64, List.mem_append] at h
  rcases h with (h | h) | h <;> exact canonicalTreePreimages64_size _ h

theorem axiomMergePreimages64_empty : axiomMergePreimages64 [] [] [] = [] := rfl

/-! ## Section 2: Witness-local 64-byte Merkle decoders, commitments, and wire statements -/

/-- Lift a 64-byte eval-set decoder across optional roots (`none ↦ ∅`). -/
def optEvalSet64 (E : Addr64 → (Ix.DynamicLink.EvalAssumption → Prop)) :
    Option Addr64 → (Ix.DynamicLink.EvalAssumption → Prop)
  | none => fun _ => False
  | some r => E r

/-- Lift a 64-byte linked-entry-set decoder across optional roots (`none ↦ ∅`). -/
def optLinkedSet64 (L : Addr64 → (Ix.DynamicLink.LinkedCircuitEntry → Prop)) :
    Option Addr64 → (Ix.DynamicLink.LinkedCircuitEntry → Prop)
  | none => fun _ => False
  | some r => L r

/-- `tbl` contains a valid `0xE8 0x0E` 64-byte `EvalAssumption` preimage hashing to `d`. -/
def HasEvalPreimageIn64 (tbl : List ByteArray) (d : Addr64) : Prop :=
  ∃ ba ∈ tbl, _root_.Address.b2m16Pure ba = addr64ToAddress d ∧
    (parseEvalAssumption64 (ofBytes ba.data.toList)).ok = 1

/-- Semantic decoding maps from canonical 64-byte `B2M16` serialized claims and Merkle roots
into `_root_.Aggr.AggrNodeStmt` components. -/
structure AggrTreeDecoders64 where
  stmtOfDigest : Digest32Words →
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry
  addrSet : Addr64 → (_root_.Address → Prop)
  evalTargetSet : Nat → Addr64 → (_root_.Address → Prop)
  evalSet : Addr64 → (Ix.DynamicLink.EvalAssumption → Prop)
  linkedSet : Addr64 → (Ix.DynamicLink.LinkedCircuitEntry → Prop)
  catalogSet : Addr64 → ((_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) → Prop)
  batchIdOf : Addr64 → Nat
  dynLinkOf : ParseDynamicLinkOut64 → Ix.DynamicLink.DynamicLinkStatement
  evalLeafOf : Addr64 → Ix.DynamicLink.EvalAssumption
  linkedEntryOf : Addr64 → Ix.DynamicLink.LinkedCircuitEntry
  catalogMemberOf : Addr64 → (_root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop))

/-- Witness-local canonical 64-byte Merkle-tree and structural-node commitment soundness for
`AggrTreeDecoders64`, scoped to a finite preimage table `tbl : List ByteArray`. -/
structure AggrTreeCommitments64 (tbl : List ByteArray) (dec : AggrTreeDecoders64) : Prop where
  addrSet_canonical : ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) tbl →
    ∀ x, dec.addrSet r x ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, addr64ToAddress d = x
  addrSet_nodeHash : ∀ {l r x}, aggrNodePreimage64 l r ∈ tbl →
    (dec.addrSet (aggrNodeHash64 l r) x ↔ dec.addrSet l x ∨ dec.addrSet r x)
  addrSet_merklePath : ∀ {r d}, aggrLeafPreimage64 d ∈ tbl →
    AggrMerklePathToOn64 tbl r (aggrLeafHash64 d) → dec.addrSet r (addr64ToAddress d)
  evalSet_canonical : ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) tbl →
    ∀ e, dec.evalSet r e ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, dec.evalLeafOf d = e
  evalLeafOf_inj : ∀ {d₁ d₂},
    HasEvalPreimageIn64 tbl d₁ → HasEvalPreimageIn64 tbl d₂ →
    dec.evalLeafOf d₁ = dec.evalLeafOf d₂ → d₁ = d₂
  linkedSet_leaf : ∀ e x, aggrLeafPreimage64 e ∈ tbl →
    (dec.linkedSet (aggrLeafHash64 e) x ↔ x = dec.linkedEntryOf e)
  linkedSet_canonical : ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) tbl →
    ∀ x, dec.linkedSet r x ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, dec.linkedEntryOf d = x
  catalogSet_canonical : ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) tbl →
    ∀ m, dec.catalogSet r m ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, dec.catalogMemberOf d = m
  catalogMemberOf_checkEnv : ∀ {bs : List UInt8}, (parseCheckEnv64 (ofBytes bs)).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseCheckEnv64 (ofBytes bs)
    dec.catalogMemberOf (b2m16Addr bs) =
      (addr64ToAddress p.ctx.binding, dec.addrSet p.root, optAddr64Set dec.addrSet p.ctx.axioms)

/-- Witness-local wire-format agreement for `dec.stmtOfDigest` on each pairwise-compatible
serialized 64-byte claim format appearing in the finite preimage table `tbl`. -/
structure AggrTreeWireStmts64 (tbl : List ByteArray) (dec : AggrTreeDecoders64) : Prop where
  stmt_checkEnv : ∀ {bs : List UInt8}, (parseCheckEnv64 (ofBytes bs)).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseCheckEnv64 (ofBytes bs)
    dec.stmtOfDigest (b2m16KeyDigest bs) =
      .checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
        (dec.addrSet p.root) (optAddr64Set dec.addrSet p.assumptions)
        (optAddr64Set dec.addrSet p.ctx.axioms) (fun _ => False) (fun _ => False)
  stmt_check : ∀ {bs : List UInt8}, (parseCheck64 (ofBytes bs)).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseCheck64 (ofBytes bs)
    dec.stmtOfDigest (b2m16KeyDigest bs) =
      .checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
        (fun x => x = addr64ToAddress p.root) (optAddr64Set dec.addrSet p.assumptions)
        (optAddr64Set dec.addrSet p.ctx.axioms) (fun _ => False) (fun _ => False)
  stmt_range : ∀ {bs : List UInt8}, (parseRange64 (ofBytes bs)).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseRange64 (ofBytes bs)
    dec.stmtOfDigest (b2m16KeyDigest bs) =
      .rangeStmt (dec.batchIdOf p.batchDigest) (glValBytes p.lo) (glValBytes p.hi)
        (extGlToK p.residual)
  stmt_binding : ∀ {bs : List UInt8}, (parseBinding64 (ofBytes bs)).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseBinding64 (ofBytes bs)
    dec.stmtOfDigest (b2m16KeyDigest bs) =
      .bindingStmt (addr64ToAddress p.binding)
  stmt_catalog : ∀ {bs : List UInt8}, (parseCatalog64 (ofBytes bs)).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseCatalog64 (ofBytes bs)
    dec.stmtOfDigest (b2m16KeyDigest bs) =
      .catalogStmt (dec.catalogSet p.members)
  stmt_dynamicLink : ∀ {bs : List UInt8}, (parseDynamicLink64 (ofBytes bs)).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseDynamicLink64 (ofBytes bs)
    dec.stmtOfDigest (b2m16KeyDigest bs) =
      .dynamicLinkStmt (dec.dynLinkOf p)
  stmt_evalAssumed : ∀ {bs : List UInt8}, (parseEvalAssumed64 (ofBytes bs)).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseEvalAssumed64 (ofBytes bs)
    dec.stmtOfDigest (b2m16KeyDigest bs) =
      .checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
        (dec.evalTargetSet p.tag p.target) (optAddr64Set dec.addrSet p.assumptions)
        (optAddr64Set dec.addrSet p.ctx.axioms) (dec.evalSet p.evalRoot)
        (optLinkedSet64 dec.linkedSet p.linked)
  stmt_evalDischargeOut : ∀ {bs : List UInt8} {t c0 : Nat},
    (t = 228 ∨ t = 229) →
    (parseEvalDischargeOut64 (ofBytes bs) t c0).ok = 1 →
    baOf bs ∈ tbl →
    let p := parseEvalDischargeOut64 (ofBytes bs) t c0
    dec.stmtOfDigest (b2m16KeyDigest bs) =
      .checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
        (dec.evalTargetSet t p.target) (optAddr64Set dec.addrSet p.assumptions)
        (optAddr64Set dec.addrSet p.ctx.axioms) (optEvalSet64 dec.evalSet p.evalOpt)
        (optLinkedSet64 dec.linkedSet p.linkedOpt)

/-- Witness-local canonical 64-byte Merkle-tree leaf inclusion relation on `_root_.Address`
restricted to 65-byte leaf and 129-byte node preimages belonging to the finite table `tbl`. -/
inductive AggrLeafInOn64 (tbl : List ByteArray) : _root_.Address → _root_.Address → Prop where
  | leaf {a : _root_.Address} (d : Addr64) :
      aggrLeafPreimage64 d ∈ tbl →
      a = addr64ToAddress (aggrLeafHash64 d) →
      AggrLeafInOn64 tbl a (addr64ToAddress d)
  | left {a : _root_.Address} {l r : Addr64} {x : _root_.Address} :
      aggrNodePreimage64 l r ∈ tbl →
      a = addr64ToAddress (aggrNodeHash64 l r) →
      AggrLeafInOn64 tbl (addr64ToAddress l) x →
      AggrLeafInOn64 tbl a x
  | right {a : _root_.Address} {l r : Addr64} {x : _root_.Address} :
      aggrNodePreimage64 l r ∈ tbl →
      a = addr64ToAddress (aggrNodeHash64 l r) →
      AggrLeafInOn64 tbl (addr64ToAddress r) x →
      AggrLeafInOn64 tbl a x

private theorem aggrLeafHash64_addr_eq (d : Addr64) :
    addr64ToAddress (aggrLeafHash64 d) = _root_.Address.b2m16Pure (aggrLeafPreimage64 d) := by
  have h := addr64ToAddress_b2m16Addr (aggrLeafPreimage64 d)
  have hd : (aggrLeafPreimage64 d).data.toList = aggrLeafBytes64 d := by
    simp [aggrLeafPreimage64]
  rw [hd] at h
  exact h

private theorem aggrNodeHash64_addr_eq (l r : Addr64) :
    addr64ToAddress (aggrNodeHash64 l r) = _root_.Address.b2m16Pure (aggrNodePreimage64 l r) := by
  have h := addr64ToAddress_b2m16Addr (aggrNodePreimage64 l r)
  have hd : (aggrNodePreimage64 l r).data.toList = aggrNodeBytes64 l r := by
    simp [aggrNodePreimage64]
  rw [hd] at h
  exact h

private theorem aggrLeafHash64_inj_on {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    {d₁ d₂ : Addr64}
    (h1 : aggrLeafPreimage64 d₁ ∈ tbl) (h2 : aggrLeafPreimage64 d₂ ∈ tbl)
    (h : addr64ToAddress (aggrLeafHash64 d₁) = addr64ToAddress (aggrLeafHash64 d₂)) :
    d₁ = d₂ := by
  rw [aggrLeafHash64_addr_eq, aggrLeafHash64_addr_eq] at h
  have hba := hB.no_collision h1 h2 h
  have hlist : aggrLeafBytes64 d₁ = aggrLeafBytes64 d₂ := by
    have hc := congrArg (fun x : ByteArray => x.data.toList) hba
    simpa [aggrLeafPreimage64] using hc
  simp only [aggrLeafBytes64, List.cons.injEq, true_and] at hlist
  exact addr64_toList_inj hlist

private theorem aggrNodeHash64_inj_on {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    {l₁ r₁ l₂ r₂ : Addr64}
    (h1 : aggrNodePreimage64 l₁ r₁ ∈ tbl) (h2 : aggrNodePreimage64 l₂ r₂ ∈ tbl)
    (h : addr64ToAddress (aggrNodeHash64 l₁ r₁) = addr64ToAddress (aggrNodeHash64 l₂ r₂)) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  rw [aggrNodeHash64_addr_eq, aggrNodeHash64_addr_eq] at h
  have hba := hB.no_collision h1 h2 h
  have hlist : aggrNodeBytes64 l₁ r₁ = aggrNodeBytes64 l₂ r₂ := by
    have hc := congrArg (fun x : ByteArray => x.data.toList) hba
    simpa [aggrNodePreimage64] using hc
  simp only [aggrNodeBytes64, List.cons.injEq, true_and] at hlist
  have hlen : l₁.toList.length = l₂.toList.length := by simp
  obtain ⟨hl, hr⟩ := List.append_inj hlist hlen
  exact ⟨addr64_toList_inj hl, addr64_toList_inj hr⟩

private theorem aggrLeafHash64_ne_nodeHash64_on {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    {d l r : Addr64}
    (h1 : aggrLeafPreimage64 d ∈ tbl) (h2 : aggrNodePreimage64 l r ∈ tbl) :
    addr64ToAddress (aggrLeafHash64 d) ≠ addr64ToAddress (aggrNodeHash64 l r) := by
  intro h
  rw [aggrLeafHash64_addr_eq, aggrNodeHash64_addr_eq] at h
  have hba := hB.no_collision h1 h2 h
  have hsz := congrArg ByteArray.size hba
  rw [aggrLeafPreimage64_size, aggrNodePreimage64_size] at hsz
  cases hsz

private theorem not_aggrLeafInOn64_zero {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    (x : _root_.Address) : ¬ AggrLeafInOn64 tbl (addr64ToAddress zeroAddr64) x := by
  intro h
  generalize ha : addr64ToAddress zeroAddr64 = a at h
  cases h with
  | leaf d hmem heq =>
    rw [← ha, aggrLeafHash64_addr_eq] at heq
    exact hB.no_zero_merkle _ hmem (.inl (aggrLeafPreimage64_size d)) heq.symm
  | left hmem heq _ =>
    rw [← ha, aggrNodeHash64_addr_eq] at heq
    exact hB.no_zero_merkle _ hmem (.inr (aggrNodePreimage64_size _ _)) heq.symm
  | right hmem heq _ =>
    rw [← ha, aggrNodeHash64_addr_eq] at heq
    exact hB.no_zero_merkle _ hmem (.inr (aggrNodePreimage64_size _ _)) heq.symm

private theorem aggrLeafInOn64_leaf_iff {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    (d : Addr64) (hmem : aggrLeafPreimage64 d ∈ tbl) (x : _root_.Address) :
    AggrLeafInOn64 tbl (addr64ToAddress (aggrLeafHash64 d)) x ↔ x = addr64ToAddress d := by
  constructor
  · intro h
    generalize ha : addr64ToAddress (aggrLeafHash64 d) = a at h
    cases h with
    | leaf d' hmem' heq =>
      rw [← ha] at heq
      exact congrArg addr64ToAddress (aggrLeafHash64_inj_on hB hmem hmem' heq).symm
    | left hmem' heq _ =>
      rw [← ha] at heq
      exact (aggrLeafHash64_ne_nodeHash64_on hB hmem hmem' heq).elim
    | right hmem' heq _ =>
      rw [← ha] at heq
      exact (aggrLeafHash64_ne_nodeHash64_on hB hmem hmem' heq).elim
  · rintro rfl; exact .leaf d hmem rfl

private theorem aggrLeafInOn64_node_iff {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    (l r : Addr64) (hmem : aggrNodePreimage64 l r ∈ tbl) (x : _root_.Address) :
    AggrLeafInOn64 tbl (addr64ToAddress (aggrNodeHash64 l r)) x ↔
      AggrLeafInOn64 tbl (addr64ToAddress l) x ∨ AggrLeafInOn64 tbl (addr64ToAddress r) x := by
  constructor
  · intro h
    generalize ha : addr64ToAddress (aggrNodeHash64 l r) = a at h
    cases h with
    | leaf d hmem' heq =>
      rw [← ha] at heq
      exact (aggrLeafHash64_ne_nodeHash64_on hB hmem' hmem heq.symm).elim
    | left hmem' heq hl' =>
      rw [← ha] at heq
      obtain ⟨hlEq, _⟩ := aggrNodeHash64_inj_on hB hmem hmem' heq
      exact .inl (hlEq ▸ hl')
    | right hmem' heq hr' =>
      rw [← ha] at heq
      obtain ⟨_, hrEq⟩ := aggrNodeHash64_inj_on hB hmem hmem' heq
      exact .inr (hrEq ▸ hr')
  · rintro (hl | hr)
    · exact .left hmem rfl hl
    · exact .right hmem rfl hr

private theorem aggrLeafInOn64_of_merklePath {tbl : List ByteArray} {r h : Addr64}
    {x : _root_.Address}
    (hp : AggrMerklePathToOn64 tbl r h) (hx : AggrLeafInOn64 tbl (addr64ToAddress h) x) :
    AggrLeafInOn64 tbl (addr64ToAddress r) x := by
  induction hp with
  | refl => exact hx
  | stepLeft hmem _ ih => exact ih (.right hmem rfl hx)
  | stepRight hmem _ ih => exact ih (.left hmem rfl hx)

private theorem aggrPairHashes64_len_le :
    ∀ xs : List Addr64, 2 * (aggrPairHashes64 xs).length ≤ xs.length + 1
  | [] => by simp [aggrPairHashes64]
  | [_] => by simp [aggrPairHashes64]
  | _ :: _ :: tail => by
    have ih := aggrPairHashes64_len_le tail
    simp only [aggrPairHashes64, List.length_cons] at ih ⊢; omega

private theorem aggrPairHashes64_ne_nil : ∀ {xs : List Addr64}, xs ≠ [] → aggrPairHashes64 xs ≠ []
  | [], h => (h rfl).elim
  | [_], _ => by simp [aggrPairHashes64]
  | _ :: _ :: _, _ => by simp [aggrPairHashes64]

private theorem aggrLeafHashes64_len : ∀ xs : List Addr64, (aggrLeafHashes64 xs).length = xs.length
  | [] => rfl
  | _ :: rest => by simp [aggrLeafHashes64, aggrLeafHashes64_len rest]

private theorem aggrLeafHashes64_ne_nil : ∀ {xs : List Addr64}, xs ≠ [] → aggrLeafHashes64 xs ≠ []
  | [], h => (h rfl).elim
  | _ :: _, _ => by simp [aggrLeafHashes64]

private theorem aggrLeafInOn64_pairHashes_iff {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    (x : _root_.Address) :
    ∀ nodes : List Addr64,
      PreimagesIn (aggrPairHashesPreimages64 nodes) tbl →
      ((∃ h ∈ aggrPairHashes64 nodes, AggrLeafInOn64 tbl (addr64ToAddress h) x) ↔
       (∃ h ∈ nodes, AggrLeafInOn64 tbl (addr64ToAddress h) x))
  | [], _ => by simp [aggrPairHashes64]
  | [left], hsub => by
    have hmem : aggrNodePreimage64 left zeroAddr64 ∈ tbl := hsub _ List.mem_cons_self
    simp only [aggrPairHashes64, List.mem_singleton, exists_eq_left,
      aggrLeafInOn64_node_iff hB left zeroAddr64 hmem]
    exact ⟨fun h => h.resolve_right (not_aggrLeafInOn64_zero hB x), .inl⟩
  | left :: right :: tail, hsub => by
    have hmem : aggrNodePreimage64 left right ∈ tbl := hsub _ List.mem_cons_self
    have hrest : PreimagesIn (aggrPairHashesPreimages64 tail) tbl :=
      fun y hy => hsub y (List.mem_cons_of_mem _ hy)
    have ih := aggrLeafInOn64_pairHashes_iff hB x tail hrest
    simp only [aggrPairHashes64, List.mem_cons] at ih ⊢
    constructor
    · rintro ⟨h, rfl | hmem', hx⟩
      · rcases (aggrLeafInOn64_node_iff hB left right hmem x).mp hx with hl | hr
        · exact ⟨left, .inl rfl, hl⟩
        · exact ⟨right, .inr (.inl rfl), hr⟩
      · obtain ⟨h', hmem'', hx'⟩ := ih.mp ⟨h, hmem', hx⟩
        exact ⟨h', .inr (.inr hmem''), hx'⟩
    · rintro ⟨h, rfl | rfl | hmem', hx⟩
      · exact ⟨aggrNodeHash64 h right, .inl rfl, .left hmem rfl hx⟩
      · exact ⟨aggrNodeHash64 left h, .inl rfl, .right hmem rfl hx⟩
      · obtain ⟨h', hmem'', hx'⟩ := ih.mpr ⟨h, hmem', hx⟩
        exact ⟨h', .inr hmem'', hx'⟩

private theorem aggrLeafInOn64_reduceHashesFuel_iff {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    (x : _root_.Address) :
    ∀ (fuel : Nat) (nodes : List Addr64),
      nodes ≠ [] → nodes.length ≤ fuel →
      PreimagesIn (aggrReduceHashesPreimages64 fuel nodes) tbl →
      (AggrLeafInOn64 tbl (addr64ToAddress (aggrReduceHashes64Fuel fuel nodes)) x ↔
        ∃ h ∈ nodes, AggrLeafInOn64 tbl (addr64ToAddress h) x)
  | 0, [], hne, _, _ => (hne rfl).elim
  | 0, _ :: _, _, hle, _ => by simp at hle
  | _ + 1, [], hne, _, _ => (hne rfl).elim
  | _ + 1, [root], _, _, _ => by
    simp only [aggrReduceHashes64Fuel, List.mem_singleton, exists_eq_left]
  | fuel + 1, a :: b :: tail, _, hle, hsub => by
    unfold aggrReduceHashes64Fuel
    have hlenPair : (aggrPairHashes64 (a :: b :: tail)).length ≤ fuel := by
      have hp := aggrPairHashes64_len_le (a :: b :: tail)
      simp only [List.length_cons] at hp hle; omega
    have hnePair : aggrPairHashes64 (a :: b :: tail) ≠ [] := aggrPairHashes64_ne_nil (by simp)
    have hsubPair : PreimagesIn (aggrPairHashesPreimages64 (a :: b :: tail)) tbl :=
      preimagesIn_append_left hsub
    have hsubRed : PreimagesIn
        (aggrReduceHashesPreimages64 fuel (aggrPairHashes64 (a :: b :: tail))) tbl :=
      preimagesIn_append_right hsub
    rw [aggrLeafInOn64_reduceHashesFuel_iff hB x fuel _ hnePair hlenPair hsubRed,
      aggrLeafInOn64_pairHashes_iff hB x _ hsubPair]

private theorem aggrLeafInOn64_leafHashes_iff {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    (x : _root_.Address) :
    ∀ leaves : List Addr64,
      PreimagesIn (aggrLeafHashesPreimages64 leaves) tbl →
      ((∃ h ∈ aggrLeafHashes64 leaves, AggrLeafInOn64 tbl (addr64ToAddress h) x) ↔
       (∃ d ∈ leaves, addr64ToAddress d = x))
  | [], _ => by simp [aggrLeafHashes64]
  | d :: rest, hsub => by
    have hmem : aggrLeafPreimage64 d ∈ tbl := hsub _ List.mem_cons_self
    have hrest : PreimagesIn (aggrLeafHashesPreimages64 rest) tbl :=
      fun y hy => hsub y (List.mem_cons_of_mem _ hy)
    have ih := aggrLeafInOn64_leafHashes_iff hB x rest hrest
    simp only [aggrLeafHashes64, List.mem_cons] at ih ⊢
    constructor
    · rintro ⟨h, rfl | hmem', hx⟩
      · exact ⟨d, .inl rfl, ((aggrLeafInOn64_leaf_iff hB d hmem x).mp hx).symm⟩
      · obtain ⟨d', hmem'', heq⟩ := ih.mp ⟨h, hmem', hx⟩
        exact ⟨d', .inr hmem'', heq⟩
    · rintro ⟨d', hEq | hmem', heq⟩
      · subst hEq
        exact ⟨aggrLeafHash64 d', .inl rfl, (aggrLeafInOn64_leaf_iff hB d' hmem x).mpr heq.symm⟩
      · obtain ⟨h, hmem'', hx⟩ := ih.mpr ⟨d', hmem', heq⟩
        exact ⟨h, .inr hmem'', hx⟩

/-- Exact table-scoped 64-byte Merkle membership equivalence for `aggrCanonicalRoot64` under
`B2M16BindingOn tbl`. -/
theorem aggrLeafInOn64_canonicalRoot_iff {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    {leaves : List Addr64} (hne : leaves ≠ [])
    (hpre : PreimagesIn (aggrCanonicalTreePreimages64 leaves) tbl) (x : _root_.Address) :
    AggrLeafInOn64 tbl (addr64ToAddress (aggrCanonicalRoot64 leaves)) x ↔
      ∃ d ∈ leaves, addr64ToAddress d = x := by
  unfold aggrCanonicalRoot64
  rw [aggrLeafInOn64_reduceHashesFuel_iff hB x _ _ (aggrLeafHashes64_ne_nil hne)
    (by rw [aggrLeafHashes64_len]; omega) (preimagesIn_append_right hpre)]
  exact aggrLeafInOn64_leafHashes_iff hB x leaves (preimagesIn_append_left hpre)

/-! ### Canonical 64-byte claim & entry decoders -/

private def u64BytesToUInt64 (u : U64Bytes) : UInt64 :=
  UInt64.ofNat
    (u.b0 % 256 + 256 * (u.b1 % 256) + 65536 * (u.b2 % 256) + 16777216 * (u.b3 % 256) +
     4294967296 * (u.b4 % 256) + 1099511627776 * (u.b5 % 256) +
     281474976710656 * (u.b6 % 256) + 72057594037927936 * (u.b7 % 256))

private def u64ListToListUInt64 : U64List → List UInt64
  | .nil => []
  | .cons w rest => u64BytesToUInt64 w :: u64ListToListUInt64 rest

/-- Decode a parsed 64-byte `0xE8 0x0E` `EvalAssumption` into `Ix.DynamicLink.EvalAssumption`. -/
def evalAssumptionOfParsed64 (p : ParseEvalAssumptionOut64) : Ix.DynamicLink.EvalAssumption :=
  { lhs := addr64ToAddress p.lhs
    rhs := addr64ToAddress p.rhs
    typ := addr64ToAddress p.typ
    circuit? := match p.circuit with
      | .noCircuitRef => none
      | .someCircuitRef vk entry =>
          some { vkDigest := addr64ToAddress vk
                 entryIdx := u64BytesToUInt64 entry } }

/-- Parse a canonical 402-byte `0xE8 0x0F` `LinkedCircuitEntry` preimage (`aggrLinkedEntryAddr64`). -/
def parseLinkedEntry64 (bytes : ByteList) : Option Ix.DynamicLink.LinkedCircuitEntry :=
  let r0 := readU8 bytes
  if r0.ok == 0 || r0.val != 232 then none else
  let r1 := readU8 r0.rest
  if r1.ok == 0 || r1.val != 15 then none else
  match readAddr64 r1.rest with
  | none => none
  | some (vk, s2) =>
    let rEntry := readU64LE s2
    if rEntry.ok == 0 then none else
    let rCodec := readU64LE rEntry.rest
    if rCodec.ok == 0 then none else
    match readAddr64 rCodec.rest with
    | none => none
    | some (tgt, s3) =>
      match readAddr64 s3 with
      | none => none
      | some (cert, s4) =>
        match readAddr64 s4 with
        | none => none
        | some (typ, s5) =>
          match readAddr64 s5 with
          | none => none
          | some (spec, s6) =>
            match readAddr64 s6 with
            | some (bind, .nil) =>
              some
                { vkDigest := addr64ToAddress vk
                  entryIdx := u64BytesToUInt64 rEntry.val
                  codec := Ix.DynamicLink.CodecTag.ofUInt64 (u64BytesToUInt64 rCodec.val)
                  targetConst := addr64ToAddress tgt
                  certConst := addr64ToAddress cert
                  evalType := addr64ToAddress typ
                  spec := addr64ToAddress spec
                  binding := addr64ToAddress bind }
            | _ => none

/-- Little-endian 512-bit batch identifier of a 64-byte `Addr64`. -/
def canonicalBatchIdOf64 (a : Addr64) : Nat :=
  a.toList.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- Faithful 64-byte Shape 17 `DynamicLinkStatement` decoder. -/
def canonicalDynLinkOf64 (p : ParseDynamicLinkOut64) : Ix.DynamicLink.DynamicLinkStatement :=
  { circuit :=
      { vkDigest := addr64ToAddress p.vkDigest
        entryIdx := u64BytesToUInt64 p.entryIdx }
    pubInputs := (u64ListToListUInt64 p.pubInputs).toArray
    pubOutputs := (u64ListToListUInt64 p.pubOutputs).toArray
    bridge? := match p.bridge with
      | .noBridge => none
      | .someBridge spec bind tgt codec cert =>
          some
            { spec := addr64ToAddress spec
              binding := addr64ToAddress bind
              targetConst := addr64ToAddress tgt
              codec := Ix.DynamicLink.CodecTag.ofUInt64 (u64BytesToUInt64 codec)
              certConst := addr64ToAddress cert } }

/-- Witness-local canonical 64-byte address-set decoder backed by `AggrLeafInOn64 tbl`. -/
def canonicalAddrSetOn64 (tbl : List ByteArray) (r : Addr64) (x : _root_.Address) : Prop :=
  AggrLeafInOn64 tbl (addr64ToAddress r) x

/-- Witness-local canonical `EvalAssumption` leaf decoder indexed by `_root_.Address`. -/
def canonicalEvalLeafOfAddrOn64 (tbl : List ByteArray) (a : _root_.Address) :
    Ix.DynamicLink.EvalAssumption :=
  match tbl.find? (fun ba =>
    decide (_root_.Address.b2m16Pure ba = a) &&
    ((parseEvalAssumption64 (ofBytes ba.data.toList)).ok == 1)) with
  | some ba => evalAssumptionOfParsed64 (parseEvalAssumption64 (ofBytes ba.data.toList))
  | none => { lhs := a, rhs := a, typ := a, circuit? := none }

/-- Witness-local canonical `EvalAssumption` leaf decoder on `Addr64`. -/
def canonicalEvalLeafOfOn64 (tbl : List ByteArray) (d : Addr64) :
    Ix.DynamicLink.EvalAssumption :=
  canonicalEvalLeafOfAddrOn64 tbl (addr64ToAddress d)

/-- Witness-local canonical `EvalAssumption` set decoder backed by `AggrLeafInOn64 tbl`. -/
def canonicalEvalSetOn64 (tbl : List ByteArray) (r : Addr64)
    (e : Ix.DynamicLink.EvalAssumption) : Prop :=
  ∃ x, AggrLeafInOn64 tbl (addr64ToAddress r) x ∧ canonicalEvalLeafOfAddrOn64 tbl x = e

/-- Witness-local canonical `LinkedCircuitEntry` leaf decoder indexed by `_root_.Address`. -/
def canonicalLinkedEntryOfAddrOn64 (tbl : List ByteArray) (a : _root_.Address) :
    Ix.DynamicLink.LinkedCircuitEntry :=
  match tbl.find? (fun ba =>
    decide (_root_.Address.b2m16Pure ba = a) &&
    (parseLinkedEntry64 (ofBytes ba.data.toList)).isSome) with
  | some ba =>
      (parseLinkedEntry64 (ofBytes ba.data.toList)).getD
        { vkDigest := a, entryIdx := 0, codec := .rawWords, targetConst := a
          certConst := a, evalType := a, spec := a, binding := a }
  | none =>
      { vkDigest := a, entryIdx := 0, codec := .rawWords, targetConst := a
        certConst := a, evalType := a, spec := a, binding := a }

/-- Witness-local canonical `LinkedCircuitEntry` leaf decoder on `Addr64`. -/
def canonicalLinkedEntryOfOn64 (tbl : List ByteArray) (d : Addr64) :
    Ix.DynamicLink.LinkedCircuitEntry :=
  canonicalLinkedEntryOfAddrOn64 tbl (addr64ToAddress d)

/-- Witness-local canonical `LinkedCircuitEntry` set decoder backed by `AggrLeafInOn64 tbl`. -/
def canonicalLinkedSetOn64 (tbl : List ByteArray) (r : Addr64)
    (y : Ix.DynamicLink.LinkedCircuitEntry) : Prop :=
  ∃ x, AggrLeafInOn64 tbl (addr64ToAddress r) x ∧ canonicalLinkedEntryOfAddrOn64 tbl x = y

/-- Witness-local canonical catalog-member decoder indexed by `_root_.Address`. -/
def canonicalCatalogMemberOfAddrOn64 (tbl : List ByteArray) (a : _root_.Address) :
    _root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop) :=
  match tbl.find? (fun ba =>
    decide (_root_.Address.b2m16Pure ba = a) &&
    ((parseCheckEnv64 (ofBytes ba.data.toList)).ok == 1)) with
  | some ba =>
      let p := parseCheckEnv64 (ofBytes ba.data.toList)
      (addr64ToAddress p.ctx.binding, canonicalAddrSetOn64 tbl p.root,
        optAddr64Set (canonicalAddrSetOn64 tbl) p.ctx.axioms)
  | none => (a, fun _ => False, fun _ => False)

/-- Witness-local canonical catalog-member decoder on `Addr64`. -/
def canonicalCatalogMemberOfOn64 (tbl : List ByteArray) (d : Addr64) :
    _root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop) :=
  canonicalCatalogMemberOfAddrOn64 tbl (addr64ToAddress d)

/-- Witness-local canonical catalog-member set decoder backed by `AggrLeafInOn64 tbl`. -/
def canonicalCatalogSetOn64 (tbl : List ByteArray) (r : Addr64)
    (m : _root_.Address × (_root_.Address → Prop) × (_root_.Address → Prop)) : Prop :=
  ∃ x, AggrLeafInOn64 tbl (addr64ToAddress r) x ∧ canonicalCatalogMemberOfAddrOn64 tbl x = m

/-- Witness-local canonical Shape 18 target-set decoder (`tag = 228` singleton, otherwise
`canonicalAddrSetOn64 tbl`). -/
def canonicalEvalTargetSetOn64 (tbl : List ByteArray) (tag : Nat) (target : Addr64)
    (x : _root_.Address) : Prop :=
  if tag == 228 then x = addr64ToAddress target else canonicalAddrSetOn64 tbl target x

/-- Canonical 64-byte claim-bytes statement decoder across all 8 serialized claim formats. -/
def canonicalClaimStmtOn64 (tbl : List ByteArray) (bs : ByteList) :
    Option (_root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry) :=
  if (parseCheckEnv64 bs).ok == 1 then
    let p := parseCheckEnv64 bs
    some (.checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
      (canonicalAddrSetOn64 tbl p.root) (optAddr64Set (canonicalAddrSetOn64 tbl) p.assumptions)
      (optAddr64Set (canonicalAddrSetOn64 tbl) p.ctx.axioms) (fun _ => False) (fun _ => False))
  else if (parseCheck64 bs).ok == 1 then
    let p := parseCheck64 bs
    some (.checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
      (fun x => x = addr64ToAddress p.root) (optAddr64Set (canonicalAddrSetOn64 tbl) p.assumptions)
      (optAddr64Set (canonicalAddrSetOn64 tbl) p.ctx.axioms) (fun _ => False) (fun _ => False))
  else if (parseRange64 bs).ok == 1 then
    let p := parseRange64 bs
    some (.rangeStmt (canonicalBatchIdOf64 p.batchDigest) (glValBytes p.lo) (glValBytes p.hi)
      (extGlToK p.residual))
  else if (parseBinding64 bs).ok == 1 then
    let p := parseBinding64 bs
    some (.bindingStmt (addr64ToAddress p.binding))
  else if (parseCatalog64 bs).ok == 1 then
    let p := parseCatalog64 bs
    some (.catalogStmt (canonicalCatalogSetOn64 tbl p.members))
  else if (parseDynamicLink64 bs).ok == 1 then
    let p := parseDynamicLink64 bs
    some (.dynamicLinkStmt (canonicalDynLinkOf64 p))
  else if (parseEvalAssumed64 bs).ok == 1 then
    let p := parseEvalAssumed64 bs
    some (.checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
      (canonicalEvalTargetSetOn64 tbl p.tag p.target)
      (optAddr64Set (canonicalAddrSetOn64 tbl) p.assumptions)
      (optAddr64Set (canonicalAddrSetOn64 tbl) p.ctx.axioms)
      (canonicalEvalSetOn64 tbl p.evalRoot)
      (optLinkedSet64 (canonicalLinkedSetOn64 tbl) p.linked))
  else
    let t := (readU8 bs).val
    if (parseEvalDischargeOut64 bs t 10).ok == 1 then
      let p := parseEvalDischargeOut64 bs t 10
      some (.checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
        (canonicalEvalTargetSetOn64 tbl t p.target)
        (optAddr64Set (canonicalAddrSetOn64 tbl) p.assumptions)
        (optAddr64Set (canonicalAddrSetOn64 tbl) p.ctx.axioms)
        (optEvalSet64 (canonicalEvalSetOn64 tbl) p.evalOpt)
        (optLinkedSet64 (canonicalLinkedSetOn64 tbl) p.linkedOpt))
    else if (parseEvalDischargeOut64 bs t 11).ok == 1 then
      let p := parseEvalDischargeOut64 bs t 11
      some (.checkEnv (checkEnvModeOf p.ctx.validator (addr64ToAddress p.ctx.binding))
        (canonicalEvalTargetSetOn64 tbl t p.target)
        (optAddr64Set (canonicalAddrSetOn64 tbl) p.assumptions)
        (optAddr64Set (canonicalAddrSetOn64 tbl) p.ctx.axioms)
        (optEvalSet64 (canonicalEvalSetOn64 tbl) p.evalOpt)
        (optLinkedSet64 (canonicalLinkedSetOn64 tbl) p.linkedOpt))
    else none

/-- Witness-local canonical claim-digest statement decoder on packed `B2M16` digests. -/
def canonicalStmtOfDigestOn64 (tbl : List ByteArray) (dig : Digest32Words) :
    _root_.Aggr.AggrNodeStmt _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry :=
  match tbl.find? (fun ba =>
    (canonicalClaimStmtOn64 tbl (ofBytes ba.data.toList)).isSome &&
    decide (b2m16KeyDigest ba.data.toList = dig)) with
  | some ba =>
      (canonicalClaimStmtOn64 tbl (ofBytes ba.data.toList)).getD
        (.bindingStmt (addr64ToAddress zeroAddr64))
  | none => .bindingStmt (addr64ToAddress zeroAddr64)

/-- Explicit computable, witness-local 64-byte `AggrTreeDecoders64` backed by `tbl`. -/
def canonicalAggrDecodersOn64 (tbl : List ByteArray) : AggrTreeDecoders64 where
  stmtOfDigest := canonicalStmtOfDigestOn64 tbl
  addrSet := canonicalAddrSetOn64 tbl
  evalTargetSet := canonicalEvalTargetSetOn64 tbl
  evalSet := canonicalEvalSetOn64 tbl
  linkedSet := canonicalLinkedSetOn64 tbl
  catalogSet := canonicalCatalogSetOn64 tbl
  batchIdOf := canonicalBatchIdOf64
  dynLinkOf := canonicalDynLinkOf64
  evalLeafOf := canonicalEvalLeafOfOn64 tbl
  linkedEntryOf := canonicalLinkedEntryOfOn64 tbl
  catalogMemberOf := canonicalCatalogMemberOfOn64 tbl

/-! ### Constructive proofs of `AggrTreeCommitments64` and `AggrTreeWireStmts64` -/

private theorem list_find_some_of_mem {α : Type _} (p : α → Bool) {xs : List α} {a : α}
    (ha : a ∈ xs) (hp : p a = true) : ∃ b, xs.find? p = some b ∧ b ∈ xs ∧ p b = true := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    unfold List.find?
    cases hpx : p x with
    | true => exact ⟨x, rfl, List.mem_cons_self, hpx⟩
    | false =>
      rcases List.mem_cons.mp ha with rfl | hrest
      · rw [hp] at hpx; cases hpx
      · obtain ⟨b, hf, hm, hpb⟩ := ih hrest
        exact ⟨b, hf, List.mem_cons_of_mem _ hm, hpb⟩

private theorem readAddr64_go_none_of_lt : ∀ (n : Nat) (xs acc : List UInt8),
    xs.length < n → readAddr64.go n (ofBytes xs) acc = none
  | 0, _, _, h => by omega
  | _ + 1, [], _, _ => rfl
  | n + 1, b :: rest, acc, h => by
    simp only [ofBytes, readAddr64.go, b.toNat_lt, ↓reduceIte]
    exact readAddr64_go_none_of_lt n rest _ (by simpa using h)

private theorem readAddr64_ofBytes_some {xs : List UInt8} {a : Addr64} {rest : ByteList}
    (h : readAddr64 (ofBytes xs) = some (a, rest)) :
    ∃ ys : List UInt8, rest = ofBytes ys ∧ xs = a.toList ++ ys := by
  by_cases hlen : 64 ≤ xs.length
  · rw [readAddr64_ofBytes xs hlen] at h
    injection h with hp
    injection hp with ha hrest
    subst ha hrest
    refine ⟨xs.drop 64, rfl, ?_⟩
    have htake : (addr64OfList (xs.take 64)).toList = xs.take 64 := by
      apply List.ext_getElem
      · simp [List.length_take]; omega
      · intro i hi1 hi2
        simp only [addr64OfList, Vector.getElem_toList, Vector.getElem_ofFn, List.getD]
        have hi64 : i < 64 := by simpa using hi1
        have hlt : i < (xs.take 64).length := by simp [List.length_take]; omega
        rw [List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [htake, List.take_append_drop]
  · have hnone : readAddr64 (ofBytes xs) = none := by
      unfold readAddr64
      rw [readAddr64_go_none_of_lt 64 xs [] (by omega)]
    rw [hnone] at h; cases h

private theorem readU8_ofBytes_some {xs : List UInt8} (h : (readU8 (ofBytes xs)).ok ≠ 0) :
    ∃ (b : UInt8) (ys : List UInt8), xs = b :: ys ∧
      readU8 (ofBytes xs) = ⟨1, b.toNat, ofBytes ys⟩ := by
  cases xs with
  | nil => exact (h rfl).elim
  | cons b ys =>
    exact ⟨b, ys, rfl, by simp [ofBytes, readU8, b.toNat_lt]⟩

private theorem readU64LE_ofBytes_some {xs : List UInt8} (h : (readU64LE (ofBytes xs)).ok ≠ 0) :
    ∃ (ys : List UInt8), (readU64LE (ofBytes xs)).rest = ofBytes ys ∧
      xs = u64ToBytes (readU64LE (ofBytes xs)).val ++ ys ∧
      CompressWrapSpec.ValidU64Bytes (readU64LE (ofBytes xs)).val := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, ys⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try exact (h rfl).elim
  have hz : b0.toNat / 256 + b1.toNat / 256 + b2.toNat / 256 + b3.toNat / 256 +
      b4.toNat / 256 + b5.toNat / 256 + b6.toNat / 256 + b7.toNat / 256 = 0 := by
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
    have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
    omega
  refine ⟨ys, ?_, ?_, ?_⟩
  · simp [ofBytes, readU64LE, hz]
  · simp [ofBytes, readU64LE, hz, u64ToBytes, UInt8.ofNat_toNat]
  · simp [ofBytes, readU64LE, hz, CompressWrapSpec.ValidU64Bytes,
      b0.toNat_lt, b1.toNat_lt, b2.toNat_lt, b3.toNat_lt,
      b4.toNat_lt, b5.toNat_lt, b6.toNat_lt, b7.toNat_lt]

private theorem byte_pair_eq {a b x y : Nat} (ha : a < 256) (hb : b < 256)
    (h : a + 256 * x = b + 256 * y) : a = b ∧ x = y := ⟨by omega, by omega⟩

private theorem u64BytesToUInt64_inj {u₁ u₂ : U64Bytes}
    (h1 : CompressWrapSpec.ValidU64Bytes u₁) (h2 : CompressWrapSpec.ValidU64Bytes u₂)
    (heq : u64BytesToUInt64 u₁ = u64BytesToUInt64 u₂) : u₁ = u₂ := by
  rcases u₁ with ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
  rcases u₂ with ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
  rcases h1 with ⟨ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7⟩
  rcases h2 with ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  dsimp only at ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have hn := congrArg UInt64.toNat heq
  simp only [u64BytesToUInt64,
    Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt ha3,
    Nat.mod_eq_of_lt ha4, Nat.mod_eq_of_lt ha5, Nat.mod_eq_of_lt ha6, Nat.mod_eq_of_lt ha7,
    Nat.mod_eq_of_lt hb0, Nat.mod_eq_of_lt hb1, Nat.mod_eq_of_lt hb2, Nat.mod_eq_of_lt hb3,
    Nat.mod_eq_of_lt hb4, Nat.mod_eq_of_lt hb5, Nat.mod_eq_of_lt hb6, Nat.mod_eq_of_lt hb7] at hn
  have horner : ∀ c0 c1 c2 c3 c4 c5 c6 c7 : Nat,
      c0 + 256 * c1 + 65536 * c2 + 16777216 * c3 + 4294967296 * c4 +
      1099511627776 * c5 + 281474976710656 * c6 + 72057594037927936 * c7 =
      c0 + 256 * (c1 + 256 * (c2 + 256 * (c3 + 256 * (c4 + 256 * (c5 + 256 * (c6 + 256 * c7)))))) := by
    intro c0 c1 c2 c3 c4 c5 c6 c7; omega
  have hbound : ∀ c0 c1 c2 c3 c4 c5 c6 c7 : Nat,
      c0 < 256 → c1 < 256 → c2 < 256 → c3 < 256 →
      c4 < 256 → c5 < 256 → c6 < 256 → c7 < 256 →
      c0 + 256 * (c1 + 256 * (c2 + 256 * (c3 + 256 * (c4 + 256 * (c5 + 256 * (c6 + 256 * c7)))))) <
        UInt64.size := by
    intro c0 c1 c2 c3 c4 c5 c6 c7 h0 h1 h2 h3 h4 h5 h6 h7
    change _ < 18446744073709551616; omega
  rw [horner, horner,
    UInt64.toNat_ofNat_of_lt' (hbound a0 a1 a2 a3 a4 a5 a6 a7 ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7),
    UInt64.toNat_ofNat_of_lt' (hbound b0 b1 b2 b3 b4 b5 b6 b7 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7)] at hn
  obtain ⟨rfl, hn1⟩ := byte_pair_eq ha0 hb0 hn
  obtain ⟨rfl, hn2⟩ := byte_pair_eq ha1 hb1 hn1
  obtain ⟨rfl, hn3⟩ := byte_pair_eq ha2 hb2 hn2
  obtain ⟨rfl, hn4⟩ := byte_pair_eq ha3 hb3 hn3
  obtain ⟨rfl, hn5⟩ := byte_pair_eq ha4 hb4 hn4
  obtain ⟨rfl, hn6⟩ := byte_pair_eq ha5 hb5 hn5
  obtain ⟨rfl, rfl⟩ := byte_pair_eq ha6 hb6 hn6
  rfl

private theorem parseEvalAssumption64_reconstruct {xs : List UInt8}
    (hok : (parseEvalAssumption64 (ofBytes xs)).ok = 1) :
    let p := parseEvalAssumption64 (ofBytes xs)
    match p.circuit with
    | .noCircuitRef =>
      xs = 232 :: 14 :: (p.lhs.toList ++ p.rhs.toList ++ p.typ.toList ++ [0])
    | .someCircuitRef vk entry =>
      CompressWrapSpec.ValidU64Bytes entry ∧
      xs = 232 :: 14 :: (p.lhs.toList ++ p.rhs.toList ++ p.typ.toList ++
        (1 :: (vk.toList ++ u64ToBytes entry))) := by
  dsimp only
  unfold parseEvalAssumption64 at hok ⊢
  dsimp only at hok ⊢
  split at hok; · cases hok
  rename_i h0; rw [ite_eq_right h0]
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at h0
  obtain ⟨b0, xs1, rfl, hr0⟩ := readU8_ofBytes_some h0.1
  rw [hr0] at h0 hok ⊢; dsimp only at h0 hok ⊢
  have hb0 : b0 = 232 := UInt8.toNat_inj.mp h0.2
  split at hok; · cases hok
  rename_i h1; rw [ite_eq_right h1]
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at h1
  obtain ⟨b1, xs2, rfl, hr1⟩ := readU8_ofBytes_some h1.1
  rw [hr1] at h1 hok ⊢; dsimp only at h1 hok ⊢
  have hb1 : b1 = 14 := UInt8.toNat_inj.mp h1.2
  cases hlhs : readAddr64 (ofBytes xs2) with
  | none => rw [hlhs] at hok; cases hok
  | some p1 =>
    rcases p1 with ⟨lhs, s2⟩
    rw [hlhs] at hok; dsimp only at hok ⊢
    obtain ⟨xs3, rfl, rfl⟩ := readAddr64_ofBytes_some hlhs
    cases hrhs : readAddr64 (ofBytes xs3) with
    | none => rw [hrhs] at hok; cases hok
    | some p2 =>
      rcases p2 with ⟨rhs, s3⟩
      rw [hrhs] at hok; dsimp only at hok ⊢
      obtain ⟨xs4, rfl, rfl⟩ := readAddr64_ofBytes_some hrhs
      cases htyp : readAddr64 (ofBytes xs4) with
      | none => rw [htyp] at hok; cases hok
      | some p3 =>
        rcases p3 with ⟨typ, s4⟩
        rw [htyp] at hok; dsimp only at hok ⊢
        obtain ⟨xs5, rfl, rfl⟩ := readAddr64_ofBytes_some htyp
        split at hok; · cases hok
        rename_i hct; rw [ite_eq_right hct]
        simp only [beq_iff_eq] at hct
        obtain ⟨bct, xs6, rfl, hrct⟩ := readU8_ofBytes_some hct
        rw [hrct] at hok ⊢; dsimp only at hok ⊢
        by_cases hc0 : (bct.toNat == 0) = true
        · rw [ite_eq_left hc0] at hok ⊢
          have hbct0 : bct = 0 := UInt8.toNat_inj.mp (beq_iff_eq.mp hc0)
          cases xs6 with
          | cons _ _ => cases hok
          | nil => subst hb0 hb1 hbct0; simp [ofBytes, List.append_assoc]
        · rw [ite_eq_right hc0] at hok ⊢
          by_cases hc1 : (bct.toNat == 1) = true
          · rw [ite_eq_left hc1] at hok ⊢
            have hbct1 : bct = 1 := UInt8.toNat_inj.mp (beq_iff_eq.mp hc1)
            cases hvk : readAddr64 (ofBytes xs6) with
            | none => rw [hvk] at hok; cases hok
            | some p4 =>
              rcases p4 with ⟨vk, s5⟩
              rw [hvk] at hok; dsimp only at hok ⊢
              obtain ⟨xs7, rfl, rfl⟩ := readAddr64_ofBytes_some hvk
              split at hok; · cases hok
              rename_i hen; rw [ite_eq_right hen]
              simp only [beq_iff_eq] at hen
              obtain ⟨xs8, hrest8, hxs7, hvalEn⟩ := readU64LE_ofBytes_some hen
              rw [hrest8] at hok ⊢
              cases xs8 with
              | cons _ _ => cases hok
              | nil =>
                subst hb0 hb1 hbct1
                dsimp only [ofBytes]
                refine ⟨hvalEn, ?_⟩
                conv => lhs; rw [hxs7]
                simp [List.append_assoc]
          · rw [ite_eq_right hc1] at hok; cases hok

private theorem evalAssumption_parse64_inj {ba₁ ba₂ : ByteArray}
    (h1 : (parseEvalAssumption64 (ofBytes ba₁.data.toList)).ok = 1)
    (h2 : (parseEvalAssumption64 (ofBytes ba₂.data.toList)).ok = 1)
    (heq : evalAssumptionOfParsed64 (parseEvalAssumption64 (ofBytes ba₁.data.toList)) =
      evalAssumptionOfParsed64 (parseEvalAssumption64 (ofBytes ba₂.data.toList))) :
    ba₁ = ba₂ := by
  have hr1 := parseEvalAssumption64_reconstruct h1
  have hr2 := parseEvalAssumption64_reconstruct h2
  dsimp only at hr1 hr2
  set p1 := parseEvalAssumption64 (ofBytes ba₁.data.toList)
  set p2 := parseEvalAssumption64 (ofBytes ba₂.data.toList)
  have hL : p1.lhs = p2.lhs := addr64ToAddress_inj (congrArg Ix.DynamicLink.EvalAssumption.lhs heq)
  have hR : p1.rhs = p2.rhs := addr64ToAddress_inj (congrArg Ix.DynamicLink.EvalAssumption.rhs heq)
  have hT : p1.typ = p2.typ := addr64ToAddress_inj (congrArg Ix.DynamicLink.EvalAssumption.typ heq)
  have hC := congrArg Ix.DynamicLink.EvalAssumption.circuit? heq
  dsimp only [evalAssumptionOfParsed64] at hC
  have hlist : ba₁.data.toList = ba₂.data.toList := by
    cases hc1 : p1.circuit with
    | noCircuitRef =>
      cases hc2 : p2.circuit with
      | noCircuitRef =>
        rw [hc1] at hr1; rw [hc2] at hr2; rw [hr1, hr2, hL, hR, hT]
      | someCircuitRef _ _ => rw [hc1, hc2] at hC; cases hC
    | someCircuitRef vk1 e1 =>
      cases hc2 : p2.circuit with
      | noCircuitRef => rw [hc1, hc2] at hC; cases hC
      | someCircuitRef vk2 e2 =>
        rw [hc1] at hr1; rw [hc2] at hr2; rw [hc1, hc2] at hC
        simp only [Option.some.injEq, Ix.DynamicLink.CircuitRef.mk.injEq] at hC
        have hVk := addr64ToAddress_inj hC.1
        have hEn := u64BytesToUInt64_inj hr1.1 hr2.1 hC.2
        rw [hr1.2, hr2.2, hL, hR, hT, hVk, hEn]
  cases ba₁ with | mk d1 => cases ba₂ with | mk d2 => cases d1; cases d2; subst hlist; rfl

/-- Under `B2M16BindingOn tbl`, `canonicalEvalLeafOfOn64 tbl d` recovers the exact parsed
`EvalAssumption` fields from any valid `0xE8 0x0E` preimage `ba ∈ tbl` hashing to `d`. -/
theorem canonicalEvalLeafOfOn64_eq_parsed {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    {ba : ByteArray} {d : Addr64} (hmem : ba ∈ tbl)
    (hhash : _root_.Address.b2m16Pure ba = addr64ToAddress d)
    (hok : (parseEvalAssumption64 (ofBytes ba.data.toList)).ok = 1) :
    canonicalEvalLeafOfOn64 tbl d =
      evalAssumptionOfParsed64 (parseEvalAssumption64 (ofBytes ba.data.toList)) := by
  unfold canonicalEvalLeafOfOn64 canonicalEvalLeafOfAddrOn64
  let pred : ByteArray → Bool := fun x =>
    decide (_root_.Address.b2m16Pure x = addr64ToAddress d) &&
    ((parseEvalAssumption64 (ofBytes x.data.toList)).ok == 1)
  have hp : pred ba = true := by simp [pred, hhash, hok]
  obtain ⟨ba', hfind, hmem', hp'⟩ := list_find_some_of_mem pred hmem hp
  change (match tbl.find? pred with
    | some x => evalAssumptionOfParsed64 (parseEvalAssumption64 (ofBytes x.data.toList))
    | none => _) = _
  rw [hfind]
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
  rw [hB.no_collision hmem' hmem (hp'.1.trans hhash.symm)]

/-- **Constructive Inhabitation of `AggrTreeCommitments64` (`canonicalAggrDecodersOn64_commitments`):**
Under finite-domain `B2M16BindingOn tbl`, `canonicalAggrDecodersOn64 tbl` satisfies all 9
commitment fields of `AggrTreeCommitments64 tbl`. -/
theorem canonicalAggrDecodersOn64_commitments {tbl : List ByteArray} (hB : B2M16BindingOn tbl) :
    AggrTreeCommitments64 tbl (canonicalAggrDecodersOn64 tbl) where
  addrSet_canonical := by
    intro r bs hok hpre x
    obtain ⟨hne, _, hroot⟩ := aggrCheckCanonicalTree64_sound hok
    have hcan := aggrLeafInOn64_canonicalRoot_iff hB hne hpre x
    rw [hroot] at hcan
    exact hcan
  addrSet_nodeHash := by
    intro l r x hmem
    exact aggrLeafInOn64_node_iff hB l r hmem x
  addrSet_merklePath := by
    intro r d hleaf hpath
    exact aggrLeafInOn64_of_merklePath hpath (.leaf d hleaf rfl)
  evalSet_canonical := by
    intro r bs hok hpre e
    obtain ⟨hne, _, hroot⟩ := aggrCheckCanonicalTree64_sound hok
    have hcan := fun x => aggrLeafInOn64_canonicalRoot_iff hB hne hpre x
    simp only [hroot] at hcan
    change (∃ x, AggrLeafInOn64 tbl (addr64ToAddress r) x ∧
      canonicalEvalLeafOfAddrOn64 tbl x = e) ↔ _
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (hcan x).mp hx
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨addr64ToAddress d, (hcan _).mpr ⟨d, hd, rfl⟩, rfl⟩
  evalLeafOf_inj := by
    intro d₁ d₂ ⟨ba₁, hm₁, hh₁, hok₁⟩ ⟨ba₂, hm₂, hh₂, hok₂⟩ heq
    change canonicalEvalLeafOfOn64 tbl d₁ = canonicalEvalLeafOfOn64 tbl d₂ at heq
    rw [canonicalEvalLeafOfOn64_eq_parsed hB hm₁ hh₁ hok₁,
      canonicalEvalLeafOfOn64_eq_parsed hB hm₂ hh₂ hok₂] at heq
    have hba := evalAssumption_parse64_inj hok₁ hok₂ heq
    exact addr64ToAddress_inj (by rw [← hh₁, ← hh₂, hba])
  linkedSet_leaf := by
    intro e y hleaf
    change (∃ x, AggrLeafInOn64 tbl (addr64ToAddress (aggrLeafHash64 e)) x ∧
      canonicalLinkedEntryOfAddrOn64 tbl x = y) ↔ y = canonicalLinkedEntryOfOn64 tbl e
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [(aggrLeafInOn64_leaf_iff hB e hleaf x).mp hx]; rfl
    · rintro rfl
      exact ⟨addr64ToAddress e, .leaf e hleaf rfl, rfl⟩
  linkedSet_canonical := by
    intro r bs hok hpre y
    obtain ⟨hne, _, hroot⟩ := aggrCheckCanonicalTree64_sound hok
    have hcan := fun x => aggrLeafInOn64_canonicalRoot_iff hB hne hpre x
    simp only [hroot] at hcan
    change (∃ x, AggrLeafInOn64 tbl (addr64ToAddress r) x ∧
      canonicalLinkedEntryOfAddrOn64 tbl x = y) ↔ _
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (hcan x).mp hx
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨addr64ToAddress d, (hcan _).mpr ⟨d, hd, rfl⟩, rfl⟩
  catalogSet_canonical := by
    intro r bs hok hpre m
    obtain ⟨hne, _, hroot⟩ := aggrCheckCanonicalTree64_sound hok
    have hcan := fun x => aggrLeafInOn64_canonicalRoot_iff hB hne hpre x
    simp only [hroot] at hcan
    change (∃ x, AggrLeafInOn64 tbl (addr64ToAddress r) x ∧
      canonicalCatalogMemberOfAddrOn64 tbl x = m) ↔ _
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨d, hd, rfl⟩ := (hcan x).mp hx
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨addr64ToAddress d, (hcan _).mpr ⟨d, hd, rfl⟩, rfl⟩
  catalogMemberOf_checkEnv := by
    intro bs hok hmem
    change canonicalCatalogMemberOfAddrOn64 tbl (addr64ToAddress (b2m16Addr bs)) = _
    unfold canonicalCatalogMemberOfAddrOn64
    have hhash : _root_.Address.b2m16Pure (baOf bs) = addr64ToAddress (b2m16Addr bs) :=
      (addr64ToAddress_b2m16Addr (baOf bs)).symm
    let pred : ByteArray → Bool := fun x =>
      decide (_root_.Address.b2m16Pure x = addr64ToAddress (b2m16Addr bs)) &&
      ((parseCheckEnv64 (ofBytes x.data.toList)).ok == 1)
    have hp : pred (baOf bs) = true := by simp [pred, hhash, hok]
    obtain ⟨ba', hfind, hmem', hp'⟩ := list_find_some_of_mem pred hmem hp
    change (match tbl.find? pred with
      | some x =>
          let p := parseCheckEnv64 (ofBytes x.data.toList)
          (addr64ToAddress p.ctx.binding, canonicalAddrSetOn64 tbl p.root,
            optAddr64Set (canonicalAddrSetOn64 tbl) p.ctx.axioms)
      | none => _) = _
    rw [hfind]
    simp only [pred, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
    have hEq := hB.no_collision hmem' hmem (hp'.1.trans hhash.symm)
    rw [hEq]; rfl

private theorem canonicalStmtOfDigestOn64_eq {tbl : List ByteArray} (hB : B2M16BindingOn tbl)
    {bs : List UInt8} {stmt} (hmem : baOf bs ∈ tbl)
    (hclaim : canonicalClaimStmtOn64 tbl (ofBytes bs) = some stmt) :
    canonicalStmtOfDigestOn64 tbl (b2m16KeyDigest bs) = stmt := by
  unfold canonicalStmtOfDigestOn64
  let pred : ByteArray → Bool := fun ba =>
    (canonicalClaimStmtOn64 tbl (ofBytes ba.data.toList)).isSome &&
    decide (b2m16KeyDigest ba.data.toList = b2m16KeyDigest bs)
  have hp : pred (baOf bs) = true := by simp [pred, hclaim]
  obtain ⟨ba', hfind, hmem', hp'⟩ := list_find_some_of_mem pred hmem hp
  change (match tbl.find? pred with
    | some ba => (canonicalClaimStmtOn64 tbl (ofBytes ba.data.toList)).getD _
    | none => _) = _
  rw [hfind]
  simp only [pred, Bool.and_eq_true, decide_eq_true_eq] at hp'
  have hEq := hB.no_keyDigest_collision hmem' hmem hp'.2
  rw [hEq]; change (canonicalClaimStmtOn64 tbl (ofBytes bs)).getD _ = stmt
  rw [hclaim]; rfl

private theorem parseCheckEnv64_hdr {s : ByteList} (h : (parseCheckEnv64 s).ok = 1) :
    (readU8 s).val = 229 ∧ (readU8 (readU8 s).rest).val = 4 ∧
    ((readU8 (readU8 (readU8 s).rest).rest).val = 3 ∨
     (readU8 (readU8 (readU8 s).rest).rest).val = 4 ∨
     (readU8 (readU8 (readU8 s).rest).rest).val = 5) := by
  unfold parseCheckEnv64 at h; dsimp only at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, not_or, not_ne_iff] at h1 h2 h3
  refine ⟨h1.2, h2.2, ?_⟩
  by_contra hc; exact h3.2 (by omega)

private theorem parseCheck64_hdr {s : ByteList} (h : (parseCheck64 s).ok = 1) :
    (readU8 s).val = 228 ∧ (readU8 (readU8 s).rest).val = 4 ∧
    ((readU8 (readU8 (readU8 s).rest).rest).val = 3 ∨
     (readU8 (readU8 (readU8 s).rest).rest).val = 4) := by
  unfold parseCheck64 at h; dsimp only at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, not_or, not_ne_iff] at h1 h2 h3
  refine ⟨h1.2, h2.2, ?_⟩
  by_contra hc; exact h3.2 (by omega)

private theorem parseRange64_hdr {s : ByteList} (h : (parseRange64 s).ok = 1) :
    (readU8 s).val = 82 := by
  unfold parseRange64 at h; dsimp only at h
  split at h; · cases h
  rename_i h1
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at h1
  exact h1.2

private theorem parseBinding64_hdr {s : ByteList} (h : (parseBinding64 s).ok = 1) :
    (readU8 s).val = 232 ∧ (readU8 (readU8 s).rest).val = 2 := by
  unfold parseBinding64 at h; dsimp only at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  simp at h1 h2
  exact ⟨h1.2, h2.2⟩

private theorem parseCatalog64_hdr {s : ByteList} (h : (parseCatalog64 s).ok = 1) :
    (readU8 s).val = 232 ∧ (readU8 (readU8 s).rest).val = 0 := by
  unfold parseCatalog64 at h; dsimp only at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  simp at h1 h2
  exact ⟨h1.2, h2.2⟩

private theorem parseDynamicLink64_hdr {s : ByteList} (h : (parseDynamicLink64 s).ok = 1) :
    (readU8 s).val = 232 ∧ (readU8 (readU8 s).rest).val = 13 := by
  unfold parseDynamicLink64 at h
  by_cases h1 : ((readU8 s).ok == 0 || (readU8 s).val != 232) = true
  · simp [h1] at h
  · simp only [h1] at h
    by_cases h2 : ((readU8 (readU8 s).rest).ok == 0 || (readU8 (readU8 s).rest).val != 13) = true
    · simp [h2] at h
    · simp at h1 h2; exact ⟨h1.2, h2.2⟩

private theorem parseEvalAssumed64_hdr {s : ByteList} (h : (parseEvalAssumed64 s).ok = 1) :
    ((readU8 s).val = 228 ∨ (readU8 s).val = 229) ∧
    (readU8 (readU8 s).rest).val = 4 ∧
    ((readU8 (readU8 (readU8 s).rest).rest).val = 10 ∨
     (readU8 (readU8 (readU8 s).rest).rest).val = 11 ∨
     (readU8 (readU8 (readU8 s).rest).rest).val = 12 ∨
     (readU8 (readU8 (readU8 s).rest).rest).val = 13 ∨
     (readU8 (readU8 (readU8 s).rest).rest).val = 16 ∨
     (readU8 (readU8 (readU8 s).rest).rest).val = 17) := by
  unfold parseEvalAssumed64 at h; dsimp only at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  split at h; · cases h
  rename_i h4
  simp at h1 h2 h4
  exact ⟨by have := h1.2; omega, h2.2, by omega⟩

private theorem parseEvalDischargeOut64_hdr {s : ByteList} {t c0 : Nat}
    (h : (parseEvalDischargeOut64 s t c0).ok = 1) :
    (c0 = 10 ∨ c0 = 11 ∨ c0 = 12 ∨ c0 = 13 ∨ c0 = 16 ∨ c0 = 17) ∧
    (readU8 s).val = t ∧
    (readU8 (readU8 s).rest).val = 4 ∧
    (parseEvalDischargeOut64 s t c0).ctx.validator = (readU8 (readU8 (readU8 s).rest).rest).val ∧
    ((c0 = 10 ∨ c0 = 12 ∨ c0 = 16) →
      ((readU8 (readU8 (readU8 s).rest).rest).val = 12 ∨
       (readU8 (readU8 (readU8 s).rest).rest).val = 14 ∨
       (readU8 (readU8 (readU8 s).rest).rest).val = 16) ∧
      parseEvalDischargeOut64 s t 10 = parseEvalDischargeOut64 s t c0) ∧
    ((c0 = 11 ∨ c0 = 13 ∨ c0 = 17) →
      ((readU8 (readU8 (readU8 s).rest).rest).val = 13 ∨
       (readU8 (readU8 (readU8 s).rest).rest).val = 15 ∨
       (readU8 (readU8 (readU8 s).rest).rest).val = 17) ∧
      parseEvalDischargeOut64 s t 11 = parseEvalDischargeOut64 s t c0) := by
  unfold parseEvalDischargeOut64 at h ⊢; dsimp only at h ⊢
  split at h; · cases h
  rename_i hc0; rw [ite_eq_right hc0]
  have hc0C : c0 = 10 ∨ c0 = 11 ∨ c0 = 12 ∨ c0 = 13 ∨ c0 = 16 ∨ c0 = 17 := by
    simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hc0
    by_contra hc; exact hc0 (by omega)
  split at h; · cases h
  rename_i h1; rw [ite_eq_right h1]
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at h1
  split at h; · cases h
  rename_i h2; rw [ite_eq_right h2]
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at h2
  split at h; · cases h
  rename_i h3; rw [ite_eq_right h3]
  have h1f : ((readU8 s).ok == 0 || (readU8 s).val != t) = false := by
    simp [beq_false_of_ne h1.1, h1.2]
  have h2f : ((readU8 (readU8 s).rest).ok == 0 || (readU8 (readU8 s).rest).val != 4) = false := by
    simp [beq_false_of_ne h2.1, h2.2]
  have h3f : ((readU8 (readU8 (readU8 s).rest).rest).ok == 0) = false := by
    simpa [Bool.eq_false_iff] using h3
  cases hr1 : readAddr64 (readU8 (readU8 (readU8 s).rest).rest).rest with
  | none => rw [hr1] at h; cases h
  | some p1 =>
    rcases p1 with ⟨spec, s1⟩; rw [hr1] at h; dsimp only at h ⊢
    cases hr2 : readAddr64 s1 with
    | none => rw [hr2] at h; cases h
    | some p2 =>
      rcases p2 with ⟨binding, s2⟩; rw [hr2] at h; dsimp only at h ⊢
      cases hr3 : readOptAddr64 s2 with
      | none => rw [hr3] at h; cases h
      | some p3 =>
        rcases p3 with ⟨ax, s3⟩; rw [hr3] at h; dsimp only at h ⊢
        cases hr4 : readAddr64 s3 with
        | none => rw [hr4] at h; cases h
        | some p4 =>
          rcases p4 with ⟨target, s4⟩; rw [hr4] at h; dsimp only at h ⊢
          cases hr5 : readOptAddr64 s4 with
          | none => rw [hr5] at h; cases h
          | some p5 =>
            rcases p5 with ⟨asm, s5⟩; rw [hr5] at h; dsimp only at h ⊢
            set ov := (readU8 (readU8 (readU8 s).rest).rest).val
            set ba := if (c0 == 10 || c0 == 12 || c0 == 16) = true then 0 else 1
            have hba0 : ∀ (he : c0 = 10 ∨ c0 = 12 ∨ c0 = 16), ba = 0 := fun he => by
              rcases he with rfl | rfl | rfl <;> rfl
            have hba1 : ∀ (ho : c0 = 11 ∨ c0 = 13 ∨ c0 = 17), ba = 1 := fun ho => by
              rcases ho with rfl | rfl | rfl <;> rfl
            by_cases hlv : (ov == 12 + ba) = true
            · rw [ite_eq_left hlv] at h ⊢
              by_cases hbad : (c0 == 16 + ba) = true
              · rw [ite_eq_left hbad] at h; cases h
              · rw [ite_eq_right hbad] at h ⊢
                cases hr6 : readOptAddr64 s5 with
                | none => rw [hr6] at h; cases h
                | some p6 =>
                  rcases p6 with ⟨evOpt, s6⟩; rw [hr6] at h; dsimp only at h ⊢
                  cases hr7 : readAddr64 s6 with
                  | none => rw [hr7] at h; cases h
                  | some p7 =>
                    rcases p7 with ⟨lnk, stop⟩; rw [hr7] at h
                    cases stop with
                    | cons _ _ => cases h
                    | nil =>
                      simp only [beq_iff_eq] at hlv
                      refine ⟨hc0C, h1.2, h2.2, rfl, ?_, ?_⟩
                      · intro he; have hb0 := hba0 he; rw [hb0] at hlv
                        exact ⟨.inl hlv, by simp [h1f, h2f, h3f, ov, hlv]⟩
                      · intro ho; have hb1 := hba1 ho; rw [hb1] at hlv
                        exact ⟨.inl hlv, by simp [h1f, h2f, h3f, ov, hlv]⟩
            · rw [ite_eq_right hlv] at h ⊢
              by_cases hclv : (c0 == 12 + ba) = true
              · rw [ite_eq_left hclv] at h; cases h
              · rw [ite_eq_right hclv] at h ⊢
                by_cases hmp : (ov == 16 + ba) = true
                · rw [ite_eq_left hmp] at h ⊢
                  cases hr6 : readAddr64 s5 with
                  | none => rw [hr6] at h; cases h
                  | some p6 =>
                    rcases p6 with ⟨ev, stop⟩; rw [hr6] at h
                    cases stop with
                    | cons _ _ => cases h
                    | nil =>
                      simp only [beq_iff_eq] at hmp
                      refine ⟨hc0C, h1.2, h2.2, rfl, ?_, ?_⟩
                      · intro he; have hb0 := hba0 he; rw [hb0] at hmp
                        exact ⟨.inr (.inr hmp), by simp [h1f, h2f, h3f, ov, hmp]⟩
                      · intro ho; have hb1 := hba1 ho; rw [hb1] at hmp
                        exact ⟨.inr (.inr hmp), by simp [h1f, h2f, h3f, ov, hmp]⟩
                · rw [ite_eq_right hmp] at h ⊢
                  by_cases hmf : (ov == 14 + ba) = true
                  · rw [ite_eq_left hmf] at h ⊢
                    cases s5 with
                    | cons _ _ => cases h
                    | nil =>
                      simp only [beq_iff_eq] at hmf
                      refine ⟨hc0C, h1.2, h2.2, rfl, ?_, ?_⟩
                      · intro he; have hb0 := hba0 he; rw [hb0] at hmf
                        exact ⟨.inr (.inl hmf), by simp [h1f, h2f, h3f, ov, hmf]⟩
                      · intro ho; have hb1 := hba1 ho; rw [hb1] at hmf
                        exact ⟨.inr (.inl hmf), by simp [h1f, h2f, h3f, ov, hmf]⟩
                  · rw [ite_eq_right hmf] at h; cases h

private theorem evalAssumed64_agrees_dischargeOut64 {s : ByteList} {t c0 : Nat}
    (hEA : (parseEvalAssumed64 s).ok = 1)
    (hED : (parseEvalDischargeOut64 s t c0).ok = 1) :
    let pA := parseEvalAssumed64 s
    let pD := parseEvalDischargeOut64 s t c0
    pA.tag = t ∧ pA.ctx = pD.ctx ∧ pA.target = pD.target ∧
    pA.assumptions = pD.assumptions ∧
    pD.evalOpt = some pA.evalRoot ∧ pD.linkedOpt = pA.linked := by
  dsimp only
  unfold parseEvalAssumed64 at hEA ⊢
  unfold parseEvalDischargeOut64 at hED ⊢
  dsimp only at hEA hED ⊢
  split at hED; · cases hED
  rename_i hc0; rw [ite_eq_right hc0]
  split at hEA; · cases hEA
  rename_i h1a; rw [ite_eq_right h1a]
  split at hED; · cases hED
  rename_i h1d; rw [ite_eq_right h1d]
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_ne_iff] at h1d
  split at hEA; · cases hEA
  rename_i h2a; rw [ite_eq_right h2a]
  split at hED; · cases hED
  rename_i h2d; rw [ite_eq_right h2d]
  split at hEA; · cases hEA
  rename_i h3a; rw [ite_eq_right h3a]
  split at hED; · cases hED
  rename_i h3d; rw [ite_eq_right h3d]
  split at hEA; · cases hEA
  rename_i h4a; rw [ite_eq_right h4a]
  cases hr1 : readAddr64 (readU8 (readU8 (readU8 s).rest).rest).rest with
  | none => rw [hr1] at hEA; cases hEA
  | some p1 =>
    rcases p1 with ⟨spec, s1⟩; rw [hr1] at hEA hED; dsimp only at hEA hED ⊢
    cases hr2 : readAddr64 s1 with
    | none => rw [hr2] at hEA; cases hEA
    | some p2 =>
      rcases p2 with ⟨binding, s2⟩; rw [hr2] at hEA hED; dsimp only at hEA hED ⊢
      cases hr3 : readOptAddr64 s2 with
      | none => rw [hr3] at hEA; cases hEA
      | some p3 =>
        rcases p3 with ⟨ax, s3⟩; rw [hr3] at hEA hED; dsimp only at hEA hED ⊢
        cases hr4 : readAddr64 s3 with
        | none => rw [hr4] at hEA; cases hEA
        | some p4 =>
          rcases p4 with ⟨target, s4⟩; rw [hr4] at hEA hED; dsimp only at hEA hED ⊢
          cases hr5 : readOptAddr64 s4 with
          | none => rw [hr5] at hEA; cases hEA
          | some p5 =>
            rcases p5 with ⟨asm, s5⟩; rw [hr5] at hEA hED; dsimp only at hEA hED ⊢
            set ov := (readU8 (readU8 (readU8 s).rest).rest).val
            set ba := if (c0 == 10 || c0 == 12 || c0 == 16) = true then 0 else 1
            have hba01 : ba = 0 ∨ ba = 1 := by simp only [ba]; split_ifs <;> simp
            by_cases h1213 : (ov == 12 || ov == 13) = true
            · rw [ite_eq_left h1213] at hEA ⊢
              cases hr6 : readOptAddr64 s5 with
              | none => rw [hr6] at hEA; cases hEA
              | some p6 =>
                rcases p6 with ⟨evOpt, s6⟩; rw [hr6] at hEA
                cases evOpt with
                | none => cases hEA
                | some evalRoot =>
                  dsimp only at hEA ⊢
                  cases hr7 : readAddr64 s6 with
                  | none => rw [hr7] at hEA; cases hEA
                  | some p7 =>
                    rcases p7 with ⟨lnk, stop⟩; rw [hr7] at hEA
                    cases stop with
                    | cons _ _ => cases hEA
                    | nil =>
                      by_cases hlv : (ov == 12 + ba) = true
                      · rw [ite_eq_left hlv] at hED ⊢
                        by_cases hbad : (c0 == 16 + ba) = true
                        · rw [ite_eq_left hbad] at hED; cases hED
                        · rw [ite_eq_right hbad] at hED ⊢
                          exact ⟨h1d.2, rfl, rfl, rfl, rfl, rfl⟩
                      · rw [ite_eq_right hlv] at hED
                        split at hED; · cases hED
                        have hov1213 : ov = 12 ∨ ov = 13 := by
                          simpa [Bool.or_eq_true, beq_iff_eq] using h1213
                        have hne16 : (ov == 16 + ba) = false := by
                          simp only [beq_eq_false_iff_ne]
                          rcases hov1213 with h | h <;> rcases hba01 with hb | hb <;> omega
                        have hne14 : (ov == 14 + ba) = false := by
                          simp only [beq_eq_false_iff_ne]
                          rcases hov1213 with h | h <;> rcases hba01 with hb | hb <;> omega
                        simp [hne16, hne14] at hED
            · rw [ite_eq_right h1213] at hEA ⊢
              cases hr6 : readAddr64 s5 with
              | none => rw [hr6] at hEA; cases hEA
              | some p6 =>
                rcases p6 with ⟨evalRoot, stop⟩; rw [hr6] at hEA
                cases stop with
                | cons _ _ => cases hEA
                | nil =>
                  have hovNe1213 : ov ≠ 12 ∧ ov ≠ 13 := by
                    simpa [Bool.or_eq_true, beq_iff_eq, not_or] using h1213
                  have hne12 : (ov == 12 + ba) = false := by
                    simp only [beq_eq_false_iff_ne]
                    rcases hba01 with hb | hb <;> omega
                  rw [ite_eq_right (by simp [hne12])] at hED ⊢
                  by_cases hclv : (c0 == 12 + ba) = true
                  · rw [ite_eq_left hclv] at hED; cases hED
                  · rw [ite_eq_right hclv] at hED ⊢
                    by_cases hmp : (ov == 16 + ba) = true
                    · rw [ite_eq_left hmp] at hED ⊢
                      exact ⟨h1d.2, rfl, rfl, rfl, rfl, rfl⟩
                    · rw [ite_eq_right hmp] at hED
                      have hovC : ov = 10 ∨ ov = 11 ∨ ov = 12 ∨ ov = 13 ∨ ov = 16 ∨ ov = 17 := by
                        simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h4a
                        by_contra hc; exact h4a (by omega)
                      have hne14 : (ov == 14 + ba) = false := by
                        simp only [beq_eq_false_iff_ne]
                        rcases hovC with h | h | h | h | h | h <;>
                          rcases hba01 with hb | hb <;> omega
                      simp [hne14] at hED

/-- **Constructive Inhabitation of `AggrTreeWireStmts64` (`canonicalAggrDecodersOn64_wireStmts`):**
Under finite-domain `B2M16BindingOn tbl`, `canonicalAggrDecodersOn64 tbl` satisfies all 8
wire-format agreement fields of `AggrTreeWireStmts64 tbl`. -/
theorem canonicalAggrDecodersOn64_wireStmts {tbl : List ByteArray} (hB : B2M16BindingOn tbl) :
    AggrTreeWireStmts64 tbl (canonicalAggrDecodersOn64 tbl) where
  stmt_checkEnv := by
    intro bs hok hmem
    refine canonicalStmtOfDigestOn64_eq hB hmem ?_
    unfold canonicalClaimStmtOn64
    simp only [hok, beq_self_eq_true, ↓reduceIte]; rfl
  stmt_check := by
    intro bs hok hmem
    obtain ⟨h228, _⟩ := parseCheck64_hdr hok
    have hnoCE : (parseCheckEnv64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheckEnv64_hdr h).1; omega
    refine canonicalStmtOfDigestOn64_eq hB hmem ?_
    unfold canonicalClaimStmtOn64
    simp only [beq_false_of_ne hnoCE, Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl
  stmt_range := by
    intro bs hok hmem
    have h82 := parseRange64_hdr hok
    have hnoCE : (parseCheckEnv64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheckEnv64_hdr h).1; omega
    have hnoC : (parseCheck64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheck64_hdr h).1; omega
    refine canonicalStmtOfDigestOn64_eq hB hmem ?_
    unfold canonicalClaimStmtOn64
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, Bool.false_eq_true, ↓reduceIte,
      hok, beq_self_eq_true]; rfl
  stmt_binding := by
    intro bs hok hmem
    obtain ⟨h232, _⟩ := parseBinding64_hdr hok
    have hnoCE : (parseCheckEnv64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheckEnv64_hdr h).1; omega
    have hnoC : (parseCheck64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheck64_hdr h).1; omega
    have hnoR : (parseRange64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := parseRange64_hdr h; omega
    refine canonicalStmtOfDigestOn64_eq hB hmem ?_
    unfold canonicalClaimStmtOn64
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]
  stmt_catalog := by
    intro bs hok hmem
    obtain ⟨h232, hb1⟩ := parseCatalog64_hdr hok
    have hnoCE : (parseCheckEnv64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheckEnv64_hdr h).1; omega
    have hnoC : (parseCheck64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheck64_hdr h).1; omega
    have hnoR : (parseRange64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := parseRange64_hdr h; omega
    have hnoB : (parseBinding64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseBinding64_hdr h).2; omega
    refine canonicalStmtOfDigestOn64_eq hB hmem ?_
    unfold canonicalClaimStmtOn64
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      beq_false_of_ne hnoB, Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl
  stmt_dynamicLink := by
    intro bs hok hmem
    obtain ⟨h232, hb1⟩ := parseDynamicLink64_hdr hok
    have hnoCE : (parseCheckEnv64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheckEnv64_hdr h).1; omega
    have hnoC : (parseCheck64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCheck64_hdr h).1; omega
    have hnoR : (parseRange64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := parseRange64_hdr h; omega
    have hnoB : (parseBinding64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseBinding64_hdr h).2; omega
    have hnoCat : (parseCatalog64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCatalog64_hdr h).2; omega
    refine canonicalStmtOfDigestOn64_eq hB hmem ?_
    unfold canonicalClaimStmtOn64
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      beq_false_of_ne hnoB, beq_false_of_ne hnoCat, Bool.false_eq_true, ↓reduceIte,
      hok, beq_self_eq_true]; rfl
  stmt_evalAssumed := by
    intro bs hok hmem
    obtain ⟨htag, _, hval⟩ := parseEvalAssumed64_hdr hok
    have hnoCE : (parseCheckEnv64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have h345 := (parseCheckEnv64_hdr h).2.2
      rcases hval with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases h345 with h2 | h2 | h2 <;> omega
    have hnoC : (parseCheck64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have h34 := (parseCheck64_hdr h).2.2
      rcases hval with h1 | h1 | h1 | h1 | h1 | h1 <;> rcases h34 with h2 | h2 <;> omega
    have hnoR : (parseRange64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := parseRange64_hdr h; rcases htag with h1 | h1 <;> omega
    have hnoB : (parseBinding64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseBinding64_hdr h).1; rcases htag with h1 | h1 <;> omega
    have hnoCat : (parseCatalog64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCatalog64_hdr h).1; rcases htag with h1 | h1 <;> omega
    have hnoDL : (parseDynamicLink64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseDynamicLink64_hdr h).1; rcases htag with h1 | h1 <;> omega
    refine canonicalStmtOfDigestOn64_eq hB hmem ?_
    unfold canonicalClaimStmtOn64
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      beq_false_of_ne hnoB, beq_false_of_ne hnoCat, beq_false_of_ne hnoDL,
      Bool.false_eq_true, ↓reduceIte, hok, beq_self_eq_true]; rfl
  stmt_evalDischargeOut := by
    intro bs t c0 ht228 hok hmem
    obtain ⟨hc0, htag, _, _, hparEven, hparOdd⟩ := parseEvalDischargeOut64_hdr hok
    have hvalGe10 : (readU8 (readU8 (readU8 (ofBytes bs)).rest).rest).val ≥ 10 := by
      rcases hc0 with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hparEven (.inl rfl)).1 with h | h | h <;> omega
      · rcases (hparOdd (.inl rfl)).1 with h | h | h <;> omega
      · rcases (hparEven (.inr (.inl rfl))).1 with h | h | h <;> omega
      · rcases (hparOdd (.inr (.inl rfl))).1 with h | h | h <;> omega
      · rcases (hparEven (.inr (.inr rfl))).1 with h | h | h <;> omega
      · rcases (hparOdd (.inr (.inr rfl))).1 with h | h | h <;> omega
    have hnoCE : (parseCheckEnv64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have h345 := (parseCheckEnv64_hdr h).2.2; rcases h345 with h2 | h2 | h2 <;> omega
    have hnoC : (parseCheck64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have h34 := (parseCheck64_hdr h).2.2; rcases h34 with h2 | h2 <;> omega
    have hnoR : (parseRange64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := parseRange64_hdr h; rcases ht228 with rfl | rfl <;> omega
    have hnoB : (parseBinding64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseBinding64_hdr h).1; rcases ht228 with rfl | rfl <;> omega
    have hnoCat : (parseCatalog64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseCatalog64_hdr h).1; rcases ht228 with rfl | rfl <;> omega
    have hnoDL : (parseDynamicLink64 (ofBytes bs)).ok ≠ 1 := fun h => by
      have := (parseDynamicLink64_hdr h).1; rcases ht228 with rfl | rfl <;> omega
    refine canonicalStmtOfDigestOn64_eq hB hmem ?_
    unfold canonicalClaimStmtOn64
    simp only [beq_false_of_ne hnoCE, beq_false_of_ne hnoC, beq_false_of_ne hnoR,
      beq_false_of_ne hnoB, beq_false_of_ne hnoCat, beq_false_of_ne hnoDL,
      Bool.false_eq_true, ↓reduceIte]
    by_cases hEA : (parseEvalAssumed64 (ofBytes bs)).ok = 1
    · simp only [hEA, beq_self_eq_true, ↓reduceIte]
      obtain ⟨ht, hctx, htgt, hasm, hev, hlnk⟩ := evalAssumed64_agrees_dischargeOut64 hEA hok
      rw [ht, hctx, htgt, hasm, hev, hlnk]; rfl
    · simp only [beq_false_of_ne hEA, Bool.false_eq_true, ↓reduceIte, htag]
      have hno10_of_odd : ∀ (ho : c0 = 11 ∨ c0 = 13 ∨ c0 = 17),
          (parseEvalDischargeOut64 (ofBytes bs) t 10).ok ≠ 1 := fun ho h10 => by
        obtain ⟨hoddV, _⟩ := hparOdd ho
        obtain ⟨_, _, _, _, hev10, _⟩ := parseEvalDischargeOut64_hdr h10
        rcases (hev10 (.inl rfl)).1 with h1 | h1 | h1 <;>
          rcases hoddV with h2 | h2 | h2 <;> omega
      rcases hc0 with rfl | rfl | rfl | rfl | rfl | rfl
      · simp only [hok, beq_self_eq_true, ↓reduceIte]; rfl
      · simp only [beq_false_of_ne (hno10_of_odd (.inl rfl)), Bool.false_eq_true, ↓reduceIte,
          hok, beq_self_eq_true]; rfl
      · rw [(hparEven (.inr (.inl rfl))).2]
        simp only [hok, beq_self_eq_true, ↓reduceIte]; rfl
      · rw [(hparOdd (.inr (.inl rfl))).2]
        simp only [beq_false_of_ne (hno10_of_odd (.inr (.inl rfl))), Bool.false_eq_true, ↓reduceIte,
          hok, beq_self_eq_true]; rfl
      · rw [(hparEven (.inr (.inr rfl))).2]
        simp only [hok, beq_self_eq_true, ↓reduceIte]; rfl
      · rw [(hparOdd (.inr (.inr rfl))).2]
        simp only [beq_false_of_ne (hno10_of_odd (.inr (.inr rfl))), Bool.false_eq_true, ↓reduceIte,
          hok, beq_self_eq_true]; rfl

/-! ### Witness-local Merkle decoder predicates -/

/-- Canonical-tree faithfulness hypothesis matching `AggrTreeCommitments64.addrSet_canonical`. -/
def CanonicalAddrSetSound (preTbl : List ByteArray)
    (S : Addr64 → (_root_.Address → Prop)) : Prop :=
  ∀ {r bs}, (aggrCheckCanonicalTree64 r bs).ok = 1 →
    PreimagesIn (aggrCanonicalTreePreimages64 (aggrCheckCanonicalTree64 r bs).val) preTbl →
    ∀ x, S r x ↔ ∃ d ∈ (aggrCheckCanonicalTree64 r bs).val, addr64ToAddress d = x

/-- Structural node-hash soundness hypothesis matching `AggrTreeCommitments64.addrSet_nodeHash`. -/
def NodeHashAddrSetSound (preTbl : List ByteArray)
    (S : Addr64 → (_root_.Address → Prop)) : Prop :=
  ∀ {l r x}, aggrNodePreimage64 l r ∈ preTbl → (S (aggrNodeHash64 l r) x ↔ S l x ∨ S r x)

/-- Merkle inclusion-path soundness hypothesis matching `AggrTreeCommitments64.addrSet_merklePath`. -/
def MerklePathAddrSetSound (preTbl : List ByteArray)
    (S : Addr64 → (_root_.Address → Prop)) : Prop :=
  ∀ {r d}, aggrLeafPreimage64 d ∈ preTbl →
    AggrMerklePathToOn64 preTbl r (aggrLeafHash64 d) → S r (addr64ToAddress d)

/-- Any `AggrTreeCommitments64 preTbl dec` supplies all three decoder soundness predicates. -/
theorem addrSetSound_of_commitments {preTbl : List ByteArray}
    {dec : AggrTreeDecoders64} (com : AggrTreeCommitments64 preTbl dec) :
    CanonicalAddrSetSound preTbl dec.addrSet ∧
    NodeHashAddrSetSound preTbl dec.addrSet ∧
    MerklePathAddrSetSound preTbl dec.addrSet :=
  ⟨com.addrSet_canonical, com.addrSet_nodeHash, com.addrSet_merklePath⟩

/-- Under `B2M16BindingOn preTbl`, `canonicalAddrSetOn64 preTbl` satisfies all three decoder
soundness predicates. -/
theorem canonicalAddrSetOn64_sound {preTbl : List ByteArray} (hB : B2M16BindingOn preTbl) :
    CanonicalAddrSetSound preTbl (canonicalAddrSetOn64 preTbl) ∧
    NodeHashAddrSetSound preTbl (canonicalAddrSetOn64 preTbl) ∧
    MerklePathAddrSetSound preTbl (canonicalAddrSetOn64 preTbl) :=
  addrSetSound_of_commitments (canonicalAggrDecodersOn64_commitments hB)

/-- Wrapper around `Refine.Aggregation.axiomsMerge_sound` taking `axiomMergePreimages64`. -/
theorem axiomsMerge_sound_of_preimages {preTbl : List ByteArray}
    {S : Addr64 → (_root_.Address → Prop)} (hCan : CanonicalAddrSetSound preTbl S)
    {l r o : Option Addr64} {tl tr to_ : List UInt8}
    (hsub : PreimagesIn (axiomMergePreimages64 tl tr to_) preTbl)
    (hok : aggrAssertAxiomsMerge64 l r o (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) :
    _root_.Aggr.AxiomMergeRel (optAddr64Set S l) (optAddr64Set S r) (optAddr64Set S o) :=
  axiomsMerge_sound hCan
    (preimagesIn_append_left (preimagesIn_append_left hsub))
    (preimagesIn_append_right (preimagesIn_append_left hsub))
    (preimagesIn_append_right hsub)
    hok

/-! ## Section 3: Packing `PairFlatRel` and `PairStructuralRel` into pair witnesses -/

/-- Pack `FixedShapesSpec.PairFlatRel l r o` into parsed validity and a valid
`Refine.Aggregation.FlatPairWitness` (with unused optional-tree and short-circuited axiom-merge
bytes normalized to `[]`). -/
theorem pairFlatRel_witness {l r o : List UInt8} (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO := by
  obtain ⟨okL, okR, okO, sbLR, sbLO, ⟨tl, tr, to_, hax⟩,
    tLS, tRS, tLA, tRA, tOS, tOA, SL, SR, AL, AR, SO, AO,
    hLS, hRS, hLA, hRA, hOS, hOA, hdL, hdR, hdu, hdf⟩ := h
  set pL := parseCheckEnv64 (ofBytes l)
  set pR := parseCheckEnv64 (ofBytes r)
  set pO := parseCheckEnv64 (ofBytes o)
  set nAx := normAxiomMergeBytes64 pL.ctx.axioms pR.ctx.axioms tl tr to_
  refine ⟨okL, okR, okO,
    { leftAxBytes := nAx.1
      rightAxBytes := nAx.2.1
      outAxBytes := nAx.2.2
      leftSubjBytes := tLS
      rightSubjBytes := tRS
      leftAsmBytes := normOptTreeBytes64 pL.assumptions tLA
      rightAsmBytes := normOptTreeBytes64 pR.assumptions tRA
      outSubjBytes := tOS
      outAsmBytes := normOptTreeBytes64 pO.assumptions tOA
      leftSubjects := SL
      rightSubjects := SR
      leftAssumptions := AL
      rightAssumptions := AR
      outSubjects := SO
      outAssumptions := AO }, ?_⟩
  exact
    { sameBaseLR := sbLR
      sameBaseLO := sbLO
      axiomsMerge := assertAxiomsMerge64_norm hax
      leftSubj := hLS
      rightSubj := hRS
      leftAsm := checkOptionalTree64_normOptTreeBytes64 hLA
      rightAsm := checkOptionalTree64_normOptTreeBytes64 hRA
      outSubj := hOS
      outAsm := checkOptionalTree64_normOptTreeBytes64 hOA
      disjointL := hdL
      disjointR := hdR
      disjointUnion := hdu
      diff := hdf }

/-- Unpack parsed validity and a valid `FlatPairWitness` back to `FixedShapesSpec.PairFlatRel`. -/
theorem pairFlatRel_of_witness {l r o : List UInt8}
    (okL : (parseCheckEnv64 (ofBytes l)).ok = 1)
    (okR : (parseCheckEnv64 (ofBytes r)).ok = 1)
    (okO : (parseCheckEnv64 (ofBytes o)).ok = 1)
    {w : FlatPairWitness}
    (hv : w.Valid (parseCheckEnv64 (ofBytes l))
      (parseCheckEnv64 (ofBytes r)) (parseCheckEnv64 (ofBytes o))) :
    FixedShapesSpec.PairFlatRel l r o :=
  ⟨okL, okR, okO, hv.sameBaseLR, hv.sameBaseLO,
    ⟨w.leftAxBytes, w.rightAxBytes, w.outAxBytes, hv.axiomsMerge⟩,
    w.leftSubjBytes, w.rightSubjBytes, w.leftAsmBytes, w.rightAsmBytes,
    w.outSubjBytes, w.outAsmBytes,
    w.leftSubjects, w.rightSubjects, w.leftAssumptions, w.rightAssumptions,
    w.outSubjects, w.outAssumptions,
    hv.leftSubj, hv.rightSubj, hv.leftAsm, hv.rightAsm, hv.outSubj, hv.outAsm,
    hv.disjointL, hv.disjointR, hv.disjointUnion, hv.diff⟩

/-- Exact equivalence between `FixedShapesSpec.PairFlatRel` and parsed validity plus a valid
`Refine.Aggregation.FlatPairWitness`. -/
theorem pairFlatRel_iff_witness {l r o : List UInt8} :
    FixedShapesSpec.PairFlatRel l r o ↔
      let pL := parseCheckEnv64 (ofBytes l)
      let pR := parseCheckEnv64 (ofBytes r)
      let pO := parseCheckEnv64 (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      ∃ w : FlatPairWitness, w.Valid pL pR pO :=
  ⟨pairFlatRel_witness, fun ⟨okL, okR, okO, _, hv⟩ => pairFlatRel_of_witness okL okR okO hv⟩

/-- Pack `FixedShapesSpec.PairStructuralRel l r o` into parsed validity and a valid
`Refine.Aggregation.StructuralPairWitness` (with unused optional-tree and short-circuited
axiom-merge bytes normalized to `[]`). -/
theorem pairStructuralRel_witness {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO := by
  obtain ⟨okL, okR, okO, sbLR, sbLO, ⟨tl, tr, to_, hax⟩,
    hne, hout, tLA, tRA, tOA, AL, AR, AO, paths, hLA, hRA, hOA, hsd⟩ := h
  set pL := parseCheckEnv64 (ofBytes l)
  set pR := parseCheckEnv64 (ofBytes r)
  set pO := parseCheckEnv64 (ofBytes o)
  set nAx := normAxiomMergeBytes64 pL.ctx.axioms pR.ctx.axioms tl tr to_
  refine ⟨okL, okR, okO,
    { leftAxBytes := nAx.1
      rightAxBytes := nAx.2.1
      outAxBytes := nAx.2.2
      leftAsmBytes := normOptTreeBytes64 pL.assumptions tLA
      rightAsmBytes := normOptTreeBytes64 pR.assumptions tRA
      outAsmBytes := normOptTreeBytes64 pO.assumptions tOA
      leftAssumptions := AL
      rightAssumptions := AR
      outAssumptions := AO
      paths := paths }, ?_⟩
  exact
    { sameBaseLR := sbLR
      sameBaseLO := sbLO
      axiomsMerge := assertAxiomsMerge64_norm hax
      rootsNe := hne
      outRootEq := hout
      leftAsm := checkOptionalTree64_normOptTreeBytes64 hLA
      rightAsm := checkOptionalTree64_normOptTreeBytes64 hRA
      outAsm := checkOptionalTree64_normOptTreeBytes64 hOA
      diff := hsd }

/-- Unpack parsed validity and a valid `StructuralPairWitness` back to
`FixedShapesSpec.PairStructuralRel`. -/
theorem pairStructuralRel_of_witness {l r o : List UInt8}
    (okL : (parseCheckEnv64 (ofBytes l)).ok = 1)
    (okR : (parseCheckEnv64 (ofBytes r)).ok = 1)
    (okO : (parseCheckEnv64 (ofBytes o)).ok = 1)
    {w : StructuralPairWitness}
    (hv : w.Valid (parseCheckEnv64 (ofBytes l))
      (parseCheckEnv64 (ofBytes r)) (parseCheckEnv64 (ofBytes o))) :
    FixedShapesSpec.PairStructuralRel l r o :=
  ⟨okL, okR, okO, hv.sameBaseLR, hv.sameBaseLO,
    ⟨w.leftAxBytes, w.rightAxBytes, w.outAxBytes, hv.axiomsMerge⟩,
    hv.rootsNe, hv.outRootEq,
    w.leftAsmBytes, w.rightAsmBytes, w.outAsmBytes,
    w.leftAssumptions, w.rightAssumptions, w.outAssumptions, w.paths,
    hv.leftAsm, hv.rightAsm, hv.outAsm, hv.diff⟩

/-- Exact equivalence between `FixedShapesSpec.PairStructuralRel` and parsed validity plus a valid
`Refine.Aggregation.StructuralPairWitness`. -/
theorem pairStructuralRel_iff_witness {l r o : List UInt8} :
    FixedShapesSpec.PairStructuralRel l r o ↔
      let pL := parseCheckEnv64 (ofBytes l)
      let pR := parseCheckEnv64 (ofBytes r)
      let pO := parseCheckEnv64 (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      ∃ w : StructuralPairWitness, w.Valid pL pR pO :=
  ⟨pairStructuralRel_witness, fun ⟨okL, okR, okO, _, hv⟩ => pairStructuralRel_of_witness okL okR okO hv⟩

/-- Context-base equality and validator domain `{3, 4, 5}` from `PairFlatRel`. -/
theorem pairFlatRel_contextBase {l r o : List UInt8} (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 4 ∨ pL.ctx.validator = 5) ∧
    pL.ctx.spec = pR.ctx.spec ∧ pL.ctx.binding = pR.ctx.binding ∧ pL.ctx.validator = pR.ctx.validator ∧
    pL.ctx.spec = pO.ctx.spec ∧ pL.ctx.binding = pO.ctx.binding ∧ pL.ctx.validator = pO.ctx.validator := by
  obtain ⟨okL, _, _, sbLR, sbLO, -⟩ := h
  obtain ⟨s1, b1, v1⟩ := sameContextBase64_eq sbLR
  obtain ⟨s2, b2, v2⟩ := sameContextBase64_eq sbLO
  exact ⟨parseCheckEnv64_validator_mem okL, s1, b1, v1, s2, b2, v2⟩

/-- Context-base equality and validator domain `{3, 4, 5}` from `PairStructuralRel`. -/
theorem pairStructuralRel_contextBase {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 4 ∨ pL.ctx.validator = 5) ∧
    pL.ctx.spec = pR.ctx.spec ∧ pL.ctx.binding = pR.ctx.binding ∧ pL.ctx.validator = pR.ctx.validator ∧
    pL.ctx.spec = pO.ctx.spec ∧ pL.ctx.binding = pO.ctx.binding ∧ pL.ctx.validator = pO.ctx.validator := by
  obtain ⟨okL, _, _, sbLR, sbLO, -⟩ := h
  obtain ⟨s1, b1, v1⟩ := sameContextBase64_eq sbLR
  obtain ⟨s2, b2, v2⟩ := sameContextBase64_eq sbLO
  exact ⟨parseCheckEnv64_validator_mem okL, s1, b1, v1, s2, b2, v2⟩

/-! ## Section 4: Address-level `JoinRel`, `StructuralJoinRel`, and `AxiomMergeRel` -/

/-- Pure `Addr64`-level `_root_.Aggr.JoinRel`, tree bounds, and disjointness from `PairFlatRel`
(zero collision assumptions). -/
theorem pairFlatRel_digestJoinRel {l r o : List UInt8} (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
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
recovering a valid `FlatPairWitness` whose 65/129-byte preimages discharge the join on any
enclosing preimage table `preTbl` and canonical-tree-sound decoder `S`. -/
theorem pairFlatRel_addrJoinRel {l r o : List UInt8} (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages, ba.size = 65 ∨ ba.size = 129) ∧
      ∀ {preTbl : List ByteArray} {S : Addr64 → (_root_.Address → Prop)},
        PreimagesIn w.preimages preTbl →
        CanonicalAddrSetSound preTbl S →
        _root_.Aggr.JoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv⟩ := pairFlatRel_witness h
  exact ⟨okL, okR, okO, w, hv, fun _ hba => w.preimages_size hba,
    fun hsub hCan => hv.addrJoinRel hCan hsub⟩

/-- Canonical `canonicalAddrSetOn64 preTbl` specialization of `pairFlatRel_addrJoinRel` driven
directly by `B2M16BindingOn preTbl`. -/
theorem pairFlatRel_canonical_addrJoinRel {l r o : List UInt8}
    (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO ∧
      ∀ {preTbl : List ByteArray},
        PreimagesIn w.preimages preTbl →
        B2M16BindingOn preTbl →
        let S := canonicalAddrSetOn64 preTbl
        _root_.Aggr.JoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv, _, hrel⟩ := pairFlatRel_addrJoinRel h
  exact ⟨okL, okR, okO, w, hv, fun hsub hB => hrel hsub (canonicalAddrSetOn64_sound hB).1⟩

/-- Pure `Addr64`-level discharge and optional-tree bounds from `PairStructuralRel`
(zero collision assumptions). -/
theorem pairStructuralRel_digestDischarge {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO ∧
      OptTreeBound pL.assumptions w.leftAssumptions ∧
      OptTreeBound pR.assumptions w.rightAssumptions ∧
      OptTreeBound pO.assumptions w.outAssumptions ∧
      pL.root ≠ pR.root ∧
      pO.root = aggrNodeHash64 pL.root pR.root ∧
      (∀ x ∈ w.leftAssumptions, x ∈ w.outAssumptions) ∧
      (∀ x ∈ w.rightAssumptions, x ∉ w.outAssumptions →
        AggrMerklePathTo64 pL.root (aggrLeafHash64 x) ∧
        aggrLeafPreimage64 x ∈ aggrPathTablePreimages64 w.paths ∧
        AggrMerklePathToOn64 (aggrPathTablePreimages64 w.paths)
          pL.root (aggrLeafHash64 x)) ∧
      (∀ x ∈ w.outAssumptions, x ∈ w.leftAssumptions ∨ x ∈ w.rightAssumptions) := by
  obtain ⟨okL, okR, okO, w, hv⟩ := pairStructuralRel_witness h
  exact ⟨okL, okR, okO, w, hv, hv.digestDischarge⟩

/-- Address-level `_root_.Aggr.StructuralJoinRel` and `_root_.Aggr.AxiomMergeRel` from
`PairStructuralRel`, recovering a valid `StructuralPairWitness` whose 65/129-byte preimages
discharge the structural join on any enclosing preimage table `preTbl` and sound decoder `S`. -/
theorem pairStructuralRel_addrStructuralJoinRel {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages pL pR, ba.size = 65 ∨ ba.size = 129) ∧
      ∀ {preTbl : List ByteArray} {S : Addr64 → (_root_.Address → Prop)},
        PreimagesIn (w.preimages pL pR) preTbl →
        CanonicalAddrSetSound preTbl S →
        NodeHashAddrSetSound preTbl S →
        MerklePathAddrSetSound preTbl S →
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv⟩ := pairStructuralRel_witness h
  exact ⟨okL, okR, okO, w, hv, fun _ hba => w.preimages_size _ _ hba,
    fun hsub hCan hNode hPath => hv.addrStructuralJoinRel hCan hNode hPath hsub⟩

/-- Canonical `canonicalAddrSetOn64 preTbl` specialization of
`pairStructuralRel_addrStructuralJoinRel` driven directly by `B2M16BindingOn preTbl`. -/
theorem pairStructuralRel_canonical_addrStructuralJoinRel {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO ∧
      ∀ {preTbl : List ByteArray},
        PreimagesIn (w.preimages pL pR) preTbl →
        B2M16BindingOn preTbl →
        let S := canonicalAddrSetOn64 preTbl
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv, _, hrel⟩ := pairStructuralRel_addrStructuralJoinRel h
  exact ⟨okL, okR, okO, w, hv, fun hsub hB =>
    let hs := canonicalAddrSetOn64_sound hB
    hrel hsub hs.1 hs.2.1 hs.2.2⟩

/-- Lift `FixedShapesSpec.PairFlatSpec` directly to child witnesses, a valid `FlatPairWitness`,
and address-level `_root_.Aggr.JoinRel` + `_root_.Aggr.AxiomMergeRel`. -/
theorem pairFlatSpec_addrJoinRel {kb : ByteArray} {ap : AllowedParams64} {ad od : Digest32Words}
    {left right : Bool} (h : FixedShapesSpec.PairFlatSpec kb ap ad od left right) :
    ∃ (l r o : List UInt8) (w : FlatPairWitness),
      od = b2m16KeyDigest o ∧
      Child kb ap ad left (b2m16KeyDigest l) ∧
      Child kb ap ad right (b2m16KeyDigest r) ∧
      let pL := parseCheckEnv64 (ofBytes l)
      let pR := parseCheckEnv64 (ofBytes r)
      let pO := parseCheckEnv64 (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages, ba.size = 65 ∨ ba.size = 129) ∧
      ∀ {preTbl : List ByteArray} {S : Addr64 → (_root_.Address → Prop)},
        PreimagesIn w.preimages preTbl →
        CanonicalAddrSetSound preTbl S →
        _root_.Aggr.JoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨l, r, o, ho, hl, hr, hrel⟩ := h
  obtain ⟨okL, okR, okO, w, hv, hsz, hj⟩ := pairFlatRel_addrJoinRel hrel
  exact ⟨l, r, o, w, ho, hl, hr, okL, okR, okO, hv, hsz, hj⟩

/-- Lift `FixedShapesSpec.PairStructuralSpec` directly to child witnesses, a valid
`StructuralPairWitness`, and address-level `_root_.Aggr.StructuralJoinRel` +
`_root_.Aggr.AxiomMergeRel`. -/
theorem pairStructuralSpec_addrStructuralJoinRel {kb : ByteArray} {ap : AllowedParams64}
    {ad od : Digest32Words} {left right : Bool}
    (h : FixedShapesSpec.PairStructuralSpec kb ap ad od left right) :
    ∃ (l r o : List UInt8) (w : StructuralPairWitness),
      od = b2m16KeyDigest o ∧
      Child kb ap ad left (b2m16KeyDigest l) ∧
      Child kb ap ad right (b2m16KeyDigest r) ∧
      let pL := parseCheckEnv64 (ofBytes l)
      let pR := parseCheckEnv64 (ofBytes r)
      let pO := parseCheckEnv64 (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages pL pR, ba.size = 65 ∨ ba.size = 129) ∧
      ∀ {preTbl : List ByteArray} {S : Addr64 → (_root_.Address → Prop)},
        PreimagesIn (w.preimages pL pR) preTbl →
        CanonicalAddrSetSound preTbl S →
        NodeHashAddrSetSound preTbl S →
        MerklePathAddrSetSound preTbl S →
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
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
    {ap : AllowedParams64} {ad od : Digest32Words} {shape : Nat}
    (hsh : 2 ≤ shape ∧ shape ≤ 5)
    (h : FixedShapesSpec.ShapeSpec kb ixvmTbl ap ad od shape) :
    ∃ (l r o : List UInt8) (w : FlatPairWitness),
      od = b2m16KeyDigest o ∧
      Child kb ap ad (pairLeftKind shape) (b2m16KeyDigest l) ∧
      Child kb ap ad (pairRightKind shape) (b2m16KeyDigest r) ∧
      let pL := parseCheckEnv64 (ofBytes l)
      let pR := parseCheckEnv64 (ofBytes r)
      let pO := parseCheckEnv64 (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages, ba.size = 65 ∨ ba.size = 129) ∧
      ∀ {preTbl : List ByteArray} {S : Addr64 → (_root_.Address → Prop)},
        PreimagesIn w.preimages preTbl →
        CanonicalAddrSetSound preTbl S →
        _root_.Aggr.JoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨hlo, hhi⟩ := hsh
  interval_cases shape <;> exact pairFlatSpec_addrJoinRel h

/-- Lift `FixedShapesSpec.ShapeSpec` on structural-pair shapes `6–9` directly to
`StructuralPairWitness` and address-level `_root_.Aggr.StructuralJoinRel` +
`_root_.Aggr.AxiomMergeRel`. -/
theorem shapeSpec_pairStructural_addrStructuralJoinRel {kb : ByteArray} {ixvmTbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad od : Digest32Words} {shape : Nat}
    (hsh : 6 ≤ shape ∧ shape ≤ 9)
    (h : FixedShapesSpec.ShapeSpec kb ixvmTbl ap ad od shape) :
    ∃ (l r o : List UInt8) (w : StructuralPairWitness),
      od = b2m16KeyDigest o ∧
      Child kb ap ad (pairLeftKind shape) (b2m16KeyDigest l) ∧
      Child kb ap ad (pairRightKind shape) (b2m16KeyDigest r) ∧
      let pL := parseCheckEnv64 (ofBytes l)
      let pR := parseCheckEnv64 (ofBytes r)
      let pO := parseCheckEnv64 (ofBytes o)
      pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
      w.Valid pL pR pO ∧
      (∀ ba ∈ w.preimages pL pR, ba.size = 65 ∨ ba.size = 129) ∧
      ∀ {preTbl : List ByteArray} {S : Addr64 → (_root_.Address → Prop)},
        PreimagesIn (w.preimages pL pR) preTbl →
        CanonicalAddrSetSound preTbl S →
        NodeHashAddrSetSound preTbl S →
        MerklePathAddrSetSound preTbl S →
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨hlo, hhi⟩ := hsh
  interval_cases shape <;> exact pairStructuralSpec_addrStructuralJoinRel h

/-- Convenience corollary yielding `B2M16BindingOn w.preimages` directly for a single flat pair
once its preimages lie in a collision-free `hashed` list with no zero Merkle digest. -/
theorem flatPair_b2m16BindingOn {w : FlatPairWitness} {hashed : List ByteList}
    (hsub : preimagesToByteLists w.preimages ⊆ hashed)
    (nc : ¬ Collision64 hashed)
    (hnoZero : NoZeroMerkleOn w.preimages) :
    B2M16BindingOn w.preimages :=
  b2m16BindingOn_of_noCollision64 hsub nc hnoZero

/-- Convenience corollary yielding `B2M16BindingOn (w.preimages pL pR)` directly for a single
structural pair once its preimages lie in a collision-free `hashed` list with no zero Merkle
digest. -/
theorem structuralPair_b2m16BindingOn {pL pR : ParseCheckEnvOut64} {w : StructuralPairWitness}
    {hashed : List ByteList}
    (hsub : preimagesToByteLists (w.preimages pL pR) ⊆ hashed)
    (nc : ¬ Collision64 hashed)
    (hnoZero : NoZeroMerkleOn (w.preimages pL pR)) :
    B2M16BindingOn (w.preimages pL pR) :=
  b2m16BindingOn_of_noCollision64 hsub nc hnoZero

/-- Directly obtain `JoinRel` and `AxiomMergeRel` on `w.preimages` from `PairFlatRel` without
naming an external decoder `S`, under `¬ Collision64 hashed` and `NoZeroMerkleOn`. -/
theorem pairFlatRel_addrJoinRel_of_noCollision64 {l r o : List UInt8}
    (h : FixedShapesSpec.PairFlatRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : FlatPairWitness, w.Valid pL pR pO ∧
      ∀ {hashed : List ByteList},
        preimagesToByteLists w.preimages ⊆ hashed →
        ¬ Collision64 hashed →
        NoZeroMerkleOn w.preimages →
        let S := canonicalAddrSetOn64 w.preimages
        _root_.Aggr.JoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv, hrel⟩ := pairFlatRel_canonical_addrJoinRel h
  exact ⟨okL, okR, okO, w, hv, fun hsub nc hz =>
    hrel (preimagesIn_refl _) (flatPair_b2m16BindingOn hsub nc hz)⟩

/-- Directly obtain `StructuralJoinRel` and `AxiomMergeRel` on `w.preimages pL pR` from
`PairStructuralRel` without naming an external decoder `S`, under `¬ Collision64 hashed` and
`NoZeroMerkleOn`. -/
theorem pairStructuralRel_addrStructuralJoinRel_of_noCollision64 {l r o : List UInt8}
    (h : FixedShapesSpec.PairStructuralRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
    ∃ w : StructuralPairWitness, w.Valid pL pR pO ∧
      ∀ {hashed : List ByteList},
        preimagesToByteLists (w.preimages pL pR) ⊆ hashed →
        ¬ Collision64 hashed →
        NoZeroMerkleOn (w.preimages pL pR) →
        let S := canonicalAddrSetOn64 (w.preimages pL pR)
        _root_.Aggr.StructuralJoinRel (S pL.root) (optAddr64Set S pL.assumptions)
          (S pR.root) (optAddr64Set S pR.assumptions)
          (S pO.root) (optAddr64Set S pO.assumptions) ∧
        _root_.Aggr.AxiomMergeRel (optAddr64Set S pL.ctx.axioms)
          (optAddr64Set S pR.ctx.axioms) (optAddr64Set S pO.ctx.axioms) := by
  obtain ⟨okL, okR, okO, w, hv, hrel⟩ := pairStructuralRel_canonical_addrStructuralJoinRel h
  exact ⟨okL, okR, okO, w, hv, fun hsub nc hz =>
    hrel (preimagesIn_refl _) (structuralPair_b2m16BindingOn hsub nc hz)⟩

end Refine.Aggr.FixedPairRel
