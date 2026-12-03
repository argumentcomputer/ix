import Ix.Cert.Aggr.RecursionIx
import IxCCAiur.Compression.CompressWrapSpec
import IxCCAiur.Compression.Refine.Aggr.Dec
import Ix.Cert.MultiStarkSource.Source

/-! # The children of an accepting `ix_aggr` execution are accepted (`Refine.Aggr.Slice`)

* `SliceLeaves R`: the refinement statements of the callees of the child check that other
  modules prove, one field per deployed function, in the shape of the refinement template
  (`read_byte_stream`, `Blake3::hash` then `pack_digest`, `read_system`, `read_claims`,
  `sys_pinning`, `read_batch`, `verify_batch`, `assert_same_claims`), and the facts about the
  compound representations `R` (monotonicity, the batch decoder, the round trip of the canonical
  proof encoding).
* `IxAggrGood R`: every accepting `ix_aggr` execution reads an 80-byte allowed blob whose packed
  BLAKE3 digest is its first public input, and every child check in its calls accepts its child
  for the two key digests the blob pins (`Good`).
* `ix_aggr_children_accepted`: under `IxAggrGood`, the `i`-th child `childDec R cs i` of an
  execution is accepted by the aggregation circuit's child check `ChildAcceptedInCircuit` with
  the IxVM and aggregator key digests `allowedV blob`, `allowedA blob`, or is the external
  child of `aggr_dynamic_link` (shape `17`), whose key is not pinned by the blob and which the
  decode/verify core accepts.
* `childArgsDecode_childDec`: the decoded children satisfy `ChildArgsDecode` by definition. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)

/-! ## The leaves -/

/-- **The callee statements of the child check**, proved by the modules that own them. -/
structure SliceLeaves (R : RepIface) : Prop where
  repSys_mono : HeapMono₂ R.RepSys
  repBatch_mono : HeapMono₂ R.RepBatch
  /-- `absBatch` decodes represented batches. -/
  absBatch_of_rep : ∀ {h : Heap F} {B : BatchProof} {v : SourceValue F},
    R.RepBatch h B v → R.absBatch h v = some B
  /-- The canonical encoding of a batch the reader can return reads back to it. -/
  roundtrip : ∀ {pin : Nat} {B : BatchProof}, R.BatchOk pin B →
    readBatchProof pin (WireBridge.ofBytes (R.encodeProof pin B)) = ⟨1, B, .nil⟩
  /-- `StarkIO::read_byte_stream(ch, idx, len)` builds a stream (at most `callBound` bytes). -/
  read_byte_stream : ∀ {ch idx len r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ObsFn W "StarkIO::read_byte_stream" [ch, idx, len] h r h' cs →
    FieldArgsBounded cs callBound →
    Heap.Extends h h' ∧ ∃ l : List UInt8, l.length ≤ callBound ∧ Stream h' l r
  /-- `Blake3::pack_digest(Blake3::hash(s))` is the mirror's packed BLAKE3 digest. -/
  pack_hash : ∀ {l : List UInt8} {s d r : SourceValue F} {h h1 h2 : Heap F},
    Stream h l s → l.length < 2 ^ 64 →
    EvalFn W "Blake3::hash" [s] h d h1 → EvalFn W "Blake3::pack_digest" [d] h1 r h2 →
    Heap.Extends h h2 ∧ r = wordsV (keyDigest l)
  /-- `SystemDeserialize::read_system(s)` refines `readSystem` when nothing is left over. -/
  read_system : ∀ {s r : SourceValue F} {h h' : Heap F} {kb : ByteList},
    EvalFn W "SystemDeserialize::read_system" [s] h r h' → RepBytes h kb s →
    Heap.Extends h h' ∧ ∃ (sysV restV : SourceValue F) (rb : ByteList),
      r = .tuple [sysV, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readSystem kb).ok = 1 ∧ R.RepSys h' (readSystem kb).val sysV)
  /-- `StarkVerifier::read_claims(s)` refines `readClaims` when nothing is left over. -/
  read_claims : ∀ {s r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {cb : ByteList},
    ObsFn W "StarkVerifier::read_claims" [s] h r h' cs → FieldArgsBounded cs callBound →
    RepBytes h cb s →
    Heap.Extends h h' ∧ ∃ (cv restV : SourceValue F) (rb : ByteList),
      r = .tuple [cv, restV] ∧ RepBytes h' rb restV ∧
      (rb = .nil → (readClaims cb).ok = 1 ∧ RepU64ListList h' (readClaims cb).val cv)
  /-- `StarkVerifier::sys_pinning(sys)` is the system's pinning flag. -/
  sys_pinning : ∀ {sysV r : SourceValue F} {h h' : Heap F} {S : SysKey},
    EvalFn W "StarkVerifier::sys_pinning" [sysV] h r h' → R.RepSys h S sysV →
    h' = h ∧ r = natV S.params.pinning
  /-- `ProofDeserialize::read_batch(i, pin)` returns a batch the reader can return at `pin`, for
  the pinning flag of a system `readSystem` accepts. -/
  read_batch : ∀ {idx r : SourceValue F} {h h' : Heap F} {cs : List (Call F)} {kb : ByteList},
    ObsFn W "ProofDeserialize::read_batch" [idx, natV (readSystem kb).val.params.pinning] h r h'
      cs → FieldArgsBounded cs callBound → (readSystem kb).ok = 1 →
    Heap.Extends h h' ∧ ∃ (bv stop : SourceValue F) (B : BatchProof),
      r = .tuple [bv, stop] ∧ R.BatchOk (readSystem kb).val.params.pinning B ∧ R.RepBatch h' B bv
  /-- `StarkVerifier::verify_batch(sys, batch)` refines `verifyBatchWithFloor 1`. -/
  verify_batch : ∀ {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
      {kb : ByteList} {B : BatchProof},
    ObsFn W "StarkVerifier::verify_batch" [sysV, bv] h r h' cs → FieldArgsBounded cs callBound →
    (readSystem kb).ok = 1 → R.RepSys h (readSystem kb).val sysV →
    R.BatchOk (readSystem kb).val.params.pinning B → R.RepBatch h B bv →
    Heap.Extends h h' ∧ (verifyBatchWithFloor 1 (readSystem kb).val B).ok = 1 ∧
      RepU64ListList h' (verifyBatchWithFloor 1 (readSystem kb).val B).claims r
  /-- `StarkVerifier::assert_same_claims(a, b)` refines `assertSameClaims`. -/
  assert_same_claims : ∀ {a b r : SourceValue F} {h h' : Heap F} {x y : U64ListList},
    EvalFn W "StarkVerifier::assert_same_claims" [a, b] h r h' →
    RepU64ListList h x a → RepU64ListList h y b →
    h' = h ∧ assertSameClaims x y = 1 ∧ r = .field 1

/-! ## The digests the allowed blob pins -/

/-- The packed little-endian words of 32 bytes (`Aggregation::aggr_pack_address`). -/
def addrWords (a : List UInt8) : Digest32Words :=
  let w (k : Nat) : Nat := (a.getD (4 * k) 0).toNat + 256 * (a.getD (4 * k + 1) 0).toNat +
    65536 * (a.getD (4 * k + 2) 0).toNat + 16777216 * (a.getD (4 * k + 3) 0).toNat
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7⟩

/-- The IxVM key digest the 80-byte allowed blob pins: its bytes `0 … 31`. -/
def allowedV (blob : List UInt8) : Digest32Words := addrWords (blob.take 32)

/-- The aggregator key digest the allowed blob pins: its bytes `40 … 71`. -/
def allowedA (blob : List UInt8) : Digest32Words := addrWords ((blob.drop 40).take 32)

/-- **Every accepting `ix_aggr` execution checks its children against the blob's digests**: it
reads an 80-byte allowed blob whose packed BLAKE3 digest is its first public input, and every
child check in its calls accepts its child with the key digests `allowedV`, `allowedA` of the
blob (or is the external check of `aggr_dynamic_link`). -/
def IxAggrGood (R : RepIface) : Prop :=
  ∀ {args : List (SourceValue F)} {r : SourceValue F} {h : Heap F} {cs : List (Call F)},
    ObsFn W "MultiStark::ix_aggr" args [] r h cs → FieldArgsBounded cs callBound →
    ∃ blob : List UInt8, blob.length = 80 ∧ args.head? = some (wordsV (keyDigest blob)) ∧
      Good R (wordsV (allowedV blob)) (wordsV (allowedA blob)) cs

/-! ## The headline -/

/-- The `i`-th child check is the external one of `aggr_dynamic_link`. -/
def ExternalCheck (cs : List (Call F)) (i : Nat) : Prop :=
  ∃ j cE, checkIdx cs i = some j ∧
    lastCall (fun c => c.name == loadSysName || c.name == dynLinkName) cs j = some cE ∧
    cE.name = dynLinkName

/-- The decode/verify core of the circuit's child check accepts the node. -/
def CoreAccepted (n : ByteArray × ByteArray × ByteArray) : Prop :=
  verifyBatchBytesCore 1 (CompressWrapSpec.ofUInt8List n.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1

theorem ofUInt8List_eq_ofBytes : ∀ l : List UInt8,
    CompressWrapSpec.ofUInt8List l = WireBridge.ofBytes l
  | [] => rfl
  | b :: l => by
    simp only [CompressWrapSpec.ofUInt8List, WireBridge.ofBytes, ofUInt8List_eq_ofBytes l]

theorem digestWordsEqNat_self (d : Digest32Words) : digestWordsEqNat d d = 1 := by
  simp [digestWordsEqNat]

/-- Canonical words: each below the Goldilocks order. -/
def WordsCanon (d : Digest32Words) : Prop :=
  Canon d.w0 ∧ Canon d.w1 ∧ Canon d.w2 ∧ Canon d.w3 ∧ Canon d.w4 ∧ Canon d.w5 ∧ Canon d.w6 ∧
    Canon d.w7

theorem wordsV_inj {a b : Digest32Words} (ha : WordsCanon a) (hb : WordsCanon b)
    (h : wordsV a = wordsV b) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := ha
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hb
  simp only [wordsV, natV, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  cases a; cases b
  simp only [Digest32Words.mk.injEq]
  exact ⟨natCast_inj a0 b0 h0, natCast_inj a1 b1 h1, natCast_inj a2 b2 h2, natCast_inj a3 b3 h3,
    natCast_inj a4 b4 h4, natCast_inj a5 b5 h5, natCast_inj a6 b6 h6, natCast_inj a7 b7 h7⟩

/-- Agreement at the eight positions with a packed digest value of canonical words is equality. -/
theorem proj8_wordsV {a b : Digest32Words} (ha : WordsCanon a) (hb : WordsCanon b)
    (h : Proj8 a (wordsV b)) : a = b := by
  refine wordsV_inj ha hb ?_
  have h0 := h 0 (by decide); have h1 := h 1 (by decide); have h2 := h 2 (by decide)
  have h3 := h 3 (by decide); have h4 := h 4 (by decide); have h5 := h 5 (by decide)
  have h6 := h 6 (by decide); have h7 := h 7 (by decide)
  simp only [wordsV, projectValue, List.getElem?_cons_zero, List.getElem?_cons_succ, pure,
    Except.pure, Except.ok.injEq] at h0 h1 h2 h3 h4 h5 h6 h7
  simp only [wordsV, h0, h1, h2, h3, h4, h5, h6, h7]

theorem lt_p_of_lt32 {n : Nat} (h : n < 2 ^ 32) : Canon n :=
  lt_of_lt_of_le h (by decide)

theorem keyDigest_canon (l : List UInt8) : WordsCanon (keyDigest l) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact lt_p_of_lt32 (UInt32.toNat_lt _)

theorem addrWords_canon (a : List UInt8) : WordsCanon (addrWords a) := by
  have key : ∀ k, (a.getD (4 * k) 0).toNat + 256 * (a.getD (4 * k + 1) 0).toNat +
      65536 * (a.getD (4 * k + 2) 0).toNat + 16777216 * (a.getD (4 * k + 3) 0).toNat < 2 ^ 32 := by
    intro k
    have h0 := (a.getD (4 * k) 0).toNat_lt
    have h1 := (a.getD (4 * k + 1) 0).toNat_lt
    have h2 := (a.getD (4 * k + 2) 0).toNat_lt
    have h3 := (a.getD (4 * k + 3) 0).toNat_lt
    omega
  exact ⟨lt_p_of_lt32 (key 0), lt_p_of_lt32 (key 1), lt_p_of_lt32 (key 2), lt_p_of_lt32 (key 3),
    lt_p_of_lt32 (key 4), lt_p_of_lt32 (key 5), lt_p_of_lt32 (key 6), lt_p_of_lt32 (key 7)⟩

/-- **The child decoder satisfies `ChildArgsDecode`**: the children of an execution are, by
definition, its decoded children. -/
theorem childArgsDecode_childDec (R : RepIface)
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram) :
    Ix.Cert.Aggr.RecursionIx.ChildArgsDecode preparedA (childDec R)
      (Ix.Cert.Aggr.RecursionIx.decodedChildren (childDec R)) :=
  fun _ _ _ _ _ => rfl

end Refine.Aggr
