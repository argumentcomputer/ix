import IxCCAiur.Compression.Refine.Core
import IxCCAiur.Compression.Refine.ProofDes.Wf
import IxCCAiur.Compression.CompressWrapPure
import Ix.Cert.MultiStarkSource.Obs.Names

/-! # Representations of the PCS opening data (`Refine.Pcs.OpenRep`)

The deployed `Pcs` module computes on extension elements (`[Field; 3]`), lists of them, opened
rounds (`Lists::List<Lists::List<Lists::List<Ext>>>`), the optional preprocessed round, the
optional preprocessed index of a circuit, and its own record types `Bucket`, `RollBucket` and
`HeightInfo`, each a constructor value `Mk(…)` stored by value in list cells. The relations here
represent the mirror's `ExtGl`, `ExtGlList`, `ExtGlListList`, `OpenedRound`, `PreprocessedOpt`,
`OptIdx`, `OptIdxList`, `Bucket`, `RollBucket`, `HeightInfo` and their lists in a heap, through
`Aiur.Library.List.RepList`; each is monotone in the heap.

An extension element is represented by the triple of its canonical coordinates (`extV`,
`ExtOk`): the deployed field is Goldilocks, so the mirror's reduced coordinates are the field
elements themselves. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)
open Refine.ProofDes (extsL extssL roundL)


/-! ## Instance names -/


abbrev extNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>»

abbrev extListNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>»

abbrev roundNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>»

abbrev optIdxNodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<SystemDeserialize::OptIdx>»

abbrev bucketNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::Bucket>»

abbrev rollBucketNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>»

abbrev heightInfoNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::HeightInfo>»

/-! ## Extension elements and their lists -/

/-- An extension element as an element of a deployed list. -/
def RepExt (_h : Heap F) (e : ExtGl) (v : SourceValue F) : Prop := v = extV e ∧ ExtOk e

/-- **A deployed `Lists::List<Ext>`** holding the mirror list `es`. -/
def RepExtList (h : Heap F) (es : ExtGlList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList extNodeEnum RepExt h (extsL es) ptr

/-- **A deployed `Lists::List<Lists::List<Ext>>`** holding the mirror list `ess`. -/
def RepExtListList (h : Heap F) (ess : ExtGlListList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList extListNodeEnum RepExtList h (extssL ess) ptr

/-- **A deployed `ProofDeserialize::OpenedRound`** holding the mirror round `r`. -/
def RepRound (h : Heap F) (r : OpenedRound) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList roundNodeEnum RepExtListList h (roundL r) ptr

theorem repExt_mono : Aiur.HeapMono₂ RepExt := fun _ _ _ _ _ r => r

theorem repExtList_mono : Aiur.HeapMono₂ RepExtList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ extNodeEnum repExt_mono ext r

theorem repExtListList_mono : Aiur.HeapMono₂ RepExtListList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ extListNodeEnum repExtList_mono ext r

theorem repRound_mono : Aiur.HeapMono₂ RepRound :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ roundNodeEnum repExtListList_mono ext r

/-! ## The optional preprocessed round and indices -/

/-- **A deployed `ProofDeserialize::PreprocessedOpt`** holding the mirror option `po`. -/
def RepPrep (h : Heap F) : PreprocessedOpt → SourceValue F → Prop
  | .noPreprocessed, v => v = .construct "ProofDeserialize::PreprocessedOpt" "NoPreprocessed" []
  | .somePreprocessed r, v =>
    ∃ p, v = .construct "ProofDeserialize::PreprocessedOpt" "SomePreprocessed" [p] ∧
      RepRound h r p

theorem repPrep_mono : Aiur.HeapMono₂ RepPrep := by
  intro h₁ h₂ po v ext r
  cases po with
  | noPreprocessed => exact r
  | somePreprocessed rd =>
    obtain ⟨p, hv, hp⟩ := r
    exact ⟨p, hv, repRound_mono ext hp⟩

/-- A deployed `SystemDeserialize::OptIdx` holding the mirror option `oi`. -/
def RepOptIdx (_h : Heap F) : OptIdx → SourceValue F → Prop
  | .noIdx, v => v = .construct "SystemDeserialize::OptIdx" "NoIdx" []
  | .someIdx j, v => v = .construct "SystemDeserialize::OptIdx" "SomeIdx" [natV j] ∧ Canon j

theorem repOptIdx_mono : Aiur.HeapMono₂ RepOptIdx := fun _ _ _ _ _ r => r

/-- The elements of a mirror list of optional indices. -/
def optIdxL : OptIdxList → List OptIdx
  | .nil => []
  | .cons x xs => x :: optIdxL xs

/-- **A deployed `Lists::List<SystemDeserialize::OptIdx>`** holding the mirror list `xs`. -/
def RepOptIdxList (h : Heap F) (xs : OptIdxList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList optIdxNodeEnum RepOptIdx h (optIdxL xs) ptr

theorem repOptIdxList_mono : Aiur.HeapMono₂ RepOptIdxList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ optIdxNodeEnum repOptIdx_mono ext r

/-- **A deployed `Lists::List<UInt8::U8>`** (the log degrees) holding the mirror bytes `xs`:
`UInt8::U8` is a field element, so the list is a `Lists::List<Field>` of naturals below `256`. -/
def RepU8List (h : Heap F) (xs : NatList) (ptr : SourceValue F) : Prop :=
  RepNatList h xs ptr ∧ ∀ b ∈ xs.toL, b < 256

theorem repU8List_mono : Aiur.HeapMono₂ RepU8List :=
  fun _ _ _ _ ext r => ⟨repNatList_mono ext r.1, r.2⟩

/-! ## Buckets -/

/-- **A deployed `Pcs::Bucket`**: `Mk(height, open_ws, ro0, ro1, ro2)`. -/
def RepBucket (h : Heap F) (b : Bucket) (v : SourceValue F) : Prop :=
  ∃ ow, v = .construct "Pcs::Bucket" "Mk" [natV b.height, ow, extV b.ro0, extV b.ro1, extV b.ro2] ∧
    Canon b.height ∧ RepExtList h b.openWs ow ∧ ExtOk b.ro0 ∧ ExtOk b.ro1 ∧ ExtOk b.ro2

theorem repBucket_mono : Aiur.HeapMono₂ RepBucket := by
  intro h₁ h₂ b v ext r
  obtain ⟨ow, hv, hh, how, h0, h1, h2⟩ := r
  exact ⟨ow, hv, hh, repExtList_mono ext how, h0, h1, h2⟩

/-- The elements of a mirror bucket list. -/
def bucketsL : BucketList → List Bucket
  | .nil => []
  | .cons x xs => x :: bucketsL xs

/-- **A deployed `Lists::List<Pcs::Bucket>`** holding the mirror buckets `bs`. -/
def RepBucketList (h : Heap F) (bs : BucketList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList bucketNodeEnum RepBucket h (bucketsL bs) ptr

theorem repBucketList_mono : Aiur.HeapMono₂ RepBucketList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ bucketNodeEnum repBucket_mono ext r

/-- **A deployed `Pcs::RollBucket`**: `Mk(height, ro)`. -/
def RepRollBucket (_h : Heap F) (b : RollBucket) (v : SourceValue F) : Prop :=
  v = .construct "Pcs::RollBucket" "Mk" [natV b.height, extV b.ro] ∧ Canon b.height ∧ ExtOk b.ro

theorem repRollBucket_mono : Aiur.HeapMono₂ RepRollBucket := fun _ _ _ _ _ r => r

def rollBucketsL : RollBucketList → List RollBucket
  | .nil => []
  | .cons x xs => x :: rollBucketsL xs

/-- **A deployed `Lists::List<Pcs::RollBucket>`** holding the mirror roll buckets `bs`. -/
def RepRollBucketList (h : Heap F) (bs : RollBucketList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList rollBucketNodeEnum RepRollBucket h (rollBucketsL bs) ptr

theorem repRollBucketList_mono : Aiur.HeapMono₂ RepRollBucketList :=
  fun _ _ _ _ ext r =>
    Aiur.Library.List.repList_heapMono₂ rollBucketNodeEnum repRollBucket_mono ext r

/-- **A deployed `Pcs::HeightInfo`**: `Mk(height, ζ·ω_h, g_h)`. -/
def RepHeightInfo (_h : Heap F) (i : HeightInfo) (v : SourceValue F) : Prop :=
  v = .construct "Pcs::HeightInfo" "Mk" [natV i.height, extV i.zetaNext, natV i.genH] ∧
    Canon i.height ∧ ExtOk i.zetaNext ∧ Canon i.genH

theorem repHeightInfo_mono : Aiur.HeapMono₂ RepHeightInfo := fun _ _ _ _ _ r => r

def heightInfosL : HeightInfoList → List HeightInfo
  | .nil => []
  | .cons x xs => x :: heightInfosL xs

/-- **A deployed `Lists::List<Pcs::HeightInfo>`** holding the mirror infos `is`. -/
def RepHeightInfoList (h : Heap F) (is : HeightInfoList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList heightInfoNodeEnum RepHeightInfo h (heightInfosL is) ptr

theorem repHeightInfoList_mono : Aiur.HeapMono₂ RepHeightInfoList :=
  fun _ _ _ _ ext r =>
    Aiur.Library.List.repList_heapMono₂ heightInfoNodeEnum repHeightInfo_mono ext r

/-! ## The FRI proof

These relations stand in for the proof representations of `Refine.Rep` until those are
published; they follow the deployed layout of `ProofDeserialize`. -/

/-- A deployed `ProofDeserialize::DigestP`: a pointer to a cell holding the four words. -/
def RepDigestP (h : Heap F) (d : DigestBytes) (v : SourceValue F) : Prop :=
  ∃ t addr, v = .ptr t addr ∧ h[addr]? = some (digestV d) ∧ DigestOk d

theorem repDigestP_mono : Aiur.HeapMono₂ RepDigestP := by
  intro h₁ h₂ d v ext r
  obtain ⟨t, addr, hv, hc, hok⟩ := r
  obtain ⟨s, rfl⟩ := ext
  refine ⟨t, addr, hv, ?_, hok⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hc).1, hc]

abbrev digestNodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&[[Field; 8]; 4]>»

abbrev capNodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&[[Field; 8]; 4]>>»

/-- **A deployed `ProofDeserialize::MerkleCap`** (or Merkle path) holding the mirror digests. -/
def RepDigestList (h : Heap F) (ds : DigestBytesList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList digestNodeEnum RepDigestP h (ProofDes.digestsL ds) ptr

theorem repDigestList_mono : Aiur.HeapMono₂ RepDigestList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ digestNodeEnum repDigestP_mono ext r

/-- **A deployed `Lists::List<ProofDeserialize::MerkleCap>`**. -/
def RepCapList (h : Heap F) (cs : MerkleCapList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList capNodeEnum RepDigestList h (ProofDes.capsL cs) ptr

theorem repCapList_mono : Aiur.HeapMono₂ RepCapList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ capNodeEnum repDigestList_mono ext r

abbrev u64List3NodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>»

/-- **A deployed `Lists::List<Lists::List<Lists::List<UInt64::U64>>>`**. -/
def RepU64List3 (h : Heap F) (xs : U64List3) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList u64List3NodeEnum RepU64ListList h (ProofDes.u64sssL xs) ptr

theorem repU64List3_mono : Aiur.HeapMono₂ RepU64List3 :=
  fun _ _ _ _ ext r =>
    Aiur.Library.List.repList_heapMono₂ u64List3NodeEnum repU64ListList_mono ext r

/-- A deployed `ProofDeserialize::BatchMultiOpening`: `Mk(opened rows, proof)`. -/
def RepBatchOpening (h : Heap F) (bo : BatchMultiOpening) (v : SourceValue F) : Prop :=
  ∃ rp pp, v = .construct "ProofDeserialize::BatchMultiOpening" "Mk" [rp, pp] ∧
    RepU64List3 h bo.openedValues rp ∧ RepDigestList h bo.openingProof pp

theorem repBatchOpening_mono : Aiur.HeapMono₂ RepBatchOpening := by
  intro h₁ h₂ bo v ext r
  obtain ⟨rp, pp, hv, hr, hp⟩ := r
  exact ⟨rp, pp, hv, repU64List3_mono ext hr, repDigestList_mono ext hp⟩

abbrev batchOpeningNodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<ProofDeserialize::BatchMultiOpening>»

def RepBatchOpeningList (h : Heap F) (bos : BatchMultiOpeningList) (ptr : SourceValue F) :
    Prop :=
  Aiur.Library.List.RepList batchOpeningNodeEnum RepBatchOpening h (ProofDes.openingsL bos) ptr

theorem repBatchOpeningList_mono : Aiur.HeapMono₂ RepBatchOpeningList :=
  fun _ _ _ _ ext r =>
    Aiur.Library.List.repList_heapMono₂ batchOpeningNodeEnum repBatchOpening_mono ext r

/-- A deployed `ProofDeserialize::CommitPhaseMultiStep`: `Mk(log_arity, siblings, proof)`. -/
def RepStep (h : Heap F) (st : CommitPhaseMultiStep) (v : SourceValue F) : Prop :=
  ∃ sp pp, v = .construct "ProofDeserialize::CommitPhaseMultiStep" "Mk"
      [natV st.logArity, sp, pp] ∧ st.logArity < 256 ∧
    RepExtListList h st.siblingValues sp ∧ RepDigestList h st.openingProof pp

theorem repStep_mono : Aiur.HeapMono₂ RepStep := by
  intro h₁ h₂ st v ext r
  obtain ⟨sp, pp, hv, hl, hs, hp⟩ := r
  exact ⟨sp, pp, hv, hl, repExtListList_mono ext hs, repDigestList_mono ext hp⟩

abbrev stepNodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<ProofDeserialize::CommitPhaseMultiStep>»

def RepStepList (h : Heap F) (sts : CommitPhaseMultiStepList) (ptr : SourceValue F) : Prop :=
  Aiur.Library.List.RepList stepNodeEnum RepStep h (ProofDes.stepsL sts) ptr

theorem repStepList_mono : Aiur.HeapMono₂ RepStepList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ stepNodeEnum repStep_mono ext r

/-- **A deployed `ProofDeserialize::FriProof`**:
`Mk(commits, commit PoW witnesses, input openings, steps, final poly, query PoW witness)`. -/
def RepFriProof (h : Heap F) (fp : FriProof) (v : SourceValue F) : Prop :=
  ∃ cp wp ip sp fpp,
    v = .construct "ProofDeserialize::FriProof" "Mk" [cp, wp, ip, sp, fpp, u64V fp.queryPowWitness] ∧
    RepCapList h fp.commitPhaseCommits cp ∧ RepU64List h fp.commitPowWitnesses wp ∧
    RepBatchOpeningList h fp.inputOpenings ip ∧ RepStepList h fp.commitPhaseOpenings sp ∧
    RepExtList h fp.finalPoly fpp ∧ U64Ok fp.queryPowWitness

theorem repFriProof_mono : Aiur.HeapMono₂ RepFriProof := by
  intro h₁ h₂ fp v ext r
  obtain ⟨cp, wp, ip, sp, fpp, hv, hc, hw, hi, hs, hf, hq⟩ := r
  exact ⟨cp, wp, ip, sp, fpp, hv, repCapList_mono ext hc, repU64List_mono ext hw,
    repBatchOpeningList_mono ext hi, repStepList_mono ext hs, repExtList_mono ext hf, hq⟩

end Refine.Pcs
