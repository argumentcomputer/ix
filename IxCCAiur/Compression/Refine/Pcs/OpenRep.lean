import IxCCAiur.Compression.Refine.Core
import IxCCAiur.Compression.Refine.ProofDes.Wf
import IxCCAiur.Compression.Refine.Rep.Names
import IxCCAiur.Compression.CompressWrapPure
import Ix.Cert.MultiStarkSource.Obs.Names

/-! # Representations of the PCS opening data (`Refine.Pcs.OpenRep`)

The deployed `Pcs` module computes on the proof's data — extension elements, their lists,
opened rounds, the optional preprocessed round, optional preprocessed indices, the FRI proof —
whose representations are `Refine`'s (`Rep/Proof.lean`, `Rep/Sys.lean`; `RepRound` and
`RepPrep` name `RepOpenedRound` and `RepPrepOpt` here), and on its own record types `Bucket`,
`RollBucket` and `HeightInfo`, each a constructor value `Mk(…)` stored by value in list cells.
This file adds the representations of the latter and of the log degrees (`RepU8List`), each
monotone in the heap. -/

set_option autoImplicit false

namespace Refine.Pcs

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure
open MultiStark (F)

/-- **A deployed `ProofDeserialize::OpenedRound`** holding the mirror round. -/
abbrev RepRound : Heap F → OpenedRound → SourceValue F → Prop := RepOpenedRound

/-- **A deployed `ProofDeserialize::PreprocessedOpt`** holding the mirror option. -/
abbrev RepPrep : Heap F → PreprocessedOpt → SourceValue F → Prop := RepPrepOpt

theorem repRound_mono : Aiur.HeapMono₂ RepRound := repOpenedRound_mono

theorem repPrep_mono : Aiur.HeapMono₂ RepPrep := repPrepOpt_mono

/-! ## Instance names of the `Pcs` records -/

abbrev bucketNodeEnum : String := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::Bucket>»

abbrev rollBucketNodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>»

abbrev heightInfoNodeEnum : String :=
  MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::HeightInfo>»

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

/-! ## Query index bits

Stand-ins with the bodies of `Refine.Mmcs.RepBitList` and `Refine.Mmcs.RepBitListList`, until
those are published. -/

def bitsL : BitList → List Nat
  | .nil => []
  | .cons b bs => b :: bitsL bs

def bitssL : BitListList → List BitList
  | .nil => []
  | .cons b bs => b :: bitssL bs

/-- **A bit list** (`Lists::List<Field>`) holding the canonical naturals of `bs`. -/
def RepBitList (h : Heap F) (bs : BitList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» RepNat h
    (bitsL bs) v

/-- **A list of query indices** (`Lists::List<Lists::List<Field>>`). -/
def RepBitListList (h : Heap F) (bss : BitListList) (v : SourceValue F) : Prop :=
  Aiur.Library.List.RepList MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<Field>>»
    RepBitList h (bitssL bss) v

theorem repBitList_mono : Aiur.HeapMono₂ RepBitList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repNat_mono ext r

theorem repBitListList_mono : Aiur.HeapMono₂ RepBitListList :=
  fun _ _ _ _ ext r => Aiur.Library.List.repList_heapMono₂ _ repBitList_mono ext r

end Refine.Pcs
