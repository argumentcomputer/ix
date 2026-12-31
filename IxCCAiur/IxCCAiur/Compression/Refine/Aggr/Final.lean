import IxCCAiur.Compression.Refine.Aggr.Entry
import IxCCAiur.Compression.Refine.Aggr.Weak

/-! # The vertical slice, composed (`Refine.Aggr.Final`)

From the callee statements `SliceLeaves R` with the entry readers proved by `entryLeaves_closed`:

* `children_accepted`: every child `childDec R cs i` of an accepting `ix_aggr` execution within
  the execution bound is accepted by the aggregation circuit's child check
  (`ChildAcceptedInCircuit`) with the full key addresses the allowed blob pins, or is the external child
  of `aggr_dynamic_link`, which the decode/verify core accepts;
* `children_weakAccepted`: with the leaf `WeakLeaf R`, every child passes CertiFRI's weak pinned
  verifier at every key its key bytes decode to that passes the key-level checks. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)

theorem children_accepted {R : RepIface} (L : SliceLeaves R)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∃ blob : List UInt8, blob.length = 144 ∧ ad = wordsV (B2M16.b2m16KeyDigest blob) ∧
      ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length,
        PinnedChild64 (B2M16.allowedV64 blob) (B2M16.allowedA64 blob)
          (childDec R cs i) ∨ (ExternalCheck cs i ∧ CoreAccepted (childDec R cs i)) :=
  ix_aggr_children_accepted (ix_aggr_good L entryLeaves_closed) ob hb

theorem children_weakAccepted {R : RepIface} (L : SliceLeaves R)
    (W' : WeakLeaf R) {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length, ∃ len : Nat,
      ∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey (childDec R cs i).1 = some k →
        Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
        WireBridge.keyRowWeightsMirrorOk k = true →
        Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (childDec R cs i).1 = true →
        Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
        Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak (childDec R cs i).1
          (childDec R cs i).2.1 (childDec R cs i).2.2 = true :=
  ix_aggr_children_weakAccepted (ix_aggr_good L entryLeaves_closed) W' ob hb

/-- info: 'Refine.Aggr.children_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms children_accepted

/-- info: 'Refine.Aggr.children_weakAccepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms children_weakAccepted

end Refine.Aggr
