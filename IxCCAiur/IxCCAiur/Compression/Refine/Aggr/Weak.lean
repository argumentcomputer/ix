import IxCCAiur.Compression.Refine.Aggr.Headline
import IxCCAiur.Compression.WireBridge.ChildWeak

/-! # The children of an accepting `ix_aggr` execution pass CertiFRI's weak pinned verifier
(`Refine.Aggr.Weak`)

`WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted` turns the aggregator's acceptance of a
child (the circuit's child check, its one-claim check, and `restDerivedBQ`) and the key-level
checks into acceptance by `Pinned.verifyBatchBytesPinnedWeak`. For a decoded child of an
execution all but the key-level checks come from the execution:

* the child check and the one-claim check are `ChildFacts` (`Good`), for every child: the
  external child of `aggr_dynamic_link` is accepted by the child check at its own key digest;
* `restDerivedBQ (fun _ => 0)` is the leaf `WeakLeaf.verify_batch_rest`, about the
  `verify_batch` derivation `ChildFacts` records: the per-shard checks `verify_batch` makes
  that the mirror does not state, and the challenger-buffer bounds, under the execution bound.

`ix_aggr_children_weakAccepted`: for every decoded child `(kb, cb, pb)` there is the length
`len` of its one claim such that, for every key `k` `kb` decodes to that passes the key-level
checks (`keyOk`, `programKeyBoundsOk`, `claimLenOk k len`), the weak pinned verifier accepts
`(kb, cb, pb)`. -/

set_option autoImplicit false

namespace Refine.Aggr

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open StarkWire CompressWrapPure RecursionEntryPure
open MultiStarkSource.Aggregate (W)

/-- **The leaf of the weak target**: on a `verify_batch` derivation within the execution bound
whose arguments represent the system `readSystem` decodes from `l` and a batch `B` the reader
returns at its pinning flag, the per-shard checks and buffer bounds `restDerivedBQ (fun _ => 0)`
hold for the key bytes `l` and the canonical proof bytes of `B`, at every key `l` decodes to that
passes `keyOk`. -/
structure WeakLeaf (R : RepIface) : Prop where
  verify_batch_rest : ∀ {sysV bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
      {l : List UInt8} {B : BatchProof},
    ObsFn W "StarkVerifier::verify_batch" [sysV, bv] h r h' cs → FieldArgsBounded cs callBound →
    (readSystem (WireBridge.ofBytes l)).ok = 1 →
    R.RepSys h (readSystem (WireBridge.ofBytes l)).val sysV →
    R.BatchOk (pinOf l) B → R.RepBatch h B bv →
    ∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey ⟨l.toArray⟩ = some k →
      Ix.Cert.MultiStark.Pinned.keyOk k = true →
      WireBridge.restDerivedBQ (fun _ => 0) ⟨l.toArray⟩ ⟨(R.encodeProof (pinOf l) B).toArray⟩ k =
        true

/-- The check at the position of the `i`-th child check holds, with the child it reads. -/
theorem checkOk_of_good {R : RepIface} {dV dA : SourceValue F} {cs : List (Call F)}
    (hgood : Good R dV dA cs) {i : Nat}
    (hi : i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length) :
    ∃ (cB : Call F) (kb cb : List UInt8) (B : BatchProof),
      childDec R cs i = (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(R.encodeProof (pinOf kb) B).toArray⟩) ∧
      ChildFacts R kb cb B cB := by
  obtain ⟨j, c, hidx, hc, hn⟩ := idxOf_spec (fun c : Call F => c.name == avcName) cs i hi
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, h7, -⟩ := hgood j c hc (by simpa using hn)
  refine ⟨cB, kb, cb, B, ?_, h7⟩
  simp [childDec, checkIdx, hidx, childAt, h1, h2, h3, h4, h5, h6]

/-- **The children of an accepting `ix_aggr` execution pass CertiFRI's weak pinned verifier
under the key-level checks.** -/
theorem ix_aggr_children_weakAccepted {R : RepIface} (hG : IxAggrGood R) (W' : WeakLeaf R)
    {ad od r : SourceValue F} {h : Heap F} {cs : List (Call F)}
    (ob : ObsFn W "MultiStark::ix_aggr" [ad, od] [] r h cs) (hb : FieldArgsBounded cs callBound) :
    ∀ i < (Ix.Cert.Aggr.RecursionIx.childChecks cs).length, ∃ len : Nat,
      ∀ k, Cryptix.CertiFRI.P3.Wire.decodeKey (childDec R cs i).1 = some k →
        Ix.Cert.MultiStark.Pinned.keyOk k = true →
        Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false →
        WireBridge.keyRowWeightsMirrorOk k = true →
        Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk (childDec R cs i).1 = true →
        Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true →
        Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak (childDec R cs i).1
          (childDec R cs i).2.1 (childDec R cs i).2.2 = true := by
  obtain ⟨blob, -, -, hgood⟩ := hG ob hb
  intro i hi
  obtain ⟨cB, kb, cb, B, hdec, hcore, hone, hsys, hbok, sysV, bv, r', h', cs', hargs, hrs, hrb,
    hvb, hvbb⟩ := checkOk_of_good hgood hi
  refine ⟨u64ListLen (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb)).val).claim,
    fun k hk hkey hunseg hwt hbounds hclaim => ?_⟩
  rw [hdec] at hk hbounds ⊢
  rw [hargs] at hvb
  have hrest := W'.verify_batch_rest hvb hvbb hsys hrs hbok hrb k hk hkey
  refine WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted (dV := keyDigest kb)
    (dA := keyDigest kb) ⟨0, ?_⟩ (by simpa using hone) rfl hk hkey hunseg hwt hbounds
    (by simpa using hclaim) hrest
  simp only [aggrVerifyChildBytes, beq_self_eq_true, ↓reduceIte, ofUInt8List_eq_ofBytes]
  rw [show packDigest (blake3HashBytes (WireBridge.ofBytes kb)) = keyDigest kb from rfl,
    digestWordsEqNat_self]
  simpa using hcore

end Refine.Aggr
