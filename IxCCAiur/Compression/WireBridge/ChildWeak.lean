import IxCCAiur.Compression.WireBridge.StrictDerived
import IxCCAiur.Compression.WireBridge.ConsumerClaims

/-! # A child the aggregator accepts passes CertiFRI's weak pinned verifier (`WireBridge.ChildWeak`)

The aggregation program accepts a child batch through `aggrVerifyChildBytes` (the child's key
digest is the expected one and the mirror's root verifier accepts) and then its one-claim check
(`AggregatePure.aggrOnlyClaim` and the claim length, `verifyChildDigestWithFloor`).
`verifyBatchBytesPinnedWeak_of_childAccepted` turns that acceptance into acceptance by
CertiFRI's pinned verifier without the quotient-domain bound (`Pinned.verifyBatchBytesPinnedWeak`),
for which CertiFRI proves soundness and knowledge soundness with the bounds of the shipped
verifier.

Beyond the child check it takes:

* key-level checks: `decodeKey`, `Pinned.keyOk`, `FixedTables.programKeyBoundsOk` and
  `KeyBounds.claimLenOk` at the claim length the consumer checks, all made by `ix verify`'s key
  check (`ConsumerKeyCheck.consumerKeyCheck`);
* `restDerivedBQ (fun _ => 0)`: the per-shard checks the deployed circuit makes and the mirror does
  not state (CertiFRI's shape check without the quotient-domain bound, `zetaOk`, `pinningPointOk`,
  the mirror's shape checks, the byte checks of witnesses and opened words) and the
  challenger-buffer bounds, which the deployed circuit does not make
  (`docs/deployed-verifier-gaps.md`, row 11).

The hypothesis `hacc` is `RunChain.ChildAcceptedInCircuit dV dA (kb, cb, pb)` unfolded.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open CertiFri CertiFri.P3 CertiFri.P3.Wire

/-- **A child the aggregator accepts passes CertiFRI's weak pinned verifier.** If the aggregator's
child check accepts the key, claims and proof bytes of a child (`aggrVerifyChildBytes` at some
kind), the claims bytes hold exactly one claim of `len` words (the aggregator's one-claim check),
the key decodes to `k` and passes `Pinned.keyOk`, `FixedTables.programKeyBoundsOk` and
`KeyBounds.claimLenOk k len`, and the per-shard checks and buffer bounds
`restDerivedBQ (fun _ => 0)` hold, then `Pinned.verifyBatchBytesPinnedWeak` accepts the child. -/
theorem verifyBatchBytesPinnedWeak_of_childAccepted {dV dA : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytes kind dV dA (ofUInt8List kb.data.toList)
      (ofUInt8List cb.data.toList) (ofUInt8List pb.data.toList) = 1)
    (hone : (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (ofBytes cb.data.toList)).val).claim = len)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true)
    (hrest : restDerivedBQ (fun _ => 0) kb pb k = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true := by
  obtain ⟨kind, hacc⟩ := hacc
  simp only [← ofBytes_eq_ofUInt8List] at hacc
  rw [aggrVerifyChildBytes_eq_entry] at hacc
  have hroot := recursionEntry_mirrorAccepts hacc
  obtain ⟨hrel, -, -, -⟩ := verifyRootBytesWithFloor_decoders hroot hk
  have hcl := claimsAtMostOneOk_of_onlyClaim hrel hone hlen hclaim
  have h : verifyRootBytesStrictDerivedWeak 0 0 0 0 0 0 0 0
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w0
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w1
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w2
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w3
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w4
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w5
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w6
      (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w7
      kb cb pb = true := by
    simp only [verifyRootBytesStrictDerivedWeak, verifyRootBytesStrictDerivedQ, hk, hroot, hcl,
      hrest, beq_self_eq_true, Bool.and_self]
  exact verifyBatchBytesPinnedWeak_of_strictDerived h hk hkey hbounds

end WireBridge
