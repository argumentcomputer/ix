import IxCCAiur.Compression.Refine.Lenient.Mono
import IxCCAiur.Compression.RunChainChildren
import IxCCAiur.Compression.WireBridge.ChildWeak

/-! # Child acceptance by the deployed circuit, and the mirror bridge (`Refine.Lenient`)

`ChildAcceptedInCircuitL dV dA c` is acceptance of the child `c` by the lenient child check at
the sampler fuel `2 ^ 39`: the fuel the deployed circuit's claim table bounds
(`Refine.Lenient.ch_sample_field_claimed`, `ch_sample_ext_claimed`). It is the strict
`IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit` with that fuel in place of `64`.

* `childAccepted_iff_lenient64`: the strict child check is the lenient one at fuel `64`.
* `childAcceptedL_of_le`: acceptance at a fuel implies acceptance at every larger fuel with the
  same result (`aggrVerifyChildBytesF_mono`); in particular the strict child check implies
  `ChildAcceptedInCircuitL` (`childAcceptedL_of_strict`).
* `verifyBatchBytesPinnedWeak_of_childAcceptedF`: the mirror→CertiFRI bridge
  (`WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted`) for the lenient child check at every
  fuel `≤ 64`, that is for a child each of whose samples rejected fewer than `64` words. -/

set_option autoImplicit false

namespace Refine.Lenient

open StarkWire CompressWrapPure RecursionEntryPure
open Ix.Cert.Aggr.Recursion (ByteNode)

/-- The sampler fuel of the deployed circuit: its memo table claims at most `2 ^ 39` argument
lists per function. -/
abbrev circuitFuel : Nat := 2 ^ 39

/-- **A child accepted by the deployed circuit's child check**: the lenient child check accepts
the child's key, claims and proof bytes at the sampler fuel `2 ^ 39`. -/
def ChildAcceptedInCircuitL (dV dA : Digest32Words) (n : ByteNode) : Prop :=
  ∃ kind : Nat, aggrVerifyChildBytesF circuitFuel kind dV dA
    (CompressWrapSpec.ofUInt8List n.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1

/-- The lenient child check at fuel `fuel`. -/
def ChildAcceptedF (fuel : Nat) (dV dA : Digest32Words) (n : ByteNode) : Prop :=
  ∃ kind : Nat, aggrVerifyChildBytesF fuel kind dV dA
    (CompressWrapSpec.ofUInt8List n.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.1.data.toList)
    (CompressWrapSpec.ofUInt8List n.2.2.data.toList) = 1

theorem childAcceptedInCircuitL_eq (dV dA : Digest32Words) :
    ChildAcceptedInCircuitL dV dA = ChildAcceptedF circuitFuel dV dA := rfl

/-- **The strict child check is the lenient one at fuel `64`.** -/
theorem childAccepted_iff_lenient64 (dV dA : Digest32Words) (n : ByteNode) :
    IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit dV dA n ↔ ChildAcceptedF 64 dV dA n := by
  simp only [IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit, ChildAcceptedF, aggrVerifyChildBytesF_64]

/-- **Acceptance is monotone in the sampler fuel.** -/
theorem childAcceptedF_of_le {k k' : Nat} (hle : k ≤ k') {dV dA : Digest32Words} {n : ByteNode}
    (h : ChildAcceptedF k dV dA n) : ChildAcceptedF k' dV dA n := by
  obtain ⟨kind, hk⟩ := h
  refine ⟨kind, ?_⟩
  rw [aggrVerifyChildBytesF_mono hle (by rw [hk]; exact Nat.one_ne_zero), hk]

/-- A child the strict child check accepts is accepted by the deployed circuit's. -/
theorem childAcceptedL_of_strict {dV dA : Digest32Words} {n : ByteNode}
    (h : IxCCAiur.Compression.RunChain.ChildAcceptedInCircuit dV dA n) : ChildAcceptedInCircuitL dV dA n :=
  childAcceptedF_of_le (by decide) ((childAccepted_iff_lenient64 dV dA n).mp h)

/-- **The mirror→CertiFRI bridge for the lenient child check at fuel `≤ 64`**:
`WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted` with the child accepted by
`aggrVerifyChildBytesF fuel`, `fuel ≤ 64`. -/
theorem verifyBatchBytesPinnedWeak_of_childAcceptedF {fuel : Nat} (hfuel : fuel ≤ 64)
    {dV dA : Digest32Words} {kb cb pb : ByteArray} {k : Cryptix.CertiFRI.P3.Wire.Key} {len : Nat}
    (hacc : ∃ kind : Nat, aggrVerifyChildBytesF fuel kind dV dA
      (CompressWrapSpec.ofUInt8List kb.data.toList) (CompressWrapSpec.ofUInt8List cb.data.toList)
      (CompressWrapSpec.ofUInt8List pb.data.toList) = 1)
    (hone : (AggregatePure.aggrOnlyClaim
      (readClaims (WireBridge.ofBytes cb.data.toList)).val).ok = 1)
    (hlen : u64ListLen
      (AggregatePure.aggrOnlyClaim (readClaims (WireBridge.ofBytes cb.data.toList)).val).claim
        = len)
    (hk : Cryptix.CertiFRI.P3.Wire.decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : WireBridge.keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true)
    (hclaim : Ix.Cert.MultiStark.KeyBounds.claimLenOk k len = true)
    (hrest : WireBridge.restDerivedBQ (fun _ => 0) kb pb k = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true := by
  have h64 : ChildAcceptedF 64 dV dA (kb, cb, pb) :=
    childAcceptedF_of_le hfuel hacc
  obtain ⟨kind, h⟩ := h64
  rw [aggrVerifyChildBytesF_64] at h
  exact WireBridge.verifyBatchBytesPinnedWeak_of_childAccepted ⟨kind, h⟩ hone hlen hk hkey hunseg
    hwt hbounds hclaim hrest

end Refine.Lenient
