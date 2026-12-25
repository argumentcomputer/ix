import IxCCAiur.Compression.WireBridge.ChildPolicy
import IxCCAiur.Compression.WireBridge.AggrChildEntry

/-! # The aggregator's IxVM children through its child check (`WireBridge.AggrChildPolicy`)

`AggrMirrorRefines preparedA childrenOf kA kV` asks that every accepting execution of
`MultiStark::ix_aggr` be such that the mirror's root verifier with floor enforcement accepts every
IxVM child it determines (`MirrorAccepts`). The deployed aggregator verifies a child with
`Aggregation::aggr_load_sys` and `Aggregation::aggr_verify_child`, mirrored by
`RecursionEntryPure.aggrVerifyChildBytes`; an IxVM child is verified at kind `0`, whose expected
key digest is the IxVM key digest `ixvmDig` the aggregator is run with.

* `AggrChildBytesRefines preparedA childrenOf kA kV ixvmDig selfDig`: every accepting execution of
  `MultiStark::ix_aggr` is such that the mirror of the deployed child check at kind `0`,
  `aggrVerifyChildBytes 0 ixvmDig selfDig`, accepts the key, claims and proof bytes of every IxVM
  child it determines.
* `aggrMirrorRefines_of_childBytes`: `AggrChildBytesRefines` at any pair of key digests gives
  `AggrMirrorRefines`, since an accepting child check is an accepting root run at the statement
  digest of the child's bytes (`aggrVerifyChildBytes_mirrorAccepts`). The key digests fix which
  key bytes the child check admits; `MirrorAccepts` does not read them.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned
open Ix.Cert.Aggr (ixAggrEntry)
open Cryptix.CertiFRI.P3.Wire

/-- **The aggregation program's child check of its IxVM children is accepted by its mirror.**
Every accepting execution of `MultiStark::ix_aggr` (on any public inputs) with calls `cs` is such
that, for every IxVM node `c` among the children `childrenOf cs`,
`RecursionEntryPure.aggrVerifyChildBytes 0 ixvmDig selfDig` accepts the key, claims and proof
bytes of `c`: the key bytes hash to `ixvmDig` and the decode/verify core accepts. -/
def AggrChildBytesRefines (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode) (kA kV : Key)
    (ixvmDig selfDig : Digest32Words) : Prop :=
  ∀ (args : List (Aiur.SourceValue Fp)) (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
    (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
    preparedA.ObsFn ixAggrEntry args value heap cs →
      ∀ c ∈ childrenOf cs, IsVmNode kA kV c →
        RecursionEntryPure.aggrVerifyChildBytes 0 ixvmDig selfDig (ofBytes c.1.data.toList)
          (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1

/-- **`AggrMirrorRefines` from the child check.** If the mirror of the deployed child check at
kind `0` accepts every IxVM child of every accepting execution of `MultiStark::ix_aggr`, for some
key digests `ixvmDig` and `selfDig`, then the mirror's root verifier accepts each of them. -/
theorem aggrMirrorRefines_of_childBytes
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode} {kA kV : Key}
    {ixvmDig selfDig : Digest32Words}
    (h : AggrChildBytesRefines preparedA childrenOf kA kV ixvmDig selfDig) :
    AggrMirrorRefines preparedA childrenOf kA kV :=
  fun args value heap cs hobs c hc hV =>
    (aggrVerifyChildBytes_mirrorAccepts (h args value heap cs hobs c hc hV)).2

/-- An accepting child check of an IxVM node fixes the hash of its key bytes to `ixvmDig`. -/
theorem keyDigest_of_childBytes
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode} {kA kV : Key}
    {ixvmDig selfDig : Digest32Words}
    (h : AggrChildBytesRefines preparedA childrenOf kA kV ixvmDig selfDig)
    {args : List (Aiur.SourceValue Fp)} {value : Aiur.SourceValue Fp} {heap : Aiur.Heap Fp}
    {cs : List (Aiur.Generic.SourceSemantics.Call Fp)}
    (hobs : preparedA.ObsFn ixAggrEntry args value heap cs) {c : ByteNode}
    (hc : c ∈ childrenOf cs) (hV : IsVmNode kA kV c) :
    packDigest (blake3HashBytes (ofBytes c.1.data.toList)) = ixvmDig :=
  (aggrVerifyChildBytes_mirrorAccepts (h args value heap cs hobs c hc hV)).1

/-! ## Non-vacuity -/

/-- `AggrChildBytesRefines` holds, at any key digests, for a child map that yields no IxVM
node. -/
theorem aggrChildBytesRefines_of_noVm
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram} {kA kV : Key}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    (ixvmDig selfDig : Digest32Words) (h : ∀ cs, ∀ c ∈ childrenOf cs, ¬ IsVmNode kA kV c) :
    AggrChildBytesRefines preparedA childrenOf kA kV ixvmDig selfDig :=
  fun _ _ _ cs _ c hc hV => absurd hV (h cs c hc)

end WireBridge
