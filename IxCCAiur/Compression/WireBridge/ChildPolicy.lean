import IxCCAiur.Compression.WireBridge.ComposePolicy
import Ix.Cert.Aggr.RecursionConsumer

/-! # Ix's batch policy on the IxVM children of the tree, from the mirror (`WireBridge.ChildPolicy`)

`Ix.Cert.Aggr.RecursionConsumer.ChildPolicyRefines preparedR kA kV R` asks, under
`RecursionSourceSound preparedR`, that every IxVM child of a valid aggregation node passes
`Pinned.batchPolicyOk kV` on its proof bytes. `WireBridge.verifyRootBytesWithFloor_pinned_policy`
proves `batchPolicyOk` at the decoded key from an accepting run of the pure mirror
`verifyRootBytesWithFloor 1` on the key, claims and proof bytes, for a key passing `keyOk`.

* `MirrorAccepts kb cb pb`: the mirror's root verifier, with floor enforcement, the reserved
  limbs zero and the statement limbs the statement digest of `kb`, `cb`, accepts `pb`.
* `ChildMirrorRefines preparedR kA kV R`: under `RecursionSourceSound preparedR`, every IxVM child
  of a valid aggregation node is accepted by the mirror (`MirrorAccepts` on its three byte
  strings).
* `childPolicyRefines_of_mirror`: `ChildMirrorRefines` gives `ChildPolicyRefines`, given the key
  facts `vm_key_facts` derives from the imported-key checker of the deployed IxVM key (the IxVM
  key's commitment is one root, every key of its family reads back from its encoding) and
  `keyOk kV`. A child's key is `keyWith kV d` for some root `d`; `keyOk` and `batchPolicyOk` do
  not read the root (`keyOk_keyWith`, `batchPolicyOk_keyWith`), so the mirror theorem at
  `keyWith kV d` is the statement at `kV`.
* `AggrMirrorRefines preparedA childrenOf kA kV`: every accepting execution of
  `MultiStark::ix_aggr` accepts, in the mirror, every IxVM child it determines. It is a statement
  about the aggregation program alone. With `AggregateSourceRefines` (whose `execution` field
  makes the tree's children those of an accepting execution) it gives `ChildMirrorRefines`
  (`childMirrorRefines_of_aggregate`), without `RecursionSourceSound`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionConsumer
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.Aggr (ixAggrEntry)
open CertiFri.Oracle
open CertiFri.P3.Wire CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.ByteOracle

/-! ## The mirror's acceptance -/

/-- **The mirror accepts the bytes `kb`, `cb`, `pb`**: `verifyRootBytesWithFloor 1` with the
reserved limbs zero and the statement limbs the statement digest of `kb` and `cb`. -/
def MirrorAccepts (kb cb pb : ByteArray) : Prop :=
  verifyRootBytesWithFloor 1 0 0 0 0 0 0 0 0
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w0
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w1
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w2
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w3
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w4
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w5
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w6
    (computeStatementDigest (ofBytes kb.data.toList) (ofBytes cb.data.toList)).w7
    (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1

/-! ## The key family -/

/-- `keyOk` does not read the value of the single commitment root. -/
theorem keyOk_keyWith (k : Key) (d d' : CertiFri.P3.Digest) :
    keyOk (keyWith k d) = keyOk (keyWith k d') := by
  unfold keyOk
  congr 1
  congr 1
  unfold keyAdmissionOk pinnedBuild Key.buildSystem
  by_cases h : (k.params.capHeight != 0) = true
  · simp [keyWith, h]
  · simp only [keyWith, h, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    rfl

/-- `batchPolicyOk` does not read the commitment root. -/
theorem batchPolicyOk_keyWith (k : Key) (d : CertiFri.P3.Digest) (mb pb : ByteArray) :
    batchPolicyOk (keyWith k d) mb pb = batchPolicyOk k mb pb := rfl

/-- A key whose commitment is the single root `r` is `keyWith` itself at `r`. -/
theorem keyWith_self {k : Key} {r : CertiFri.P3.Digest} (h : k.preprocessedCommit = some #[r]) :
    keyWith k r = k := by
  show { k with preprocessedCommit := some #[r] } = k
  rw [← h]

/-- Every key of the family of a key passing `keyOk` with a single root passes `keyOk`. -/
theorem keyOk_family {k : Key} {r : CertiFri.P3.Digest} (h : k.preprocessedCommit = some #[r])
    (hk : keyOk k = true) (d : CertiFri.P3.Digest) : keyOk (keyWith k d) = true := by
  rw [keyOk_keyWith k d r, keyWith_self h]
  exact hk

/-- An IxVM node's key bytes are the encoding of a key of the IxVM family. -/
theorem exists_root_of_isVmNode {kA kV : Key} {n : ByteNode} (h : IsVmNode kA kV n) :
    ∃ d, n.1 = encodeKey (keyWith kV d) := by
  unfold IsVmNode familyIdx at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

/-- **The batch policy of a mirror-accepted member of a key family.** If the mirror accepts the
bytes of a node whose key is `encodeKey (keyWith k d)`, the family's keys read back from their
encoding, and `k` has the single root `r` and passes `keyOk`, the node's proof passes
`batchPolicyOk k`. -/
theorem batchPolicyOk_of_mirrorAccepts {k : Key} {r : CertiFri.P3.Digest}
    (hroot : k.preprocessedCommit = some #[r]) (hkey : keyOk k = true)
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k e)) = some (keyWith k e))
    {n : ByteNode} {d : CertiFri.P3.Digest} (hd : n.1 = encodeKey (keyWith k d))
    (hacc : MirrorAccepts n.1 n.2.1 n.2.2) :
    batchPolicyOk k (proofMessagesBytes n.2.2) n.2.2 = true := by
  have hk : decodeKey n.1 = some (keyWith k d) := hd ▸ hdec d
  obtain ⟨-, -, -, -, -, -, hpol⟩ :=
    verifyRootBytesWithFloor_pinned_policy hacc hk (keyOk_family hroot hkey d)
  rw [← batchPolicyOk_keyWith k d]
  exact hpol

/-! ## The tree -/

/-- **Each in-circuit verification of an IxVM child is an accepting run of the mirror.** Under
`RecursionSourceSound preparedR`, for every log `l`, every aggregation node `n` whose extracted
witness is valid and every IxVM child `c` of `n`, the mirror's root verifier with floor
enforcement accepts the key, claims and proof bytes of `c` (`MirrorAccepts`). -/
def ChildMirrorRefines (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
    (kA kV : Key) (R : RecSystem ByteAns ByteNode) : Prop :=
  RecursionSourceSound preparedR → ∀ l n, IsAggrNode kA kV n → R.Good l n →
    ∀ c ∈ R.children l n, IsVmNode kA kV c → MirrorAccepts c.1 c.2.1 c.2.2

/-- **`ChildPolicyRefines` from the mirror.** `ChildMirrorRefines` gives `ChildPolicyRefines` for
an IxVM key `kV` with a single commitment root `r`, whose family's keys read back from their
encoding, that passes `keyOk`. The three key facts are those `vm_key_facts` and
`ConsumerChecks.ixVerifyAccepts` give for the deployed IxVM key. -/
theorem childPolicyRefines_of_mirror
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram} {kA kV : Key}
    {R : RecSystem ByteAns ByteNode} {r : CertiFri.P3.Digest}
    (hroot : kV.preprocessedCommit = some #[r]) (hkey : keyOk kV = true)
    (hdec : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hM : ChildMirrorRefines preparedR kA kV R) : ChildPolicyRefines preparedR kA kV R := by
  intro hRec l n hA hG c hc hV
  obtain ⟨d, hd⟩ := exists_root_of_isVmNode hV
  exact batchPolicyOk_of_mirrorAccepts hroot hkey hdec hd (hM hRec l n hA hG c hc hV)

/-- **The aggregation program verifies its IxVM children as the mirror does.** Every accepting
execution of `MultiStark::ix_aggr` (on any public inputs) with calls `cs` is such that the mirror
accepts every IxVM node among the children `childrenOf cs` it determines. A statement about the
deployed aggregation program and the mirror alone: the refinement of the shared verifier modules'
child verification by `CompressWrapPure.verifyRootBytesWithFloor 1`. -/
def AggrMirrorRefines (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode) (kA kV : Key) :
    Prop :=
  ∀ (args : List (Aiur.SourceValue Fp)) (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
    (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
    preparedA.ObsFn ixAggrEntry args value heap cs →
      ∀ c ∈ childrenOf cs, IsVmNode kA kV c → MirrorAccepts c.1 c.2.1 c.2.2

/-- **`ChildMirrorRefines` from the aggregator's source refinement.** `AggregateSourceRefines`
makes the children of a valid aggregation node those of an accepting execution of
`MultiStark::ix_aggr`; `AggrMirrorRefines` accepts each IxVM one in the mirror. -/
theorem childMirrorRefines_of_aggregate
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram} {kA kV : Key}
    {R : RecSystem ByteAns ByteNode} {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Fp) → ByteNode → Log ByteAns} {b : ℕ}
    (hAgg : AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
      callsOf b)
    (hM : AggrMirrorRefines preparedA childrenOf kA kV) : ChildMirrorRefines preparedR kA kV R := by
  intro _ l n hA hG c hc hV
  obtain ⟨value, heap, cs, hobs, hch, -, -⟩ := hAgg.execution l n hA hG
  rw [hch] at hc
  exact hM _ value heap cs hobs c hc hV

/-- **`ChildPolicyRefines` from the aggregator's refinements**: `AggregateSourceRefines` and
`AggrMirrorRefines`, with the key facts of `childPolicyRefines_of_mirror`. -/
theorem childPolicyRefines_of_aggregate
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram} {kA kV : Key}
    {R : RecSystem ByteAns ByteNode} {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Fp) → ByteNode → Log ByteAns} {b : ℕ}
    {r : CertiFri.P3.Digest} (hroot : kV.preprocessedCommit = some #[r])
    (hkey : keyOk kV = true)
    (hdec : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hAgg : AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
      callsOf b)
    (hM : AggrMirrorRefines preparedA childrenOf kA kV) : ChildPolicyRefines preparedR kA kV R :=
  childPolicyRefines_of_mirror hroot hkey hdec (childMirrorRefines_of_aggregate hAgg hM)

/-! ## Non-vacuity -/

/-- `AggrMirrorRefines` holds for a child map that yields no IxVM node. -/
theorem aggrMirrorRefines_of_noVm
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram} {kA kV : Key}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    (h : ∀ cs, ∀ c ∈ childrenOf cs, ¬ IsVmNode kA kV c) :
    AggrMirrorRefines preparedA childrenOf kA kV :=
  fun _ _ _ cs _ c hc hV => absurd hV (h cs c hc)

end WireBridge
