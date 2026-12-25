import IxCCAiur.Compression.WireBridge.ComposePolicy
import Ix.Cert.Aggr.RecursionConsumer

/-! # Ix's batch policy on mirror-accepted IxVM children (`WireBridge.ChildPolicy`)

`WireBridge.verifyRootBytesWithFloor_pinned_policy` proves `Pinned.batchPolicyOk` at the decoded
key from an accepting run of the pure mirror `verifyRootBytesWithFloor 1` on the key, claims and
proof bytes, for a key passing `keyOk`.

* `MirrorAccepts kb cb pb`: the mirror's root verifier, with floor enforcement, the reserved
  limbs zero and the statement limbs the statement digest of `kb`, `cb`, accepts `pb`.
* `batchPolicyOk_of_mirrorAccepts`: a mirror-accepted node whose key is a member
  `keyWith k d` of the family of a key `k` with a single root that passes `keyOk`, and whose
  family reads back from its encoding, passes `batchPolicyOk k`. `keyOk` and `batchPolicyOk` do
  not read the root (`keyOk_keyWith`, `batchPolicyOk_keyWith`), so the mirror theorem at
  `keyWith k d` is the statement at `k`.
* `AggrMirrorRefines preparedA childrenOf kA kV`: every accepting execution of
  `MultiStark::ix_aggr` accepts, in the mirror, every IxVM child it determines. It is a statement
  about the aggregation program alone.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionConsumer
open Ix.Cert.MultiStark Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.Aggr (ixAggrEntry)
open Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.ByteOracle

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
theorem keyOk_keyWith (k : Key) (d d' : Cryptix.CertiFRI.P3.Digest) :
    keyOk (keyWith k d) = keyOk (keyWith k d') := by
  unfold keyOk
  congr 1
  congr 1
  congr 1
  unfold keyAdmissionOk pinnedBuild Key.buildSystem
  by_cases h : (k.params.capHeight != 0) = true
  · simp [keyWith, h]
  · simp only [keyWith, h, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    rfl

/-- `batchPolicyOk` does not read the commitment root. -/
theorem batchPolicyOk_keyWith (k : Key) (d : Cryptix.CertiFRI.P3.Digest) (mb pb : ByteArray) :
    batchPolicyOk (keyWith k d) mb pb = batchPolicyOk k mb pb := rfl

/-- `keyHasUnsegmentedRom` does not read the commitment root. -/
theorem keyHasUnsegmentedRom_keyWith (k : Key) (d : Cryptix.CertiFRI.P3.Digest) :
    keyHasUnsegmentedRom (keyWith k d) = keyHasUnsegmentedRom k := rfl

/-- `keyRowWeightsMirrorOk` does not read the commitment root. -/
theorem keyRowWeightsMirrorOk_keyWith (k : Key) (d : Cryptix.CertiFRI.P3.Digest) :
    keyRowWeightsMirrorOk (keyWith k d) = keyRowWeightsMirrorOk k := rfl

/-- A key whose commitment is the single root `r` is `keyWith` itself at `r`. -/
theorem keyWith_self {k : Key} {r : Cryptix.CertiFRI.P3.Digest} (h : k.preprocessedCommit = some #[r]) :
    keyWith k r = k := by
  show { k with preprocessedCommit := some #[r] } = k
  rw [← h]

/-- Every key of the family of a key passing `keyOk` with a single root passes `keyOk`. -/
theorem keyOk_family {k : Key} {r : Cryptix.CertiFRI.P3.Digest} (h : k.preprocessedCommit = some #[r])
    (hk : keyOk k = true) (d : Cryptix.CertiFRI.P3.Digest) : keyOk (keyWith k d) = true := by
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
theorem batchPolicyOk_of_mirrorAccepts {k : Key} {r : Cryptix.CertiFRI.P3.Digest}
    (hroot : k.preprocessedCommit = some #[r]) (hkey : keyOk k = true)
    (hunseg : keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k e)) = some (keyWith k e))
    {n : ByteNode} {d : Cryptix.CertiFRI.P3.Digest} (hd : n.1 = encodeKey (keyWith k d))
    (hacc : MirrorAccepts n.1 n.2.1 n.2.2) :
    batchPolicyOk k (proofMessagesBytes n.2.2) n.2.2 = true := by
  have hk : decodeKey n.1 = some (keyWith k d) := hd ▸ hdec d
  obtain ⟨-, -, -, -, -, -, hpol⟩ :=
    verifyRootBytesWithFloor_pinned_policy hacc hk (keyOk_family hroot hkey d)
      (by rw [keyHasUnsegmentedRom_keyWith]; exact hunseg)
      (by rw [keyRowWeightsMirrorOk_keyWith]; exact hwt)
  rw [← batchPolicyOk_keyWith k d]
  exact hpol

/-! ## The aggregation program -/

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

/-! ## Non-vacuity -/

/-- `AggrMirrorRefines` holds for a child map that yields no IxVM node. -/
theorem aggrMirrorRefines_of_noVm
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram} {kA kV : Key}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode}
    (h : ∀ cs, ∀ c ∈ childrenOf cs, ¬ IsVmNode kA kV c) :
    AggrMirrorRefines preparedA childrenOf kA kV :=
  fun _ _ _ cs _ c hc hV => absurd hV (h cs c hc)

end WireBridge
