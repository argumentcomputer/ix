import IxCCAiur.Compression.WireBridge.StrictDerived
import IxCCAiur.Compression.Refine.Range.Shards
import IxCCAiur.Compression.Refine.Range.Preamble
import IxCCAiur.Compression.Refine.EndToEnd.AggrChildren

/-! # The weak verifier's per-shard checks of a range batch (`Refine.Range.ShardRest`)

CertiFRI's weak pinned verifier needs, beyond the mirror's acceptance, `restDerivedBQ`: two
challenger-buffer bounds of the batch transcript, one proof per CertiFRI shard proof, and for
every shard `i` the core checks `shardCoreBQ qlog k m S a i p P` of its mirror proof `p` and
CertiFRI proof `P`.

The core checks of shard `i` depend on the pinned batch `a` only through its preamble and its
claimed values at `z₀` (`shardCoreBQ_congr`): the state a shard forks from
(`shardState k S a i`) is the batch transcript after the preamble and the claimed values, with
`i` observed. A range leaf verifies the shards `lo, …, hi - 1` against the preamble it reads, so
the core checks of a range batch split by leaves:

* `LeafCoreAt qlog k m S a lo ps Ps`: the core checks of the mirror proofs `ps` at the shards
  `lo, lo + 1, …`, against the CertiFRI proofs `Ps` of the whole batch at the same indices;
* `leafCoreAt_append`: adjacent ranges compose;
* `restDerivedAtBQ_of_cores`: the batch-level buffer bounds, one CertiFRI proof per mirror proof,
  and the core checks from shard `0` over all proofs give `restDerivedAtBQ`.

`RangeRestLeaf` states what a leaf's shard verifier runs give: the core checks of its range, for
every batch containing the leaf's preamble and its proofs at `lo, …`. As for a whole batch
(`Refine.Aggr.WeakLeaf`), the challenger-buffer bounds inside `shardCoreBQ` are made by no
deployed function. -/

set_option autoImplicit false

namespace Refine.Range

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open WireBridge (shardCoreBQ restDerivedAtBQ shardProofListToList)

/-- **The core checks of a shard depend on the batch only through its preamble and its claimed
values at `z₀`.** -/
theorem shardCoreBQ_congr {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} {k : Key}
    {m : SysKey} {S : System Goldilocks Digest} {a a' : PinnedBatch}
    (hpre : a.batch.preamble = a'.batch.preamble) (hpin : a.pinned = a'.pinned) (i : Nat)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) :
    shardCoreBQ qlog k m S a i p P = shardCoreBQ qlog k m S a' i p P := by
  obtain ⟨⟨pa, qa⟩, na⟩ := a
  obtain ⟨⟨pb, qb⟩, nb⟩ := a'
  simp only at hpre hpin
  subst hpre hpin
  rfl

/-- The core checks of the mirror proofs `ps` at the shards `lo, lo + 1, …`, against the CertiFRI
proofs `Ps` of the whole batch at the same indices. -/
def LeafCoreAt (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (k : Key) (m : SysKey)
    (S : System Goldilocks Digest) (a : PinnedBatch) (lo : Nat) (ps : List StarkWire.ShardProof)
    (Ps : List Wire.ShardProof) : Prop :=
  ∀ (j : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof), ps[j]? = some p →
    Ps[lo + j]? = some P → shardCoreBQ qlog k m S a (lo + j) p P = true

theorem leafCoreAt_nil {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} {k : Key} {m : SysKey}
    {S : System Goldilocks Digest} {a : PinnedBatch} (lo : Nat) (Ps : List Wire.ShardProof) :
    LeafCoreAt qlog k m S a lo [] Ps := by
  intro j p P hp
  simp at hp

/-- **Adjacent ranges compose.** -/
theorem leafCoreAt_append {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} {k : Key} {m : SysKey}
    {S : System Goldilocks Digest} {a : PinnedBatch} {lo : Nat}
    {ps qs : List StarkWire.ShardProof} {Ps : List Wire.ShardProof}
    (h1 : LeafCoreAt qlog k m S a lo ps Ps) (h2 : LeafCoreAt qlog k m S a (lo + ps.length) qs Ps) :
    LeafCoreAt qlog k m S a lo (ps ++ qs) Ps := by
  intro j p P hp hP
  by_cases hj : j < ps.length
  · rw [List.getElem?_append_left hj] at hp
    exact h1 j p P hp hP
  · rw [List.getElem?_append_right (by omega)] at hp
    have e : lo + ps.length + (j - ps.length) = lo + j := by omega
    have := h2 (j - ps.length) p P hp (by rw [e]; exact hP)
    rwa [e] at this

/-- The two challenger-buffer bounds of the batch transcript (before `z₀` and before the
lookup challenges). -/
def BatchBufferOk (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch) : Prop :=
  (challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 ∧
    (challenger3V6Batch.observeAll (WireBridge.zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64

/-- **The per-shard rest from its pieces**: the batch-level buffer bounds, one CertiFRI proof per
mirror proof, and the core checks of every shard from `0` on give `restDerivedAtBQ`. -/
theorem restDerivedAtBQ_of_cores {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} {k : Key}
    {m : SysKey} {S : System Goldilocks Digest} {mb : StarkWire.BatchProof} {a : PinnedBatch}
    (hbuf : BatchBufferOk k S a)
    (hlen : (shardProofListToList mb.proofs).length = a.batch.proofs.size)
    (hcore : LeafCoreAt qlog k m S a 0 (shardProofListToList mb.proofs) a.batch.proofs.toList) :
    restDerivedAtBQ qlog k m S mb a = true := by
  have h1 := decide_eq_true hbuf.1
  have h2 := decide_eq_true hbuf.2
  have h3 : ((shardProofListToList mb.proofs).length == a.batch.proofs.size) = true :=
    beq_iff_eq.2 hlen
  unfold restDerivedAtBQ
  rw [h1, h2, h3]
  simp only [Bool.true_and]
  refine List.all_eq_true.2 (fun i hm => ?_)
  have hi := List.mem_range.1 hm
  have hi' : i < a.batch.proofs.size := hlen ▸ hi
  have e1 : (shardProofListToList mb.proofs)[i]? = some (shardProofListToList mb.proofs)[i] :=
    List.getElem?_eq_getElem hi
  have e2 : a.batch.proofs[i]? = some a.batch.proofs[i] := Array.getElem?_eq_getElem hi'
  rw [e1, e2]
  have hc := hcore i _ a.batch.proofs[i] e1 (by simp [hi'])
  rw [Nat.zero_add] at hc
  exact hc

/-- **What a range leaf's shard verifier runs give** (the per-shard form of
`Refine.Aggr.WeakLeaf`): for a leaf that reads the preamble `pre` and verifies the mirror proofs
`P` at the shards `lo, …`, every batch `B` with the preamble's headers, messages and claimed
values and with `P` at the positions `lo, …` of its proofs, every key `k` the key bytes decode to
that passes `keyOk`, and every CertiFRI batch `a` the canonical encoding of `B` decodes to, the
core checks of the leaf's shards hold. -/
def RangeRestLeaf (kb : List UInt8) (pre : Preamble) (lo : Nat) (P : ShardProofList) : Prop :=
  ∀ (B : StarkWire.BatchProof), B.headers = pre.headers → B.messages = pre.messages →
    B.pinned = pre.pinned →
    ((shardProofListToList B.proofs).drop lo).take (shardProofListToList P).length =
      shardProofListToList P →
    ∀ (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch),
      decodeKey ⟨kb.toArray⟩ = some k → Ix.Cert.MultiStark.Pinned.keyOk k = true →
      k.toPinnedSystem = some S →
      decodeBatchPinned ⟨(WireBridge.AggrChildren.toBytes
        (encodeBatchProof (readSystem (WireBridge.ofBytes kb)).val.params.pinning B)).toArray⟩ =
        some a →
      LeafCoreAt (fun _ => 0) k (readSystem (WireBridge.ofBytes kb)).val S a lo
        (shardProofListToList P) a.batch.proofs.toList

end Refine.Range
