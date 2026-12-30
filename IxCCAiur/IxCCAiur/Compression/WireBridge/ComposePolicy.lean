import IxCCAiur.Compression.WireBridge.Compose
import IxCCAiur.Compression.WireBridge.BatchRows
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-! # Ix's batch checks, from the bytes (`WireBridge.ComposePolicy`)

`Pinned.batchPolicyOk` runs, beyond CertiFRI's profile, three checks on the decoded batch: the
message policy `messagesOk` on the expected messages, the weighted-row bound `batchRowsOk`, and
`powWitnessesOk` (every proof-of-work witness is zero when its grinding bits are). The pinned
verifier takes the expected messages from the proof (`Pinned.proofMessagesBytes`).

For a key that passes `Pinned.keyOk`, the root verifier's acceptance gives all of them on the
batch `decodeBatchPinned` decodes (`verifyRootBytesWithFloor_pinned_policy`):

* the mirror runs `assertClosurePairs`, `assertClosureWidthsLoop` and `batchRowsOk` in
  `verifyBatchWithFloor` (`verifyBatch_messageChecks`, `verifyBatch_rowChecks`), and
  `WireBridge.MessagePolicy` and `WireBridge.BatchRows` carry them to CertiFRI's checks;
* every accepted shard has canonical zero witnesses at zero grinding bits
  (`PcsFriAccepted.commitPow_valid`, `queryPow_zero_canonical`; `verifyBatch_pow`);
* the messages of an accepted batch are closure pairs of three arguments, at most `2 · 65536` of
  them, so they read back from their encoding (`messagesWireOk_of`,
  `decodeMessages_proofMessagesBytes`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-! ## The messages -/

/-- **The message checks of an accepted batch**: `assertClosurePairs` accepts its messages, and
the width loop accepts them with at most `shards · |widths|` pairs. -/
theorem verifyBatch_messageChecks {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloor 1 sys batch).ok ≠ 0) :
    assertClosurePairs batch.messages u64Zero u64Zero 0 = 1 ∧
      (assertClosureWidthsLoop batch.messages (systemRomWidths sys.circuits) 0).fst ≠ 0 ∧
      (assertClosureWidthsLoop batch.messages (systemRomWidths sys.circuits) 0).snd ≤
        shardHeaderListLen batch.headers * natListLen (systemRomWidths sys.circuits) := by
  refine ⟨?_, ?_, ?_⟩
  · refine (CompressWrapSpec.assertClosurePairs_zero_or_one _ _ _ _).resolve_left fun h0 => hok ?_
    simp [verifyBatchWithFloor, h0]
  · intro h0
    apply hok
    simp [verifyBatchWithFloor, h0]
  · refine Nat.le_of_not_lt fun hlt => hok ?_
    simp [verifyBatchWithFloor, hlt]

theorem shardHeaderListLen_eq : ∀ l : ShardHeaderList,
    shardHeaderListLen l = (shardHeaderListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [shardHeaderListLen, shardHeaderListToList, List.length_cons,
      shardHeaderListLen_eq rest]
    omega

theorem shardProofListLen_eq : ∀ l : ShardProofList,
    shardProofListLen l = (shardProofListToList l).length
  | .nil => rfl
  | .cons _ rest => by
    simp only [shardProofListLen, shardProofListToList, List.length_cons,
      shardProofListLen_eq rest]
    omega

/-- Every message of an accepted run of `assertClosurePairs` has three arguments. -/
theorem assertClosurePairs_args : ∀ (ms : BatchMessageList) (pW pB : U64Bytes) (count : Nat),
    assertClosurePairs ms pW pB count = 1 →
      ∀ m ∈ batchMessageListToList ms, ∃ x y z, m.args = .cons x (.cons y (.cons z .nil))
  | .nil, _, _, _, _ => fun _ h => by cases h
  | .cons _ .nil, _, _, _, h => by
    simp only [assertClosurePairs] at h
    split at h <;> exact absurd h (by decide)
  | .cons _ (.cons _ rest), _, _, _, h => by
    obtain ⟨-, -, -, pc, pw, pa, qc, qb, hpa, hqa, -, -, -, -, hrest⟩ :=
      assertClosurePairs_cons_inv h
    intro m hm
    simp only [batchMessageListToList, List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact ⟨pc, pw, pa, hpa⟩
    · exact ⟨qc, pw, qb, hqa⟩
    · exact assertClosurePairs_args rest _ _ _ hrest m hm

/-- The messages of an accepted batch fit the wire format: at most `2 · 65536` messages, each of
three arguments. -/
theorem messagesWireOk_of {ms : BatchMessageList} {msgs : Array (Stark.BatchMessage Goldilocks)}
    (hmr : LRel MessageRel (batchMessageListToList ms) msgs.toList)
    (h : assertClosurePairs ms u64Zero u64Zero 0 = 1) : MessagesWireOk msgs := by
  have hlen : (batchMessageListToList ms).length = msgs.size := hmr.length_eq
  obtain ⟨-, hmax⟩ := assertClosurePairs_len ms u64Zero u64Zero 0 (by decide) h
  refine ⟨by omega, fun b hb => ?_⟩
  obtain ⟨m, hm, hrel⟩ := lrel_mem hmr (Array.mem_toList_iff.mpr hb)
  obtain ⟨x, y, z, hxyz⟩ := assertClosurePairs_args ms _ _ _ h m hm
  have hargs := hrel.1
  rw [hxyz] at hargs
  obtain ⟨c, w, a, hba, -⟩ := words3_of hargs
  show b.args.size < 18446744073709551616
  rw [hba]
  simp

/-- **The expected messages of a decoded batch**: they read back from `proofMessagesBytes`. -/
theorem decodeMessages_proofMessagesBytes {pb : ByteArray} {a : PinnedBatch}
    (ha : decodeBatchPinned pb = some a) (hw : MessagesWireOk a.batch.preamble.messages) :
    Wire.decodeMessages (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) =
      some a.batch.preamble.messages := by
  unfold Ix.Cert.MultiStark.Pinned.proofMessagesBytes Wire.pinnedBatchMessagesOf
  rw [ha]
  exact decodeMessages_encodeMessages _ hw

/-! ## The proof-of-work witnesses -/

/-- The witnesses of a shard proof are canonical zeros at zero grinding bits. -/
def PowOk (sys : SysKey) (p : StarkWire.ShardProof) : Prop :=
  PowWitnessesValid sys.params.commitPowBits p.openingProof.commitPowWitnesses ∧
    (sys.params.queryPowBits = 0 → p.openingProof.queryPowWitness = u64Zero)

theorem pow_of_shard {sys : SysKey} {h : StarkWire.ShardHeader} {shard : Nat}
    {p : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 sys h shard p input lch fch z0 pins).ok = 1) : PowOk sys p := by
  have hsa := verifyShard_core_sound (sys := sys) (header := h) (shard := shard) (proof := p)
    (input := input) (lch := lch) (fch := fch) (z0 := z0) (pins := pins) hok
  have hpcs := hsa.pcs_accepted
  exact ⟨hpcs.commitPow_valid, hpcs.queryPow_zero_canonical⟩

/-- A property of every proof whose shard `verifyShardWithFloor 1` accepts holds of every proof
of an accepted run of `verifyShardsWithFloor 1` with one proof per header. -/
theorem verifyShardsWithFloor_proofs {sys : SysKey} (P : StarkWire.ShardProof → Prop)
    (hP : ∀ (h : StarkWire.ShardHeader) (shard : Nat) (p : StarkWire.ShardProof) (input : ByteList)
      (lch fch z0 : ExtGl) (pins : ExtGlListList),
      (verifyShardWithFloor 1 sys h shard p input lch fch z0 pins).ok = 1 → P p) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (shardProofListToList proofs).length = (shardHeaderListToList headers).length →
      (verifyShardsWithFloor 1 sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      ∀ p ∈ shardProofListToList proofs, P p
  | .nil, .nil, _, _, _, _, _, _, _, _, _ => fun _ h => by cases h
  | .nil, .cons _ _, _, _, _, _, _, _, _, hlen, _ => by
    simp [shardProofListToList, shardHeaderListToList] at hlen
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloor] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hlen, hok => by
    unfold verifyShardsWithFloor at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloor_ok_zero_or_one 1 sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    intro x hx
    simp only [shardProofListToList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact hP _ _ _ _ _ _ _ _ hr1
    · simp only [shardProofListToList, shardHeaderListToList, List.length_cons] at hlen
      exact verifyShardsWithFloor_proofs P hP hrest prest _ _ _ _ _ _ _ (by omega) hok x hx

/-- **The witnesses of an accepted batch** are canonical zeros at zero grinding bits. -/
theorem verifyBatch_pow {sys : SysKey} {batch : StarkWire.BatchProof}
    (hok : (verifyBatchWithFloor 1 sys batch).ok ≠ 0) :
    ∀ p ∈ shardProofListToList batch.proofs, PowOk sys p := by
  have hlen : (shardProofListToList batch.proofs).length =
      (shardHeaderListToList batch.headers).length := by
    by_contra hne
    apply hok
    have hne' : shardProofListLen batch.proofs ≠ shardHeaderListLen batch.headers := by
      rw [shardProofListLen_eq, shardHeaderListLen_eq]; exact hne
    simp [verifyBatchWithFloor, hne']
  by_contra hC
  have hz : ∀ (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloor 1 sys batch.headers batch.proofs batch.pinned 0 input lch fch z0
        acc).ok = 0 := fun input lch fch z0 acc =>
    (verifyShardsWithFloor_ok_zero_or_one 1 sys _ _ _ _ _ _ _ _ _).resolve_right fun h1 =>
      hC (verifyShardsWithFloor_proofs _ (fun _ _ _ _ _ _ _ _ hs => pow_of_shard hs)
        _ _ _ _ _ _ _ _ _ hlen (by rw [h1]; decide))
  apply hok
  simp [verifyBatchWithFloor, hz]

theorem gl_zero_of_rel {x : Goldilocks} (h : U64Rel u64Zero x) : x = Goldilocks.zero := by
  apply Goldilocks.toNat_injective
  show x.toNat = (0 : Goldilocks).toNat
  rw [Goldilocks.toNat_zero]
  exact h.symm

theorem zero_of_powValid : ∀ (l : U64List) (xs : List Goldilocks),
    PowWitnessesValid 0 l → LRel U64Rel (u64ListToList l) xs → ∀ x ∈ xs, x = Goldilocks.zero
  | .nil, [], _, _, _, hx => by cases hx
  | .nil, _ :: _, _, hr, _, _ => absurd hr id
  | .cons _ _, [], _, hr, _, _ => absurd hr id
  | .cons _ rest, _ :: ys, ⟨_, hz, hv⟩, ⟨hr, hrs⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [hz rfl] at hr
      exact gl_zero_of_rel hr
    · exact zero_of_powValid rest ys hv hrs x hx

/-- **The witness check**: the mirror's witnesses of proofs related to a batch's give CertiFRI's
`Pinned.powWitnessesOk` of the batch. -/
theorem powWitnessesOk_bridge {m : SysKey} {k : Key} (hrel : SysKeyRel m k) {ps : ShardProofList}
    {a : Wire.Batch} (hps : LRel ShardRel (shardProofListToList ps) a.proofs.toList)
    (hpow : ∀ p ∈ shardProofListToList ps, PowOk m p) :
    Ix.Cert.MultiStark.Pinned.powWitnessesOk k.params a = true := by
  unfold Ix.Cert.MultiStark.Pinned.powWitnessesOk
  rw [Array.all_eq_true']
  intro proof hp
  obtain ⟨p, hpm, hsr⟩ := lrel_mem hps (Array.mem_toList_iff.mpr hp)
  obtain ⟨hc, hq⟩ := hpow p hpm
  have hfri := hsr.2.2.2.2.2.2.1
  have hcb : m.params.commitPowBits = k.params.commitPowBits := hrel.1.2.2.2.2.2.1
  have hqb : m.params.queryPowBits = k.params.queryPowBits := hrel.1.2.2.2.2.2.2.1
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨?_, ?_⟩
  · by_cases hb : k.params.commitPowBits = 0
    · right
      rw [Array.all_eq_true']
      intro x hx
      rw [← hcb] at hb
      rw [hb] at hc
      rw [zero_of_powValid _ _ hc hfri.2.1 x (Array.mem_toList_iff.mpr hx)]
      rfl
    · exact Or.inl hb
  · by_cases hb : k.params.queryPowBits = 0
    · right
      rw [← hqb] at hb
      have hz : U64Rel u64Zero proof.openingProof.queryPowWitness := by
        rw [← hq hb]; exact hfri.2.2.2.2.2
      rw [gl_zero_of_rel hz]
      rfl
    · exact Or.inl hb

/-! ## From the bytes -/

/-- **Ix's batch checks from the root verifier's acceptance**: if `verifyRootBytesWithFloor 1`
accepts the bytes of `kb`, `cb`, `pb` and CertiFRI's `decodeKey` accepts `kb` as a key `k` that
passes `Pinned.keyOk`, then `decodeBatchPinned` decodes `pb`, and the decoded batch passes the
message policy `Pinned.messagesOk` (its messages, for its number of shards), the weighted-row
bound `Pinned.batchRowsOk` and the witness check `Pinned.powWitnessesOk`; its messages read back
from `Pinned.proofMessagesBytes pb`, and `Pinned.batchPolicyOk` accepts. -/
theorem verifyRootBytesWithFloor_pinned_policy
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true) :
    ∃ a, decodeBatchPinned pb = some a ∧
      Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
        a.batch.preamble.messages = true ∧
      Ix.Cert.MultiStark.Pinned.batchRowsOk k a.batch.preamble = true ∧
      Ix.Cert.MultiStark.Pinned.powWitnessesOk k.params a.batch = true ∧
      Wire.decodeMessages (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) =
        some a.batch.preamble.messages ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk k
        (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a, ha, hrelB⟩ := hpb hpin hcan
  have hvb : (verifyBatchWithFloor 1 (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof (readSystem (ofBytes kb.data.toList)).val.params.pinning
        (ofBytes pb.data.toList)).val).ok ≠ 0 := by
    intro hz
    apply absurd hacc
    simp [verifyRootBytesWithFloor, hz]
  rw [hp1] at hvb
  have hnomem : Ix.Cert.MultiStark.Pinned.keyHasForbiddenMemseg k = false := by
    simp only [Ix.Cert.MultiStark.Pinned.keyOk, Bool.and_eq_true, Bool.not_eq_true'] at hkey
    exact hkey.2
  obtain ⟨hrows, -, -⟩ := verifyBatch_rowChecks hvb
  obtain ⟨hpairs, hw, hcount⟩ := verifyBatch_messageChecks hvb
  have hH := hrelB.1.1
  have hlenH : (shardHeaderListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length =
      a.batch.preamble.headers.size := hH.length_eq
  have hmsg : Ix.Cert.MultiStark.Pinned.messagesOk k a.batch.preamble.headers.size
      a.batch.preamble.messages = true := by
    refine messagesOk_of_mirror hrel (keyRomWidthsMirrorOk_of_rowWeights hwt) hnomem hunseg
      hrelB.1.2.1 (readBatchProof_messagesBytes 1 _) hpairs hw ?_
    rw [← hlenH, ← shardHeaderListLen_eq]
    exact hcount
  have hrw := batchRowsOk_bridge hrel hwt hH hrows
  have hpow := powWitnessesOk_bridge hrel hrelB.1.2.2 (verifyBatch_pow hvb)
  have hdm := decodeMessages_proofMessagesBytes ha (messagesWireOk_of hrelB.1.2.1 hpairs)
  refine ⟨a, ha, hmsg, hrw, hpow, hdm, ?_⟩
  unfold Ix.Cert.MultiStark.Pinned.batchPolicyOk
  rw [hdm, ha]
  simp [hmsg, hrw, hpow]

end WireBridge
