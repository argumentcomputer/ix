import IxCCAiur.Compression.RecursionEntryKeyed

/-! # The recursive verifier's entry with the canonical fold schedule (`RecursionEntryCanon`)

`CompressWrapPure.pcsFriVerify` accepts every valid multi-arity fold schedule: each round folds by
`1 .. maxLogArity`, every input height is reached by a round boundary, and the rounds end at
`logBlowup + logFinalPolyLen`. CertiFRI's multi-arity verifier accepts only the canonical schedule,
Plonky3's `foldSchedule` over the distinct LDE heights (`CertiFri.foldSchedule`,
`Fri.scheduleOfShape`), which is the one the prover emits (`p3_fri::compute_log_arity_for_round`
each round, called by multi-stark's `prover`).

`shardScheduleCanonical` checks that the commit-phase steps of a shard proof carry the canonical
schedule, computed from the shard's log-degrees and the key's parameters: `foldScheduleNat` is
`CertiFri.foldSchedule` over `NatList`, and `collectHeightsDesc` gives the distinct heights tallest
first, as `pcsFriVerify` computes them. `batchScheduleCanonical` checks every shard of a batch.

`verifyBatchBytesCoreCanon` is `RecursionEntryPure.verifyBatchBytesCore` with that check after the
proof decodes, and `verifyBatchKeyedCoreCanon` its keyed form. A fixed hop verifies a proof of one
shard without messages: `verifyBatchBytesHopCore` and `verifyBatchKeyedHopCore` also require that
shape (`batchHopShape`) and that every active circuit's quotient domain fits the two-adic
subgroup, `ld + log₂ (quotientDegreeOf maxDegree) + logBlowup ≤ 32` (`batchQuotientDomainOk`,
the bound of CertiFRI's `Stark.shapeOk`), and `verifyFixedHopWithCanon` and
`verifyFixedHopKeyedCanon` are the fixed-hop entries over them. Each accepts only what the entry
without the checks accepts, and acceptance gives the checks (`*_spec`).
-/

set_option autoImplicit false

open scoped Ix.Circuit
open StarkWire CompressWrapPure

namespace RecursionEntryCanon

/-- `min a b`. -/
@[circuit_inline]
def minNat (a b : Nat) : Nat := if a < b then a else b

/-- The log-arity of one commit round (`p3_fri::compute_log_arity_for_round`): capped by the
distance to the final height, by the distance to the next input still to be rolled in, and by
`maxLogArity`. -/
@[circuit_noinline]
def logArityForRoundNat (logHeight : Nat) (pending : NatList) (logFinal maxLogArity : Nat) : Nat :=
  let toTarget := logHeight - logFinal
  let maxFold := match pending with
    | .nil => toTarget
    | .cons next _ => minNat (logHeight - next) toTarget
  minNat maxFold maxLogArity

/-- The rounds from `logHeight` down to `logFinal`, `pending` holding the inputs not yet rolled
in, tallest first; at most `fuel` rounds. -/
@[circuit_noinline]
def foldScheduleFromNat (logFinal maxLogArity : Nat) (fuel logHeight : Nat) (pending : NatList) :
    NatList :=
  match fuel with
  | 0 => .nil
  | fuel' + 1 =>
    if logHeight ≤ logFinal then .nil
    else
      let la := logArityForRoundNat logHeight pending logFinal maxLogArity
      let folded := logHeight - la
      let pending' := match pending with
        | .nil => NatList.nil
        | .cons next rest => if next == folded then rest else pending
      .cons la (foldScheduleFromNat logFinal maxLogArity fuel' folded pending')
termination_by structural fuel

/-- The canonical schedule for the distinct input heights `hs` (tallest first). -/
@[circuit_noinline]
def foldScheduleNat (hs : NatList) (logFinal maxLogArity : Nat) : NatList :=
  match hs with
  | .nil => .nil
  | .cons tallest rest => foldScheduleFromNat logFinal maxLogArity (tallest - logFinal) tallest rest

/-- `1` iff the shard proof's commit-phase log-arities are the canonical schedule of its
log-degrees under the parameters `p`. -/
@[circuit_noinline]
def shardScheduleCanonical (p : SysParams) (proof : ShardProof) : Nat :=
  assertSameNatList (extractStepArities proof.openingProof.commitPhaseOpenings)
    (foldScheduleNat (collectHeightsDesc proof.logDegrees p.logBlowup .nil)
      (p.logBlowup + p.logFinalPolyLen) p.maxLogArity)

/-- `1` iff every shard proof has the canonical schedule. -/
@[circuit_noinline]
def shardsScheduleCanonical (p : SysParams) (proofs : ShardProofList) : Nat :=
  match proofs with
  | .nil => 1
  | .cons proof rest =>
    if shardScheduleCanonical p proof == 0 then 0 else shardsScheduleCanonical p rest
termination_by structural proofs

/-- `1` iff every shard proof of the batch has the canonical schedule under the key's
parameters. -/
@[circuit_inline]
def batchScheduleCanonical (sys : SysKey) (batch : BatchProof) : Nat :=
  shardsScheduleCanonical sys.params batch.proofs

/-- `RecursionEntryPure.verifyBatchBytesCore`, rejecting a batch with a shard whose fold schedule
is not canonical. -/
@[circuit_noinline]
def verifyBatchBytesCoreCanon (enforceFloor : Nat) (keyBytes claimsBytes proofBytes : ByteList) :
    Nat :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then 0
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then 0
    else
      let pBatch := readBatchProof pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then 0
      else if batchScheduleCanonical pSys.val pBatch.val == 0 then 0
      else
        let vb := verifyBatchWithFloor enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then 0
        else assertSameClaims vb.claims pClaims.val

/-- `RecursionEntryKeyed.verifyBatchKeyedCore` with the canonical-schedule check. -/
@[circuit_noinline]
def verifyBatchKeyedCoreCanon (enforceFloor : Nat) (sys : SysKey)
    (claimsBytes proofBytes : ByteList) : Nat :=
  let pClaims := readClaims claimsBytes
  if pClaims.ok == 0 then 0
  else
    let pBatch := readBatchProof sys.params.pinning proofBytes
    if pBatch.ok == 0 then 0
    else if batchScheduleCanonical sys pBatch.val == 0 then 0
    else
      let vb := verifyBatchWithFloor enforceFloor sys pBatch.val
      if vb.ok == 0 then 0
      else assertSameClaims vb.claims pClaims.val

/-- `1` iff the batch has one shard header, one shard proof and no messages: the shape of a fixed
hop's proof, a proof of one shard. -/
@[circuit_noinline]
def batchHopShape (batch : BatchProof) : Nat :=
  match batch.headers, batch.proofs, batch.messages with
  | .cons _ .nil, .cons _ .nil, .nil => 1
  | _, _, _ => 0

/-- `log₂ (quotientDegreeOf md)`. -/
@[circuit_inline]
def qlogOfMaxDegree (md : Nat) : Nat :=
  if md ≤ 2 then 0
  else if md == 3 then 1
  else if md ≤ 5 then 2
  else if md ≤ 9 then 3
  else if md ≤ 17 then 4
  else 5

/-- `1` iff `ld + qlogOfMaxDegree maxDegree + lb ≤ 32` for every circuit of `circuits` set in the
bitmap `active`, `ld` the next entry of `logDegrees` (one per set bit, as `oodLoop` reads them). -/
@[circuit_noinline]
def circuitsQuotientDomainOk (lb : Nat) (circuits : SysCircuitList) (active logDegrees : NatList) :
    Nat :=
  match circuits with
  | .nil => match active with | .nil => 1 | .cons _ _ => 0
  | .cons circ rest =>
    match active with
    | .nil => 0
    | .cons b aRest =>
      if b == 0 then circuitsQuotientDomainOk lb rest aRest logDegrees
      else
        match logDegrees with
        | .nil => 0
        | .cons ld ldRest =>
          if ld + qlogOfMaxDegree circ.maxDegree + lb ≤ 32 then
            circuitsQuotientDomainOk lb rest aRest ldRest
          else 0
termination_by structural circuits

/-- `1` iff every active circuit's quotient domain in the shard proof fits the two-adic subgroup
under the parameters `p`. -/
@[circuit_inline]
def shardQuotientDomainOk (p : SysParams) (circuits : SysCircuitList) (proof : ShardProof) : Nat :=
  circuitsQuotientDomainOk p.logBlowup circuits proof.active proof.logDegrees

/-- `1` iff `shardQuotientDomainOk` holds for every shard proof. -/
@[circuit_noinline]
def shardsQuotientDomainOk (p : SysParams) (circuits : SysCircuitList) (proofs : ShardProofList) :
    Nat :=
  match proofs with
  | .nil => 1
  | .cons proof rest =>
    if shardQuotientDomainOk p circuits proof == 0 then 0
    else shardsQuotientDomainOk p circuits rest
termination_by structural proofs

/-- `1` iff every shard proof of the batch passes `shardQuotientDomainOk` under the key. -/
@[circuit_inline]
def batchQuotientDomainOk (sys : SysKey) (batch : BatchProof) : Nat :=
  shardsQuotientDomainOk sys.params sys.circuits batch.proofs

/-- `1` iff the claims are none, or one claim of at most `messageLenMax sys.circuits 3` words:
CertiFRI's claim bounds at the Aiur profile (`WireBridge.ClaimsBound`), which the batch verifier
does not enforce. -/
@[circuit_inline]
def claimsHopOk (sys : SysKey) (claims : U64ListList) : Nat :=
  match claims with
  | .nil => 1
  | .cons c .nil => if u64ListLen c ≤ messageLenMax sys.circuits 3 then 1 else 0
  | _ => 0

/-- `verifyBatchBytesCoreCanon`, rejecting a batch that is not one shard without messages or whose
quotient domains do not fit, and claims beyond `claimsHopOk`. -/
@[circuit_noinline]
def verifyBatchBytesHopCore (enforceFloor : Nat) (keyBytes claimsBytes proofBytes : ByteList) :
    Nat :=
  let pSys := readSystem keyBytes
  if pSys.ok == 0 then 0
  else
    let pClaims := readClaims claimsBytes
    if pClaims.ok == 0 then 0
    else if claimsHopOk pSys.val pClaims.val == 0 then 0
    else
      let pBatch := readBatchProof pSys.val.params.pinning proofBytes
      if pBatch.ok == 0 then 0
      else if batchHopShape pBatch.val == 0 then 0
      else if batchScheduleCanonical pSys.val pBatch.val == 0 then 0
      else if batchQuotientDomainOk pSys.val pBatch.val == 0 then 0
      else
        let vb := verifyBatchWithFloor enforceFloor pSys.val pBatch.val
        if vb.ok == 0 then 0
        else assertSameClaims vb.claims pClaims.val

/-- `verifyBatchKeyedCoreCanon`, rejecting a batch that is not one shard without messages or whose
quotient domains do not fit, and claims beyond `claimsHopOk`. -/
@[circuit_noinline]
def verifyBatchKeyedHopCore (enforceFloor : Nat) (sys : SysKey)
    (claimsBytes proofBytes : ByteList) : Nat :=
  let pClaims := readClaims claimsBytes
  if pClaims.ok == 0 then 0
  else if claimsHopOk sys pClaims.val == 0 then 0
  else
    let pBatch := readBatchProof sys.params.pinning proofBytes
    if pBatch.ok == 0 then 0
    else if batchHopShape pBatch.val == 0 then 0
    else if batchScheduleCanonical sys pBatch.val == 0 then 0
    else if batchQuotientDomainOk sys pBatch.val == 0 then 0
    else
      let vb := verifyBatchWithFloor enforceFloor sys pBatch.val
      if vb.ok == 0 then 0
      else assertSameClaims vb.claims pClaims.val

/-- `RecursionEntryKeyed.verifyFixedHopWith` over `verifyBatchBytesHopCore`. -/
@[circuit_noinline]
def verifyFixedHopWithCanon (pinned reserved statement : Digest32Words)
    (vk claims proof : ByteList) : Nat :=
  if reserved.w0 != 0 || reserved.w1 != 0 || reserved.w2 != 0 || reserved.w3 != 0 ||
     reserved.w4 != 0 || reserved.w5 != 0 || reserved.w6 != 0 || reserved.w7 != 0 then 0
  else
    let keyDigest := blake3HashBytes vk
    if RecursionEntryPure.digestWordsEqNat (packDigest keyDigest) pinned == 0 then 0
    else
      let claimsDigest := blake3HashBytes claims
      let stmt := packDigest (blake3HashBytes (statementPreimage keyDigest claimsDigest))
      if RecursionEntryPure.digestWordsEqNat stmt statement == 0 then 0
      else verifyBatchBytesHopCore 1 vk claims proof

/-- `RecursionEntryKeyed.verifyFixedHopKeyed` over `verifyBatchKeyedHopCore`. -/
@[circuit_noinline]
def verifyFixedHopKeyedCanon (D0 : Digest32) (K0 : SysKey) (reserved statement : Digest32Words)
    (claims proof : ByteList) : Nat :=
  if reserved.w0 != 0 || reserved.w1 != 0 || reserved.w2 != 0 || reserved.w3 != 0 ||
     reserved.w4 != 0 || reserved.w5 != 0 || reserved.w6 != 0 || reserved.w7 != 0 then 0
  else
    let claimsDigest := blake3HashBytes claims
    let stmt := packDigest (blake3HashBytes (statementPreimage D0 claimsDigest))
    if RecursionEntryPure.digestWordsEqNat stmt statement == 0 then 0
    else verifyBatchKeyedHopCore 1 K0 claims proof

/-! ## What acceptance gives -/

/-- Every shard of the batch the proof bytes decode to, under the key bytes' parameters, carries
the canonical fold schedule. -/
def ScheduleCanonicalBytes (vk proof : ByteList) : Prop :=
  batchScheduleCanonical (readSystem vk).val
    (readBatchProof (readSystem vk).val.params.pinning proof).val = 1

/-- Every shard of the batch the proof bytes decode to under `sys` carries the canonical fold
schedule. -/
def ScheduleCanonicalKeyed (sys : SysKey) (proof : ByteList) : Prop :=
  batchScheduleCanonical sys (readBatchProof sys.params.pinning proof).val = 1

theorem shardsScheduleCanonical_ok01 (p : SysParams) :
    ∀ proofs : ShardProofList, shardsScheduleCanonical p proofs = 0 ∨
      shardsScheduleCanonical p proofs = 1
  | .nil => Or.inr rfl
  | .cons proof rest => by
    unfold shardsScheduleCanonical
    split
    · exact Or.inl rfl
    · exact shardsScheduleCanonical_ok01 p rest

theorem batchScheduleCanonical_eq_one {sys : SysKey} {batch : BatchProof}
    (h : ¬(batchScheduleCanonical sys batch == 0) = true) :
    batchScheduleCanonical sys batch = 1 := by
  rcases shardsScheduleCanonical_ok01 sys.params batch.proofs with h0 | h0
  · exact absurd (by simp [batchScheduleCanonical, h0]) h
  · exact h0

theorem verifyBatchBytesCoreCanon_spec {e : Nat} {kb cb pb : ByteList}
    (h : verifyBatchBytesCoreCanon e kb cb pb = 1) :
    RecursionEntryPure.verifyBatchBytesCore e kb cb pb = 1 ∧ ScheduleCanonicalBytes kb pb := by
  unfold verifyBatchBytesCoreCanon at h
  unfold RecursionEntryPure.verifyBatchBytesCore ScheduleCanonicalBytes
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i h1
  rw [ite_eq_right h1]
  split at h
  · cases h
  rename_i h2
  rw [ite_eq_right h2]
  split at h
  · cases h
  rename_i h3
  rw [ite_eq_right h3]
  split at h
  · cases h
  rename_i h4
  exact ⟨h, batchScheduleCanonical_eq_one h4⟩

theorem verifyBatchKeyedCoreCanon_spec {e : Nat} {sys : SysKey} {cb pb : ByteList}
    (h : verifyBatchKeyedCoreCanon e sys cb pb = 1) :
    RecursionEntryKeyed.verifyBatchKeyedCore e sys cb pb = 1 ∧ ScheduleCanonicalKeyed sys pb := by
  unfold verifyBatchKeyedCoreCanon at h
  unfold RecursionEntryKeyed.verifyBatchKeyedCore ScheduleCanonicalKeyed
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i h2
  rw [ite_eq_right h2]
  split at h
  · cases h
  rename_i h3
  rw [ite_eq_right h3]
  split at h
  · cases h
  rename_i h4
  exact ⟨h, batchScheduleCanonical_eq_one h4⟩

/-- The batch the proof bytes decode to, under the key bytes' pinning flag, is one shard without
messages. -/
def HopShapeBytes (vk proof : ByteList) : Prop :=
  batchHopShape (readBatchProof (readSystem vk).val.params.pinning proof).val = 1

/-- The batch the proof bytes decode to under `sys` is one shard without messages. -/
def HopShapeKeyed (sys : SysKey) (proof : ByteList) : Prop :=
  batchHopShape (readBatchProof sys.params.pinning proof).val = 1

/-- Every active circuit's quotient domain in every shard of the batch the proof bytes decode to,
under the key bytes' parameters, fits the two-adic subgroup. -/
def QuotientDomainBytes (vk proof : ByteList) : Prop :=
  batchQuotientDomainOk (readSystem vk).val
    (readBatchProof (readSystem vk).val.params.pinning proof).val = 1

/-- The claims bytes decode to claims passing `claimsHopOk` under the key bytes' system. -/
def ClaimsHopBytes (vk claims : ByteList) : Prop :=
  claimsHopOk (readSystem vk).val (readClaims claims).val = 1

/-- `ClaimsHopBytes` for the key `sys`. -/
def ClaimsHopKeyed (sys : SysKey) (claims : ByteList) : Prop :=
  claimsHopOk sys (readClaims claims).val = 1

theorem claimsHopOk_eq_one {sys : SysKey} {claims : U64ListList}
    (h : ¬(claimsHopOk sys claims == 0) = true) : claimsHopOk sys claims = 1 := by
  unfold claimsHopOk at h ⊢
  split
  · rfl
  · split <;> simp_all
  · simp_all

theorem claimsHopOk_spec {sys : SysKey} {claims : U64ListList} (h : claimsHopOk sys claims = 1) :
    claims = .nil ∨ ∃ c, claims = .cons c .nil ∧ u64ListLen c ≤ messageLenMax sys.circuits 3 := by
  unfold claimsHopOk at h
  split at h
  · exact Or.inl rfl
  · rename_i c
    split at h
    · exact Or.inr ⟨c, rfl, by assumption⟩
    · cases h
  · cases h

/-- `QuotientDomainBytes` for the key `sys`. -/
def QuotientDomainKeyed (sys : SysKey) (proof : ByteList) : Prop :=
  batchQuotientDomainOk sys (readBatchProof sys.params.pinning proof).val = 1

theorem shardsQuotientDomainOk_ok01 (p : SysParams) (circuits : SysCircuitList) :
    ∀ proofs : ShardProofList, shardsQuotientDomainOk p circuits proofs = 0 ∨
      shardsQuotientDomainOk p circuits proofs = 1
  | .nil => Or.inr rfl
  | .cons proof rest => by
    unfold shardsQuotientDomainOk
    split
    · exact Or.inl rfl
    · exact shardsQuotientDomainOk_ok01 p circuits rest

theorem batchQuotientDomainOk_eq_one {sys : SysKey} {batch : BatchProof}
    (h : ¬(batchQuotientDomainOk sys batch == 0) = true) : batchQuotientDomainOk sys batch = 1 := by
  rcases shardsQuotientDomainOk_ok01 sys.params sys.circuits batch.proofs with h0 | h0
  · exact absurd (by simp [batchQuotientDomainOk, h0]) h
  · exact h0

theorem batchHopShape_spec (batch : BatchProof) :
    batchHopShape batch = 1 ↔ ∃ h p, batch.headers = .cons h .nil ∧
      batch.proofs = .cons p .nil ∧ batch.messages = .nil := by
  obtain ⟨hs, ms, ps, pn⟩ := batch
  rcases hs with _ | ⟨h, _ | ⟨h', hs⟩⟩ <;> rcases ps with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;>
    rcases ms with _ | ⟨m, ms⟩ <;> simp [batchHopShape]

theorem batchHopShape_eq_one {batch : BatchProof} (h : ¬(batchHopShape batch == 0) = true) :
    batchHopShape batch = 1 := by
  have h01 : batchHopShape batch = 0 ∨ batchHopShape batch = 1 := by
    unfold batchHopShape
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rcases h01 with h0 | h0
  · simp [h0] at h
  · exact h0

theorem verifyBatchBytesHopCore_spec {e : Nat} {kb cb pb : ByteList}
    (h : verifyBatchBytesHopCore e kb cb pb = 1) :
    RecursionEntryPure.verifyBatchBytesCore e kb cb pb = 1 ∧ ScheduleCanonicalBytes kb pb ∧
      HopShapeBytes kb pb ∧ QuotientDomainBytes kb pb ∧ ClaimsHopBytes kb cb := by
  unfold verifyBatchBytesHopCore at h
  unfold RecursionEntryPure.verifyBatchBytesCore ScheduleCanonicalBytes HopShapeBytes
    QuotientDomainBytes ClaimsHopBytes
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i h1
  rw [ite_eq_right h1]
  split at h
  · cases h
  rename_i h2
  rw [ite_eq_right h2]
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i h3
  rw [ite_eq_right h3]
  split at h
  · cases h
  rename_i h5
  split at h
  · cases h
  rename_i h4
  split at h
  · cases h
  rename_i h6
  exact ⟨h, batchScheduleCanonical_eq_one h4, batchHopShape_eq_one h5,
    batchQuotientDomainOk_eq_one h6, claimsHopOk_eq_one hc⟩

theorem verifyBatchKeyedHopCore_spec {e : Nat} {sys : SysKey} {cb pb : ByteList}
    (h : verifyBatchKeyedHopCore e sys cb pb = 1) :
    RecursionEntryKeyed.verifyBatchKeyedCore e sys cb pb = 1 ∧ ScheduleCanonicalKeyed sys pb ∧
      HopShapeKeyed sys pb ∧ QuotientDomainKeyed sys pb ∧ ClaimsHopKeyed sys cb := by
  unfold verifyBatchKeyedHopCore at h
  unfold RecursionEntryKeyed.verifyBatchKeyedCore ScheduleCanonicalKeyed HopShapeKeyed
    QuotientDomainKeyed ClaimsHopKeyed
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i h2
  rw [ite_eq_right h2]
  split at h
  · cases h
  rename_i hc
  split at h
  · cases h
  rename_i h3
  rw [ite_eq_right h3]
  split at h
  · cases h
  rename_i h5
  split at h
  · cases h
  rename_i h4
  split at h
  · cases h
  rename_i h6
  exact ⟨h, batchScheduleCanonical_eq_one h4, batchHopShape_eq_one h5,
    batchQuotientDomainOk_eq_one h6, claimsHopOk_eq_one hc⟩

theorem verifyFixedHopWithCanon_spec {pinned reserved statement : Digest32Words}
    {vk claims proof : ByteList}
    (h : verifyFixedHopWithCanon pinned reserved statement vk claims proof = 1) :
    RecursionEntryKeyed.verifyFixedHopWith pinned reserved statement vk claims proof = 1 ∧
      ScheduleCanonicalBytes vk proof ∧ HopShapeBytes vk proof ∧
        QuotientDomainBytes vk proof ∧ ClaimsHopBytes vk claims := by
  unfold verifyFixedHopWithCanon at h
  unfold RecursionEntryKeyed.verifyFixedHopWith
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i h1
  rw [ite_eq_right h1]
  split at h
  · cases h
  rename_i h2
  rw [ite_eq_right h2]
  split at h
  · cases h
  rename_i h3
  rw [ite_eq_right h3]
  exact verifyBatchBytesHopCore_spec h

theorem verifyFixedHopKeyedCanon_spec {D0 : Digest32} {K0 : SysKey}
    {reserved statement : Digest32Words} {claims proof : ByteList}
    (h : verifyFixedHopKeyedCanon D0 K0 reserved statement claims proof = 1) :
    RecursionEntryKeyed.verifyFixedHopKeyed D0 K0 reserved statement claims proof = 1 ∧
      ScheduleCanonicalKeyed K0 proof ∧ HopShapeKeyed K0 proof ∧
        QuotientDomainKeyed K0 proof ∧ ClaimsHopKeyed K0 claims := by
  unfold verifyFixedHopKeyedCanon at h
  unfold RecursionEntryKeyed.verifyFixedHopKeyed
  dsimp only at h ⊢
  split at h
  · cases h
  rename_i h1
  rw [ite_eq_right h1]
  split at h
  · cases h
  rename_i h3
  rw [ite_eq_right h3]
  exact verifyBatchKeyedHopCore_spec h

/-! ## The keyed entries -/

theorem verifyBatchBytesCoreCanon_eq_keyed (enforceFloor : Nat) (vk0 : ByteList) (K0 : SysKey)
    (hSys : readSystem vk0 = { ok := 1, val := K0, rest := .nil })
    (claimsBytes proofBytes : ByteList) :
    verifyBatchBytesCoreCanon enforceFloor vk0 claimsBytes proofBytes =
      verifyBatchKeyedCoreCanon enforceFloor K0 claimsBytes proofBytes := by
  have h10 : ((1 : Nat) == 0) = false := rfl
  simp only [verifyBatchBytesCoreCanon, verifyBatchKeyedCoreCanon, hSys, h10,
    Bool.false_eq_true, ite_false]

theorem verifyBatchBytesHopCore_eq_keyed (enforceFloor : Nat) (vk0 : ByteList) (K0 : SysKey)
    (hSys : readSystem vk0 = { ok := 1, val := K0, rest := .nil })
    (claimsBytes proofBytes : ByteList) :
    verifyBatchBytesHopCore enforceFloor vk0 claimsBytes proofBytes =
      verifyBatchKeyedHopCore enforceFloor K0 claimsBytes proofBytes := by
  have h10 : ((1 : Nat) == 0) = false := rfl
  simp only [verifyBatchBytesHopCore, verifyBatchKeyedHopCore, hSys, h10,
    Bool.false_eq_true, ite_false]

theorem verifyFixedHopWithCanon_eq_keyed (vk0 : ByteList) (D0 : Digest32) (K0 : SysKey)
    (hDigest : blake3HashBytes vk0 = D0)
    (hSys : readSystem vk0 = { ok := 1, val := K0, rest := .nil })
    (reserved statement : Digest32Words) (claims proof : ByteList) :
    verifyFixedHopWithCanon (packDigest D0) reserved statement vk0 claims proof =
      verifyFixedHopKeyedCanon D0 K0 reserved statement claims proof := by
  have h10 : ((1 : Nat) == 0) = false := rfl
  simp only [verifyFixedHopWithCanon, verifyFixedHopKeyedCanon, hDigest,
    RecursionEntryKeyed.digestWordsEqNat_self, h10, Bool.false_eq_true, ite_false,
    verifyBatchBytesHopCore_eq_keyed 1 vk0 K0 hSys]

/-! ## Plonky3's schedule vectors -/

#guard foldScheduleNat (.cons 10 .nil) 2 3 == .cons 3 (.cons 3 (.cons 2 .nil))
#guard foldScheduleNat (.cons 10 (.cons 6 .nil)) 2 3 == .cons 3 (.cons 1 (.cons 3 (.cons 1 .nil)))
#guard foldScheduleNat .nil 2 3 == .nil
#guard foldScheduleNat (.cons 16 .nil) 12 3 == .cons 3 (.cons 1 .nil)

/-! ## The shape of a fixed hop's proof -/

private def guardShard : ShardProof :=
  { active := .cons 1 .nil
    commitments := { stage1 := .nil, stage2 := .nil, quotient := .nil }
    intermediateAccs := .nil
    logDegrees := .cons 12 .nil
    openingProof := { dummyFriProof with
      commitPhaseOpenings := .cons { logArity := 3, siblingValues := .nil, openingProof := .nil }
        (.cons { logArity := 1, siblingValues := .nil, openingProof := .nil } .nil) }
    quotientOpened := .nil
    preprocessedOpened := .noPreprocessed
    stage1Opened := .nil
    stage2Opened := .nil }

private def guardHeader : ShardHeader :=
  { active := .cons 1 .nil, stage1 := .nil, logDegrees := .cons 12 .nil, claims := .nil }

private def guardParams : SysParams :=
  { logBlowup := 4, capHeight := 0, logFinalPolyLen := 8, maxLogArity := 3, numQueries := 55
    commitPowBits := 0, queryPowBits := 30, pinning := 1 }

-- One shard proof, folding 16 -> 13 -> 12, the canonical schedule `[3, 1]`.
#guard shardScheduleCanonical guardParams guardShard == 1
-- The same shard folding `[1, 3]` is rejected.
#guard shardScheduleCanonical guardParams { guardShard with openingProof := { dummyFriProof with
  commitPhaseOpenings := .cons { logArity := 1, siblingValues := .nil, openingProof := .nil }
    (.cons { logArity := 3, siblingValues := .nil, openingProof := .nil } .nil) } } == 0
private def guardBatch (hs : ShardHeaderList) (ps : ShardProofList) : BatchProof :=
  { headers := hs, messages := .nil, proofs := ps, pinned := .nil }

-- One header, one shard proof and no messages: a fixed hop's proof.
#guard batchHopShape (guardBatch (.cons guardHeader .nil) (.cons guardShard .nil)) == 1
-- Two shards are rejected.
#guard batchHopShape (guardBatch (.cons guardHeader (.cons guardHeader .nil))
  (.cons guardShard (.cons guardShard .nil))) == 0
#guard batchHopShape
  (guardBatch (.cons guardHeader .nil) (.cons guardShard (.cons guardShard .nil))) == 0

/-! ## The quotient domain -/

private def guardCircuit (md : Nat) : SysCircuit :=
  { nodes := .nil, nodeCount := 0, zeros := .nil, maxDegree := md, lookups := .nil
    lookupGroupSize := 0, mainWidth := 0, prepWidth := 0, prepHeight := 0, stage2Width := 0 }

private def guardSys (md : Nat) : SysKey :=
  { params := guardParams, transcriptLimbs := .nil, circuits := .cons (guardCircuit md) .nil
    prepCommit := .noCommit, prepIndices := .cons .noIdx .nil }

#guard (List.range 34).all fun d => 2 ^ qlogOfMaxDegree d == quotientDegreeOf d
-- A degree-3 circuit (quotient degree 2) at log-degree 12 and `lb = 4`: `12 + 1 + 4 ≤ 32`.
#guard batchQuotientDomainOk (guardSys 3)
  (guardBatch (.cons guardHeader .nil) (.cons guardShard .nil)) == 1
-- At log-degree 28 the quotient domain needs `28 + 1 + 4 = 33 > 32` bits: rejected.
#guard batchQuotientDomainOk (guardSys 3)
  (guardBatch (.cons guardHeader .nil) (.cons { guardShard with logDegrees := .cons 28 .nil } .nil))
  == 0
-- At log-degree 27 it fits exactly.
#guard batchQuotientDomainOk (guardSys 3)
  (guardBatch (.cons guardHeader .nil) (.cons { guardShard with logDegrees := .cons 27 .nil } .nil))
  == 1
-- An inactive circuit consumes no log-degree and is not checked.
#guard circuitsQuotientDomainOk 4 (.cons (guardCircuit 33) (.cons (guardCircuit 3) .nil))
  (.cons 0 (.cons 1 .nil)) (.cons 27 .nil) == 1
#guard circuitsQuotientDomainOk 4 (.cons (guardCircuit 33) (.cons (guardCircuit 3) .nil))
  (.cons 1 (.cons 1 .nil)) (.cons 27 (.cons 27 .nil)) == 0

end RecursionEntryCanon
