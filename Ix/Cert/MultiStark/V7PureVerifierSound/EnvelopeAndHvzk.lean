import Ix.Cert.MultiStark.V7PureVerifierSound.KeyDecode
import Ix.Cert.MultiStark.V7PureVerifierSound.Preamble
import Ix.Cert.V7.Envelope
import CryptixProofs.CertiFRI.Exec.Zk.V7ZkFp5Hvzk

/-! # Executed `v7-zk` Verifier Guards, `V7Header` Envelope Framing & ROM HVZK (`Ix.Cert.MultiStark.V7PureVerifierSound.EnvelopeAndHvzk`)

Certifies:
1. Executed hiding `v7-zk` (`F9 02`) verifier guards (`verifyProtocolV7ZkBytes_sound_guards`),
2. `V7Header.decode` envelope framing & digest-binding parity (`verifyV7EnvelopeBytes_sound_guards`,
   `verifyV7ZkEnvelopeBytes_sound_guards`), and
3. Full Protocol `v7-zk` `Fp5Model + Salt64 + Digest64` ROM HVZK composition (both indexed-leaf and
   shipped unindexed-leaf `UnindexedSaltedAns` theorems).
-/

set_option autoImplicit false

open private MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing
  from MultiStark.Modules.V7.PureVerifierV7

namespace Ix.Cert.MultiStark.V7PureVerifierSound

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.P3.V7
open Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.CertiFRI.P3.GoldilocksExt5
open Cryptix.CertiFRI.Exec
open Cryptix.CertiFRI.P3.Exec
open Cryptix.CertiFRI.Oracle
open Cryptix.CertiFRI.Zk
open Cryptix.Merkle.Blake2b8Way
open MultiStark.V7.PureVerifierV7

/-! ## Executed `v7-zk` Verifier Guards & `V7Header` Envelope Framing -/

private theorem and4_bool_true {a b c d : Bool} (h : (a && b && c && d) = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private theorem pack_zk_chal_guards {σ : Type}
    {chal : Challenger σ Goldilocks GoldilocksExt5 Digest64} {init : σ}
    {hp : HidingParams} {sys : System Goldilocks Digest64}
    {pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
      v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof}
    (hmsgOk :
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      (messagesAccumulator lc.1 lc.2.1
        (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))).1 = true)
    (hz0Ok : chal.ok (chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))).2 = true)
    (hlcOk : chal.ok (lookupChallenges chal (chal.observeAll
      (chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))).2
      (pinnedMessage pb.pinned))).2.2 = true)
    (hresZero :
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      let messages := messagesAccumulator lc.1 lc.2.1
        (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 = 0)
    (hshardsClean :
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun (pair, shard) =>
        let header := pair.1
        let proof := pair.2
        let acc := claimsAccumulator lc.1 lc.2.1 header.claims
        let ch := mainChallenges chal (chal.observe lc.2.2 (observeNat shard)) proof
        shapeOkZk hp sys proof &&
        header.active == proof.active &&
        header.stage1Commit == proof.stage1Commit &&
        header.logDegrees == proof.logDegrees &&
        acc.1 &&
        chal.ok ch.state &&
        zetaOkZk sys proof ch.zeta &&
        constraintsOkZk sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta) = true)
    (hshardsFri :
      let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
      ∀ pair shard, (pair, shard) ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
        let proof := pair.2
        let ch := mainChallenges chal (chal.observe lc.2.2 (observeNat shard)) proof
        ∃ claims : Array (CommitmentOpening GoldilocksExt5 Digest64),
          tensorCapOk sys.fri (claimShape claims) = true ∧
          verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs chal
            ch.state sys.fri claims proof.openingProof = true) :
    ∃ (σ' : Type) (chal' : Challenger σ' Goldilocks GoldilocksExt5 Digest64) (init' : σ'),
      let z0 := chal'.sampleExt (chal'.observeAll init' (batchFirstMessage sys pb.batch.preamble))
      let lc := lookupChallenges chal' (chal'.observeAll z0.2 (pinnedMessage pb.pinned))
      let messages := messagesAccumulator lc.1 lc.2.1
        (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
      chal'.ok z0.2 = true ∧
      chal'.ok lc.2.2 = true ∧
      messages.1 = true ∧
      pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 = 0 ∧
      (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun (pair, shard) =>
        let header := pair.1
        let proof := pair.2
        let acc := claimsAccumulator lc.1 lc.2.1 header.claims
        let ch := mainChallenges chal' (chal'.observe lc.2.2 (observeNat shard)) proof
        shapeOkZk hp sys proof &&
        header.active == proof.active &&
        header.stage1Commit == proof.stage1Commit &&
        header.logDegrees == proof.logDegrees &&
        acc.1 &&
        chal'.ok ch.state &&
        zetaOkZk sys proof ch.zeta &&
        constraintsOkZk sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta) = true ∧
      (∀ pair shard, (pair, shard) ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
        let proof := pair.2
        let ch := mainChallenges chal' (chal'.observe lc.2.2 (observeNat shard)) proof
        ∃ claims : Array (CommitmentOpening GoldilocksExt5 Digest64),
          tensorCapOk sys.fri (claimShape claims) = true ∧
          verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs chal'
            ch.state sys.fri claims proof.openingProof = true) :=
  ⟨σ, chal, init, hz0Ok, hlcOk, hmsgOk, hresZero, hshardsClean, hshardsFri⟩

/-- **Executed Hiding `v7-zk` Verifier Guard Theorem (`verifyProtocolV7ZkBytes_sound_guards`):**
From `V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true`, extracts EVERY
ZK key (layout `9`, `fixedOuterShape = 1`, `8 ≤ randomizerWidth`, `minLogDegree ≤ v7MaxLogDegree`),
preamble, claim-binding, PoW, AND unfolded `verifyBatchPinnedZk` guard including explicit
challenger health (`z0.2.ok = true`, `lc.2.2.ok = true`, `∀ shard, ch.state.ok = true`), per-shard
`tensorCapOk`, and executed `verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs ... = true`. -/
theorem verifyProtocolV7ZkBytes_sound_guards {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    ∃ (k : DecodedV7ZkKey) (expected : Array (Array Goldilocks))
      (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
        v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof),
      V7PureVerifier.decodeV7ZkKey vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      decodeV7ZkProofBytes proofBytes = some pb ∧
      -- Layout 9 & ZK key guards
      (∃ rest, u16 vkBytes.data.toList = some (9, rest)) ∧
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true ∧
      1 < k.sys.fri.maxLogArity ∧
      8 ≤ k.hidingParams.randomizerWidth ∧
      k.hidingParams.minLogDegree ≤ v7MaxLogDegree k.sys.fri.logBlowup true ∧
      k.sys.maxLogDegree = v7MaxLogDegree k.sys.fri.logBlowup true ∧
      Admissible.fixedOk k.sys = true ∧
      admissibleHeightOkV7 true k.hidingParams.minLogDegree k.sys = true ∧
      Admissible.mainWidthOk k.sys = true ∧
      Admissible.lookupsPlainOk k.sys = true ∧
      pinningOkV7 true k.sys = true ∧
      V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      (∀ c ∈ k.sys.circuits,
        c.graph.zeros.all (fun z => decide (z < Admissible.plainPrefixLen c.graph.nodes)) = true) ∧
      (∃ circuits : Array KeyCircuit,
        ∃ hcsz : circuits.size = k.sys.circuits.size,
        ∀ i (hi : i < circuits.size),
          (k.sys.circuits[i]'(hcsz ▸ hi)).graph = (circuits[i]'hi).graph ∧
          v7KeyCircuitValidated k.sys.fri.logBlowup true (circuits[i]'hi)) ∧
      -- Preamble guards
      V7PureVerifier.v7BatchPreambleOk true k.hidingParams.minLogDegree
        k.hidingParams.randomizerWidth k.sys pb = true ∧
      1 ≤ pb.batch.preamble.headers.size ∧
      pb.batch.preamble.headers.size ≤ V7_MAX_BATCH_SHARDS ∧
      pb.batch.proofs.size = pb.batch.preamble.headers.size ∧
      Admissible.fixedActiveOk k.sys pb.batch.preamble = true ∧
      checkClosurePairsV7 (V7PureVerifier.ixV7RomPolicy.romWidths k.sys.circuits)
        pb.batch.preamble.headers.size pb.batch.preamble.messages = true ∧
      Admissible.preambleRows (fun c => max 1 (V7PureVerifier.ixV7RomPolicy.circuitRowWeight c)) k.sys pb.batch.preamble ≤
        MAX_BATCH_ROWS ∧
      (∀ hdr ∈ pb.batch.preamble.headers,
        v7ShardLinearTensorCapOk true k.hidingParams.randomizerWidth k.sys hdr = true) ∧
      -- Claim binding & canonical PoW
      pb.batch.preamble.headers.foldl (fun acc hdr => acc ++ hdr.claims) #[] = expected ∧
      (pb.batch.proofs.all fun p =>
        (k.sys.fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0)) &&
        (k.sys.fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)) = true ∧
      -- Executed `verifyBatchPinnedZk` guards + `v7Challenger.ok = true` + multi-arity FRI check
      pinsOk k.sys pb.batch.preamble pb.pinned = true ∧
      (∃ (σ : Type) (chal : Challenger σ Goldilocks GoldilocksExt5 Digest64) (init : σ),
        let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage k.sys pb.batch.preamble))
        let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
        let messages := messagesAccumulator lc.1 lc.2.1
          (pb.batch.preamble.messages.toList.map fun m => (m.args, m.multiplicity))
        chal.ok z0.2 = true ∧
        chal.ok lc.2.2 = true ∧
        messages.1 = true ∧
        pb.batch.proofs.foldl (fun total proof => total + residual proof) messages.2 = 0 ∧
        (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx.all (fun (pair, shard) =>
          let header := pair.1
          let proof := pair.2
          let acc := claimsAccumulator lc.1 lc.2.1 header.claims
          let ch := mainChallenges chal (chal.observe lc.2.2 (observeNat shard)) proof
          shapeOkZk k.hidingParams k.sys proof &&
          header.active == proof.active &&
          header.stage1Commit == proof.stage1Commit &&
          header.logDegrees == proof.logDegrees &&
          acc.1 &&
          chal.ok ch.state &&
          zetaOkZk k.sys proof ch.zeta &&
          constraintsOkZk k.sys proof lc.1 lc.2.1 acc.2 ch.alpha ch.zeta) = true ∧
        (∀ pair shard, (pair, shard) ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx →
          let proof := pair.2
          let ch := mainChallenges chal (chal.observe lc.2.2 (observeNat shard)) proof
          ∃ claims : Array (CommitmentOpening GoldilocksExt5 Digest64),
            tensorCapOk k.sys.fri (claimShape claims) = true ∧
            verifyClaimsFromTensorMultiArity v7ZkInputMmcs v7ZkFriMmcs chal
              ch.state k.sys.fri claims proof.openingProof = true)) ∧
      -- Blinding lower bound (`v7ZkMinLogDegreeOk` / `Stark.minZkLogDegree`)
      v7ZkMinLogDegreeOk k.sys.fri.numQueries k.sys.fri.maxLogArity k.hidingParams.minLogDegree = true ∧
      Stark.minZkLogDegree k.sys.fri.numQueries 5 k.sys.fri.maxLogArity ≤ k.hidingParams.minLogDegree := by
  unfold V7PureVerifier.verifyProtocolV7ZkBytes verifyProtocolV7ZkBytesWith at hacc
  split at hacc; · cases hacc
  rename_i hle
  cases hvk : decodeV7ZkKeyWith V7PureVerifier.ixV7RomPolicy vkBytes with
  | none => simp [hvk] at hacc
  | some k =>
    cases hcl : decodeClaims claimsBytes with
    | none => simp [hvk, hcl] at hacc
    | some expected =>
      simp only [hvk, hcl] at hacc
      have hkey := decodeV7ZkKeyWith_sound_guards hvk
      have hmla : 1 < k.sys.fri.maxLogArity := by
        have hm := hkey.2.1
        unfold meetsCdhz25FloorFri at hm
        simp only [beq_self_eq_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hm
        rcases hm.2 with (⟨⟨⟨_, h34⟩, _⟩, _⟩ | ⟨⟨⟨_, h34⟩, _⟩, _⟩) | ⟨⟨⟨_, h3⟩, _⟩, _⟩
        · rcases h34 with h | h <;> omega
        · rcases h34 with h | h <;> omega
        · omega
      have hmaTrue : decide (1 < k.sys.fri.maxLogArity) = true := decide_eq_true hmla
      cases hpb : decodeV7ZkProofBytes proofBytes with
      | none =>
        have h' : (match decodeV7ZkProofBytes proofBytes with | some _ => _ | none => false) = true := hacc
        rw [hpb] at h'
        cases h'
      | some pb =>
        have h' : (match decodeV7ZkProofBytes proofBytes with | some x => _ | none => false) = true := hacc
        rw [hpb] at h'
        obtain ⟨hpre, hclaimsEqB, hpow, hbatch⟩ := and4_bool_true h'
        have hclaimsEq : pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = expected :=
          of_decide_eq_true hclaimsEqB
        have hbatch' :
            (pb.batch.preamble.headers.size != 0 &&
             pb.batch.preamble.headers.size == pb.batch.proofs.size &&
             pinsOk k.sys pb.batch.preamble pb.pinned && _) = true := hbatch
        obtain ⟨_, _, hpins, hrest⟩ := and4_bool_true hbatch'
        dsimp only at hrest
        simp only [Bool.and_eq_true, beq_iff_eq] at hrest
        obtain ⟨⟨hz0Ok, hlcOk⟩, ⟨⟨hmsgOk, hshardsAll⟩, hresZero⟩⟩ := hrest
        rw [List.all_eq_true] at hshardsAll
        have hpreG := v7BatchPreambleOkWith_sound hpre
        obtain ⟨⟨circuits, hcsz, hcAll⟩, hminOk, hminGe⟩ := hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine ⟨Nat.le_of_not_lt hle, k, expected, pb, hvk, rfl, rfl,
          hkey.1, hkey.2.1, hkey.2.2.1, hmla, hkey.2.2.2.1, hkey.2.2.2.2.1,
          hkey.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.2.2.1, hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hkey.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ⟨circuits, hcsz, fun i hi => ⟨(hcAll i hi).1, (hcAll i hi).2.2.2.2.2.2.2⟩⟩,
          hpre, hpreG.1, hpreG.2.1, hpreG.2.2.1,
          hpreG.2.2.2.2.2.2.2.1, hpreG.2.2.2.2.2.2.2.2.1, hpreG.2.2.2.2.2.2.2.2.2.1,
          fun hdr hmem => (hpreG.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hdr hmem).2.2.2.1,
          hclaimsEq, hpow, hpins,
          pack_zk_chal_guards (hp := k.hidingParams) hmsgOk hz0Ok hlcOk hresZero
            (List.all_eq_true.mpr (fun ⟨⟨header, proof⟩, shard⟩ hx => by
              have hx' := hshardsAll ((header, proof), shard) hx
              simp only [Bool.and_eq_true] at hx' ⊢
              exact ⟨⟨⟨⟨⟨⟨⟨hx'.1.1.1.1, hx'.1.1.1.2⟩, hx'.1.1.2⟩, hx'.1.2⟩, hx'.2.1⟩,
                hx'.2.2.1.1.1.1.1⟩, hx'.2.2.1.1.1.1.2⟩, hx'.2.2.2⟩))
            (fun pair shard hx => by
              have hx' := hshardsAll (pair, shard) hx
              simp only [Bool.and_eq_true] at hx'
              have hfri := hx'.2.2.1.2
              simp only [hmaTrue, ↓reduceIte] at hfri
              exact ⟨_, hx'.2.2.1.1.2, hfri⟩),
          hminOk, hminGe⟩

/-! ### Envelope Header Parity (`V7Header.decode` ↔ `verifyV7EnvelopeBytes`) -/

private theorem byteOrZero_eq_getBang {bs : ByteArray} {i : Nat} (hi : i < bs.size) :
    Ix.Crypto.Blake2b512.byteOrZero bs i = bs.get! i := by
  unfold Ix.Crypto.Blake2b512.byteOrZero
  simp only [hi, ↓reduceDIte]
  cases bs with
  | mk data =>
    exact (getElem!_pos data i hi).symm

private theorem readU16LE_toNat_eq {bs : ByteArray} (hsz : 8 ≤ bs.size) :
    (Ix.Cert.V7.readU16LE bs 6).toNat = (bs.get! 6).toNat + 256 * (bs.get! 7).toNat := by
  unfold Ix.Cert.V7.readU16LE
  rw [byteOrZero_eq_getBang (by omega), byteOrZero_eq_getBang (by omega)]
  have hpair : ∀ (x y : UInt8), (x.toUInt16 ||| (y.toUInt16 <<< 8)).toNat = x.toNat + 256 * y.toNat := by
    intro x y
    have hx : x.toNat < 256 := x.toBitVec.isLt
    have hy : y.toNat < 256 := y.toBitVec.isLt
    have hbv : (x.toUInt16 ||| (y.toUInt16 <<< 8)).toBitVec = BitVec.ofNat 16 (x.toNat + 256 * y.toNat) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi16
      have hsh8 : (y.toUInt16 <<< 8).toBitVec = BitVec.setWidth 16 y.toBitVec <<< (8 : Nat) := by
        rw [UInt16.toBitVec_shiftLeft, UInt8.toBitVec_toUInt16]
        rfl
      rw [UInt16.toBitVec_or, hsh8, UInt8.toBitVec_toUInt16, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth,
          BitVec.getLsbD_ofNat]
      simp only [hi16, decide_true, Bool.true_and]
      by_cases hi8 : i < 8
      · simp only [hi8, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
        change x.toNat.testBit i = (x.toNat + 256 * y.toNat).testBit i
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have h28 : 256 = 2 ^ i * 2 ^ (8 - i) := by
          rw [← pow_add, show i + (8 - i) = 8 by omega]; decide
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
        have hdiv : (x.toNat + 256 * y.toNat) / 2 ^ i = x.toNat / 2 ^ i + 2 ^ (8 - i) * y.toNat := by
          rw [h28, mul_assoc, Nat.add_mul_div_left _ _ hpos]
        have heven : 2 ^ (8 - i) % 2 = 0 := by
          rw [show 8 - i = (8 - i - 1) + 1 by omega, pow_succ]; omega
        rw [hdiv]
        have hmod : (x.toNat / 2 ^ i + 2 ^ (8 - i) * y.toNat) % 2 = (x.toNat / 2 ^ i) % 2 := by
          rw [Nat.add_mod, Nat.mul_mod, heven]; simp
        simp [hmod]
      · have hxF : x.toBitVec.getLsbD i = false := by
          change x.toNat.testBit i = false
          exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ i)))
        have hi8lt : i - 8 < 16 := by omega
        simp only [hi8, decide_false, Bool.not_false, hi8lt, decide_true, hxF,
          Bool.true_and, Bool.false_or]
        change y.toNat.testBit (i - 8) = (x.toNat + 256 * y.toNat).testBit i
        simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hpow : 2 ^ i = 2 ^ 8 * 2 ^ (i - 8) := by
          rw [← pow_add, show 8 + (i - 8) = i by omega]
        rw [hpow, ← Nat.div_div_eq_div_mul, show (2 ^ 8 : Nat) = 256 by decide,
          Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hx, Nat.zero_add]
    rw [← UInt16.toNat_toBitVec, hbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact hpair (bs.get! 6) (bs.get! 7)

private theorem word64_shift_byte (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (k : Fin 8) :
    ((b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
      (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) |||
      (b7.toUInt64 <<< 56)) >>> (8 * k.val).toUInt64).toUInt8 =
    match k.val with
    | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
    | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7 := by
  have hge8 : ∀ (b : UInt8) (i : Nat), 8 ≤ i → b.toBitVec.getLsbD i = false := fun b i hi => by
    change b.toNat.testBit i = false
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le b.toBitVec.isLt (Nat.pow_le_pow_right (by decide) hi))
  fin_cases k <;>
    (apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_getLsbD_eq; intro bit;
     by_cases hbit : bit < 8
     · interval_cases bit <;>
         simp [UInt64.toBitVec_toUInt8, UInt64.toBitVec_shiftRight, UInt64.toBitVec_or,
           UInt64.toBitVec_shiftLeft, UInt8.toBitVec_toUInt64]
     · simp [UInt64.toBitVec_toUInt8, hbit, hge8 _ bit (by omega)])

private theorem pushWord64_size (a : ByteArray) (w : UInt64) :
    (Ix.Crypto.Blake2b512.pushWord64 a w).size = a.size + 8 := by
  simp [Ix.Crypto.Blake2b512.pushWord64, ByteArray.size_push]

private theorem ba_getElem_push_lt (a : ByteArray) (b : UInt8) (idx : Nat) (h1 : idx < a.size) :
    (a.push b)[idx]'(by simp [ByteArray.size_push]; omega) = a[idx]'h1 := by
  cases a; exact Array.getElem_push_lt h1

private theorem ba_getElem_push_eq (a : ByteArray) (b : UInt8) (idx : Nat) (hEq : idx = a.size) :
    (a.push b)[idx]'(by simp [ByteArray.size_push, hEq]) = b := by
  subst hEq; cases a; exact Array.getElem_push_eq

private theorem pushWord64_getElem_lt (a : ByteArray) (w : UInt64) (idx : Nat) (h1 : idx < a.size) :
    (Ix.Crypto.Blake2b512.pushWord64 a w)[idx]'(by rw [pushWord64_size]; omega) = a[idx]'h1 := by
  unfold Ix.Crypto.Blake2b512.pushWord64
  rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
      ba_getElem_push_lt _ _ idx h1]

private theorem pushWord64_getElem_add (a : ByteArray) (w : UInt64) (idx : Nat) (k : Fin 8)
    (hidx : idx = a.size + k.val) :
    (Ix.Crypto.Blake2b512.pushWord64 a w)[idx]'(by rw [pushWord64_size]; omega) =
    (w >>> (8 * k.val).toUInt64).toUInt8 := by
  unfold Ix.Crypto.Blake2b512.pushWord64
  fin_cases k <;> dsimp only [Fin.val_mk, Fin.mk_zero, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two] at hidx
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_lt _ _ idx (by simp [ByteArray.size_push]; omega),
        ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl
  · rw [ba_getElem_push_eq _ _ idx (by simp [ByteArray.size_push]; omega)]; rfl

private theorem push8Words_getElem (a0 : ByteArray) (s0 : a0.size = 0)
    (w0 w1 w2 w3 w4 w5 w6 w7 : UInt64) (i : Nat) (hi : i < 64) :
    let a1 := Ix.Crypto.Blake2b512.pushWord64 a0 w0
    let a2 := Ix.Crypto.Blake2b512.pushWord64 a1 w1
    let a3 := Ix.Crypto.Blake2b512.pushWord64 a2 w2
    let a4 := Ix.Crypto.Blake2b512.pushWord64 a3 w3
    let a5 := Ix.Crypto.Blake2b512.pushWord64 a4 w4
    let a6 := Ix.Crypto.Blake2b512.pushWord64 a5 w5
    let a7 := Ix.Crypto.Blake2b512.pushWord64 a6 w6
    let a8 := Ix.Crypto.Blake2b512.pushWord64 a7 w7
    a8[i]'(by simp only [a8, a7, a6, a5, a4, a3, a2, a1, pushWord64_size, s0]; omega) =
    ((match i / 8 with
      | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3
      | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7) >>> (8 * (i % 8)).toUInt64).toUInt8 := by
  intro a1 a2 a3 a4 a5 a6 a7 a8
  have s1 : a1.size = 8 := by rw [pushWord64_size, s0]
  have s2 : a2.size = 16 := by rw [pushWord64_size, s1]
  have s3 : a3.size = 24 := by rw [pushWord64_size, s2]
  have s4 : a4.size = 32 := by rw [pushWord64_size, s3]
  have s5 : a5.size = 40 := by rw [pushWord64_size, s4]
  have s6 : a6.size = 48 := by rw [pushWord64_size, s5]
  have s7 : a7.size = 56 := by rw [pushWord64_size, s6]
  have hq : i / 8 < 8 := by omega
  have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
  cases hdiv : i / 8 with
  | zero =>
    have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
    have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
    have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
    have h4 : a5[i]'(by omega) = a4[i]'(by omega) := pushWord64_getElem_lt a4 w4 i (by omega)
    have h3 : a4[i]'(by omega) = a3[i]'(by omega) := pushWord64_getElem_lt a3 w3 i (by omega)
    have h2 : a3[i]'(by omega) = a2[i]'(by omega) := pushWord64_getElem_lt a2 w2 i (by omega)
    have h1 : a2[i]'(by omega) = a1[i]'(by omega) := pushWord64_getElem_lt a1 w1 i (by omega)
    have h0 := pushWord64_getElem_add a0 w0 i ⟨i % 8, hr⟩ (by show i = a0.size + i % 8; omega)
    exact h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans (h1.trans h0))))))
  | succ q1 =>
    cases q1 with
    | zero =>
      have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
      have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
      have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
      have h4 : a5[i]'(by omega) = a4[i]'(by omega) := pushWord64_getElem_lt a4 w4 i (by omega)
      have h3 : a4[i]'(by omega) = a3[i]'(by omega) := pushWord64_getElem_lt a3 w3 i (by omega)
      have h2 : a3[i]'(by omega) = a2[i]'(by omega) := pushWord64_getElem_lt a2 w2 i (by omega)
      have h1 := pushWord64_getElem_add a1 w1 i ⟨i % 8, hr⟩ (by show i = a1.size + i % 8; omega)
      exact h7.trans (h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1)))))
    | succ q2 =>
      cases q2 with
      | zero =>
        have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
        have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
        have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
        have h4 : a5[i]'(by omega) = a4[i]'(by omega) := pushWord64_getElem_lt a4 w4 i (by omega)
        have h3 : a4[i]'(by omega) = a3[i]'(by omega) := pushWord64_getElem_lt a3 w3 i (by omega)
        have h2 := pushWord64_getElem_add a2 w2 i ⟨i % 8, hr⟩ (by show i = a2.size + i % 8; omega)
        exact h7.trans (h6.trans (h5.trans (h4.trans (h3.trans h2))))
      | succ q3 =>
        cases q3 with
        | zero =>
          have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
          have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
          have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
          have h4 : a5[i]'(by omega) = a4[i]'(by omega) := pushWord64_getElem_lt a4 w4 i (by omega)
          have h3 := pushWord64_getElem_add a3 w3 i ⟨i % 8, hr⟩ (by show i = a3.size + i % 8; omega)
          exact h7.trans (h6.trans (h5.trans (h4.trans h3)))
        | succ q4 =>
          cases q4 with
          | zero =>
            have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
            have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
            have h5 : a6[i]'(by omega) = a5[i]'(by omega) := pushWord64_getElem_lt a5 w5 i (by omega)
            have h4 := pushWord64_getElem_add a4 w4 i ⟨i % 8, hr⟩ (by show i = a4.size + i % 8; omega)
            exact h7.trans (h6.trans (h5.trans h4))
          | succ q5 =>
            cases q5 with
            | zero =>
              have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
              have h6 : a7[i]'(by omega) = a6[i]'(by omega) := pushWord64_getElem_lt a6 w6 i (by omega)
              have h5 := pushWord64_getElem_add a5 w5 i ⟨i % 8, hr⟩ (by show i = a5.size + i % 8; omega)
              exact h7.trans (h6.trans h5)
            | succ q6 =>
              cases q6 with
              | zero =>
                have h7 : a8[i]'(by rw [pushWord64_size, s7]; omega) = a7[i]'(by omega) := pushWord64_getElem_lt a7 w7 i (by omega)
                have h6 := pushWord64_getElem_add a6 w6 i ⟨i % 8, hr⟩ (by show i = a6.size + i % 8; omega)
                exact h7.trans h6
              | succ q7 =>
                have hq7 : q7 = 0 := by omega
                subst hq7
                exact pushWord64_getElem_add a7 w7 i ⟨i % 8, hr⟩ (by show i = a7.size + i % 8; omega)

private theorem digest64_toBytes_getElem (d : Ix.Crypto.Blake2b512.Digest64) (i : Nat) (hi : i < 64) :
    d.toBytes[i]'(by rw [Ix.Crypto.Blake2b512.Digest64.toBytes_size]; exact hi) =
    ((match i / 8 with
      | 0 => d.w0 | 1 => d.w1 | 2 => d.w2 | 3 => d.w3
      | 4 => d.w4 | 5 => d.w5 | 6 => d.w6 | _ => d.w7) >>> (8 * (i % 8)).toUInt64).toUInt8 :=
  push8Words_getElem (ByteArray.emptyWithCapacity 64) rfl d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 i hi

private theorem digest64_ofBytesAt_toBytes_extract {bs : ByteArray} {off : Nat}
    (hoff : off + 64 ≤ bs.size) :
    ∃ d : Ix.Crypto.Blake2b512.Digest64,
      Ix.Crypto.Blake2b512.Digest64.ofBytesAt? bs off = some d ∧
      d.toBytes = bs.extract off (off + 64) := by
  unfold Ix.Crypto.Blake2b512.Digest64.ofBytesAt?
  simp only [hoff, ↓reduceIte]
  let d : Ix.Crypto.Blake2b512.Digest64 := {
    w0 := Ix.Crypto.Blake2b512.word64 bs off
    w1 := Ix.Crypto.Blake2b512.word64 bs (off + 8)
    w2 := Ix.Crypto.Blake2b512.word64 bs (off + 16)
    w3 := Ix.Crypto.Blake2b512.word64 bs (off + 24)
    w4 := Ix.Crypto.Blake2b512.word64 bs (off + 32)
    w5 := Ix.Crypto.Blake2b512.word64 bs (off + 40)
    w6 := Ix.Crypto.Blake2b512.word64 bs (off + 48)
    w7 := Ix.Crypto.Blake2b512.word64 bs (off + 56) }
  refine ⟨d, rfl, ?_⟩
  apply ByteArray.ext
  apply Array.ext
  · have hsz1 : d.toBytes.size = 64 := Ix.Crypto.Blake2b512.Digest64.toBytes_size d
    have hsz2 : (bs.extract off (off + 64)).size = 64 := by
      simp [ByteArray.size_extract]; omega
    exact hsz1.trans hsz2.symm
  · intro i hi1 hi2
    have hi64 : i < 64 := by
      have hsz2 : (bs.extract off (off + 64)).size = 64 := by
        simp [ByteArray.size_extract]; omega
      exact lt_of_lt_of_eq hi2 hsz2
    have hgetExt : (bs.extract off (off + 64)).data[i]'hi2 = bs[off + i]'(by omega) := by
      change (bs.extract off (off + 64))[i]'hi2 = bs[off + i]'(by omega)
      simp
    rw [hgetExt]
    exact (digest64_toBytes_getElem d i hi64).trans (by
      have hword64Byte : ∀ (base : Nat) (k : Fin 8) (hbase : base + 7 < bs.size),
          ((Ix.Crypto.Blake2b512.word64 bs base) >>> (8 * k.val).toUInt64).toUInt8 =
          bs[base + k.val]'(by omega) := by
        intro base k hbase
        unfold Ix.Crypto.Blake2b512.word64
        have hb0 : Ix.Crypto.Blake2b512.byteOrZero bs base = bs[base]'(by omega) := by
          unfold Ix.Crypto.Blake2b512.byteOrZero
          have hlt : base < bs.size := by omega
          simp only [hlt, ↓reduceDIte]
        have hb : ∀ (j : Nat) (hj : j < 8),
            Ix.Crypto.Blake2b512.byteOrZero bs (base + j) = bs[base + j]'(by omega) := by
          intro j hj
          unfold Ix.Crypto.Blake2b512.byteOrZero
          have hlt : base + j < bs.size := by omega
          simp only [hlt, ↓reduceDIte]
        rw [hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega),
            hb 4 (by omega), hb 5 (by omega), hb 6 (by omega), hb 7 (by omega),
            word64_shift_byte]
        fin_cases k <;> rfl
      have hq : i / 8 < 8 := by omega
      have hr : i % 8 < 8 := Nat.mod_lt _ (by decide)
      cases hdiv : i / 8 with
      | zero =>
        have h1 := hword64Byte off ⟨i % 8, hr⟩ (by omega)
        simpa [d, show off + i % 8 = off + i by omega] using h1
      | succ q1 =>
        cases q1 with
        | zero =>
          have h1 := hword64Byte (off + 8) ⟨i % 8, hr⟩ (by omega)
          simpa [d, show off + 8 + i % 8 = off + i by omega] using h1
        | succ q2 =>
          cases q2 with
          | zero =>
            have h1 := hword64Byte (off + 16) ⟨i % 8, hr⟩ (by omega)
            simpa [d, show off + 16 + i % 8 = off + i by omega] using h1
          | succ q3 =>
            cases q3 with
            | zero =>
              have h1 := hword64Byte (off + 24) ⟨i % 8, hr⟩ (by omega)
              simpa [d, show off + 24 + i % 8 = off + i by omega] using h1
            | succ q4 =>
              cases q4 with
              | zero =>
                have h1 := hword64Byte (off + 32) ⟨i % 8, hr⟩ (by omega)
                simpa [d, show off + 32 + i % 8 = off + i by omega] using h1
              | succ q5 =>
                cases q5 with
                | zero =>
                  have h1 := hword64Byte (off + 40) ⟨i % 8, hr⟩ (by omega)
                  simpa [d, show off + 40 + i % 8 = off + i by omega] using h1
                | succ q6 =>
                  cases q6 with
                  | zero =>
                    have h1 := hword64Byte (off + 48) ⟨i % 8, hr⟩ (by omega)
                    simpa [d, show off + 48 + i % 8 = off + i by omega] using h1
                  | succ q7 =>
                    have hq7 : q7 = 0 := by omega
                    subst hq7
                    have h1 := hword64Byte (off + 56) ⟨i % 8, hr⟩ (by omega)
                    simpa [d, show off + 56 + i % 8 = off + i by omega] using h1)

private theorem except_if_throw {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {r : α}
    (h : (if c then throw e else k) = .ok r) : ¬ c ∧ k = .ok r := by
  by_cases hc : c
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
  · simp [hc] at h; exact ⟨hc, h⟩

private theorem except_if_else_throw {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {r : α}
    (h : (if c then k else throw e) = .ok r) : c ∧ k = .ok r := by
  by_cases hc : c
  · simp [hc] at h; exact ⟨hc, h⟩
  · simp [hc, throw, throwThe, MonadExceptOf.throw] at h

/-- **Executed Transparent `v7` (`F9 00 00 06`) Envelope Guard Theorem (`verifyV7EnvelopeBytes_sound_guards`):**
From `V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = .ok ()`, extracts:
- `141 ≤ envelope.size ≤ 141 + MAX_PROOF_BYTES`,
- `Ix.Cert.V7.V7Header.decode envelope = .ok hdr` (`hdr.zk = false`, `hdr.extDegree = .fp5`, `hdr.saltBytes = 0`),
- `V7PureVerifier.decodeV7Key vkBytes = some k` and `decodeClaims claimsBytes = some expected`,
- `hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes`,
- `hdr.claimDigest64.toBytes = v7ClaimDigest64 expected`,
- exact FRI parameter equality between `hdr.params` and `k.sys.fri`, AND
- `V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true`! -/
theorem verifyV7EnvelopeBytes_sound_guards {vkBytes claimsBytes envelope : ByteArray}
    (hacc : V7PureVerifier.verifyV7EnvelopeBytes false vkBytes claimsBytes envelope = .ok ()) :
    141 ≤ envelope.size ∧
    envelope.size ≤ 141 + MAX_PROOF_BYTES ∧
    ∃ (hdr : Ix.Cert.V7.V7Header) (k : DecodedV7Key) (expected : Array (Array Goldilocks)),
      Ix.Cert.V7.V7Header.decode envelope = .ok hdr ∧
      hdr.zk = false ∧
      hdr.extDegree = .fp5 ∧
      hdr.saltBytes = 0 ∧
      V7PureVerifier.decodeV7Key vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes ∧
      hdr.claimDigest64.toBytes = v7ClaimDigest64 expected ∧
      hdr.params = friToV7Params k.sys.fri ∧
      V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true := by
  unfold V7PureVerifier.verifyV7EnvelopeBytes verifyV7EnvelopeBytesWith
    MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing at hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hge141, hacc⟩ := except_if_throw hacc
  obtain ⟨hleMax, hacc⟩ := except_if_throw hacc
  obtain ⟨hpfx, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hext5, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hcdhz, hacc⟩ := except_if_else_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hflSalt, hacc⟩ := except_if_throw hacc
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and] at hpfx hflSalt hacc
  cases hcl : decodeClaims claimsBytes with
  | none => simp [hcl, throw, throwThe, MonadExceptOf.throw] at hacc
  | some expected =>
    simp only [hcl] at hacc
    obtain ⟨hclEq, hacc⟩ := except_if_throw hacc
    cases hvk : decodeV7KeyWith V7PureVerifier.ixV7RomPolicy vkBytes with
    | none => simp [hvk, throw, throwThe, MonadExceptOf.throw] at hacc
    | some k =>
      simp only [hvk] at hacc
      obtain ⟨hvkEq, hacc⟩ := except_if_throw hacc
      obtain ⟨hfriEq, hacc⟩ := except_if_throw hacc
      obtain ⟨hdecVer, _⟩ := except_if_else_throw hacc
      have hge : 141 ≤ envelope.size := by omega
      have hle : envelope.size ≤ 141 + MAX_PROOF_BYTES := by omega
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Decidable.not_not] at hpfx hext5 hflSalt hclEq hvkEq hfriEq
      obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hpfx
      obtain ⟨hflLe1, hsalt0⟩ := hflSalt
      obtain ⟨⟨⟨⟨⟨hlb, hnq⟩, hqp⟩, hmla⟩, hlfp⟩, hcp0⟩ := hfriEq
      have hbodySz : (envelope.extract 141 envelope.size).size ≤ MAX_PROOF_BYTES := by
        simp only [ByteArray.size_extract]; omega
      have hbodyVer : V7PureVerifier.verifyProtocolV7Bytes vkBytes claimsBytes
          (envelope.extract 141 envelope.size) = true := by
        unfold V7PureVerifier.verifyProtocolV7Bytes verifyProtocolV7BytesWith
        have hnotGt : ¬ (envelope.extract 141 envelope.size).size > MAX_PROOF_BYTES := by omega
        simp only [hnotGt, ↓reduceIte, hvk, hcl]
        exact hdecVer
      obtain ⟨vkD, hvkAt, hvkBytes⟩ := digest64_ofBytesAt_toBytes_extract (bs := envelope) (off := 13) (by omega)
      obtain ⟨clD, hclAt, hclBytes⟩ := digest64_ofBytesAt_toBytes_extract (bs := envelope) (off := 77) (by omega)
      have hnoLeg : Ix.Cert.V7.isLegacyIxStark7 envelope = false := by
        unfold Ix.Cert.V7.isLegacyIxStark7
        rw [byteOrZero_eq_getBang (by omega), hb0]
        simp [Bool.and_false, Bool.false_and]
      have hflMask : (envelope.get! 11 &&& ~~~Ix.Cert.V7.flagFixedOuterShape) = 0 := by
        have hlt2 : (envelope.get! 11).toNat ≤ 1 := by
          simp only [GT.gt, UInt8.lt_iff_toNat_lt] at hflLe1
          have h1nat : (1 : UInt8).toNat = 1 := rfl
          omega
        have hcases : envelope.get! 11 = 0 ∨ envelope.get! 11 = 1 := by
          have h01 : (envelope.get! 11).toNat = 0 ∨ (envelope.get! 11).toNat = 1 := by omega
          rcases h01 with hz | ho
          · left; exact UInt8.toNat_inj.mp hz
          · right; exact UInt8.toNat_inj.mp ho
        rcases hcases with hz | ho
        · rw [hz]; rfl
        · rw [ho]; rfl
      have hsaltU8 : envelope.get! 12 = 0 := UInt8.toNat_inj.mp hsalt0
      have hextU8 : envelope.get! 4 = 5 := UInt8.toNat_inj.mp hext5
      have hfriV7Eq : {
          logBlowup := (envelope.get! 5).toNat
          numQueries := (envelope.get! 6).toNat + 256 * (envelope.get! 7).toNat
          commitPowBits := 0
          queryPowBits := (envelope.get! 8).toNat
          maxLogArity := (envelope.get! 9).toNat
          logFinalPolyLen := (envelope.get! 10).toNat
          capHeight := 0 : Ix.Cert.V7.V7Params } = friToV7Params k.sys.fri := by
        simp only [friToV7Params, Ix.Cert.V7.V7Params.mk.injEq]
        exact ⟨hlb, by omega, hcp0.symm, hqp, hmla, hlfp, trivial⟩
      have hcdhzV7 : Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true := by
        rw [← hfriV7Eq]
        exact hcdhz
      have hdecHdr : Ix.Cert.V7.V7Header.decode envelope = .ok {
          zk := false
          extDegree := .fp5
          params := friToV7Params k.sys.fri
          fixedOuterShape := (envelope.get! 11 &&& Ix.Cert.V7.flagFixedOuterShape) != 0
          saltBytes := 0
          shrinkerVkDigest64 := vkD
          claimDigest64 := clD } := by
        unfold Ix.Cert.V7.V7Header.decode
        have hnotLt : ¬ envelope.size < Ix.Cert.V7.v7HeaderLen := by
          unfold Ix.Cert.V7.v7HeaderLen; omega
        rw [hnoLeg,
            byteOrZero_eq_getBang (by omega : 0 < envelope.size),
            byteOrZero_eq_getBang (by omega : 1 < envelope.size),
            byteOrZero_eq_getBang (by omega : 2 < envelope.size),
            byteOrZero_eq_getBang (by omega : 3 < envelope.size),
            byteOrZero_eq_getBang (by omega : 4 < envelope.size),
            byteOrZero_eq_getBang (by omega : 5 < envelope.size),
            byteOrZero_eq_getBang (by omega : 8 < envelope.size),
            byteOrZero_eq_getBang (by omega : 9 < envelope.size),
            byteOrZero_eq_getBang (by omega : 10 < envelope.size),
            byteOrZero_eq_getBang (by omega : 11 < envelope.size),
            byteOrZero_eq_getBang (by omega : 12 < envelope.size),
            hb0, hb1, hb2, hb3, hextU8, hsaltU8,
            readU16LE_toNat_eq (by omega : 8 ≤ envelope.size)]
        dsimp only
        rw [hflMask, hfriV7Eq, hcdhzV7, hvkAt, hclAt]
        simp only [hnotLt, Bool.false_eq_true, ↓reduceIte, Ix.Cert.V7.ExtDegree.ofByte?,
          IxVersion.current, bne_self_eq_false, Bool.not_true, Bool.and_false]
        rfl
      refine ⟨hge, hle, _, k, expected, hdecHdr, rfl, rfl, rfl, hvk, rfl,
        hvkBytes.trans hvkEq, hclBytes.trans hclEq, rfl, hbodyVer⟩

/-- **Executed Hiding `v7-zk` (`F9 02 00 06`) Envelope Guard Theorem (`verifyV7ZkEnvelopeBytes_sound_guards`):**
Symmetric theorem for `V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = .ok ()`,
exposing `hdr.zk = true`, `hdr.fixedOuterShape = true`, `hdr.saltBytes = 64`,
`hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes`,
`hdr.claimDigest64.toBytes = v7ClaimDigest64 expected`, FRI parameter parity, AND
`V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true`! -/
theorem verifyV7ZkEnvelopeBytes_sound_guards {vkBytes claimsBytes envelope : ByteArray}
    (hacc : V7PureVerifier.verifyV7EnvelopeBytes true vkBytes claimsBytes envelope = .ok ()) :
    141 ≤ envelope.size ∧
    envelope.size ≤ 141 + MAX_PROOF_BYTES ∧
    ∃ (hdr : Ix.Cert.V7.V7Header) (k : DecodedV7ZkKey) (expected : Array (Array Goldilocks)),
      Ix.Cert.V7.V7Header.decode envelope = .ok hdr ∧
      hdr.zk = true ∧
      hdr.extDegree = .fp5 ∧
      hdr.fixedOuterShape = true ∧
      hdr.saltBytes = 64 ∧
      V7PureVerifier.decodeV7ZkKey vkBytes = some k ∧
      decodeClaims claimsBytes = some expected ∧
      hdr.shrinkerVkDigest64.toBytes = k.vkDigest64.toBytes ∧
      hdr.claimDigest64.toBytes = v7ClaimDigest64 expected ∧
      hdr.params = friToV7Params k.sys.fri ∧
      V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes (envelope.extract 141 envelope.size) = true := by
  unfold V7PureVerifier.verifyV7EnvelopeBytes verifyV7EnvelopeBytesWith
    MultiStark.V7.PureVerifierV7.verifyEnvelopeUsing at hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hge141, hacc⟩ := except_if_throw hacc
  obtain ⟨hleMax, hacc⟩ := except_if_throw hacc
  obtain ⟨hpfx, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hext5, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  obtain ⟨hcdhz, hacc⟩ := except_if_else_throw hacc
  obtain ⟨hflSalt, hacc⟩ := except_if_throw hacc
  obtain ⟨_, hacc⟩ := except_if_throw hacc
  simp only [↓reduceIte, Bool.true_and] at hpfx hflSalt hacc
  cases hcl : decodeClaims claimsBytes with
  | none => simp [hcl, throw, throwThe, MonadExceptOf.throw] at hacc
  | some expected =>
    simp only [hcl] at hacc
    obtain ⟨hclEq, hacc⟩ := except_if_throw hacc
    cases hvk : decodeV7ZkKeyWith V7PureVerifier.ixV7RomPolicy vkBytes with
    | none => simp [hvk, throw, throwThe, MonadExceptOf.throw] at hacc
    | some k =>
      simp only [hvk] at hacc
      obtain ⟨hvkEq, hacc⟩ := except_if_throw hacc
      obtain ⟨hfriEq, hacc⟩ := except_if_throw hacc
      obtain ⟨hdecVer, _⟩ := except_if_else_throw hacc
      have hge : 141 ≤ envelope.size := by omega
      have hle : envelope.size ≤ 141 + MAX_PROOF_BYTES := by omega
      simp only [Bool.or_eq_true, bne_iff_ne, not_or, Decidable.not_not] at hpfx hext5 hflSalt hclEq hvkEq hfriEq
      obtain ⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩ := hpfx
      obtain ⟨hfl1, hsalt64⟩ := hflSalt
      obtain ⟨⟨⟨⟨⟨hlb, hnq⟩, hqp⟩, hmla⟩, hlfp⟩, hcp0⟩ := hfriEq
      have hbodySz : (envelope.extract 141 envelope.size).size ≤ MAX_PROOF_BYTES := by
        simp only [ByteArray.size_extract]; omega
      have hbodyVer : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes
          (envelope.extract 141 envelope.size) = true := by
        unfold V7PureVerifier.verifyProtocolV7ZkBytes verifyProtocolV7ZkBytesWith
        have hnotGt : ¬ (envelope.extract 141 envelope.size).size > MAX_PROOF_BYTES := by omega
        simp only [hnotGt, ↓reduceIte, hvk, hcl]
        exact hdecVer
      obtain ⟨vkD, hvkAt, hvkBytes⟩ := digest64_ofBytesAt_toBytes_extract (bs := envelope) (off := 13) (by omega)
      obtain ⟨clD, hclAt, hclBytes⟩ := digest64_ofBytesAt_toBytes_extract (bs := envelope) (off := 77) (by omega)
      have hnoLeg : Ix.Cert.V7.isLegacyIxStark7 envelope = false := by
        unfold Ix.Cert.V7.isLegacyIxStark7
        rw [byteOrZero_eq_getBang (by omega), hb0]
        simp [Bool.and_false, Bool.false_and]
      have hsaltU8 : envelope.get! 12 = 64 := UInt8.toNat_inj.mp hsalt64
      have hextU8 : envelope.get! 4 = 5 := UInt8.toNat_inj.mp hext5
      have hfriV7Eq : {
          logBlowup := (envelope.get! 5).toNat
          numQueries := (envelope.get! 6).toNat + 256 * (envelope.get! 7).toNat
          commitPowBits := 0
          queryPowBits := (envelope.get! 8).toNat
          maxLogArity := (envelope.get! 9).toNat
          logFinalPolyLen := (envelope.get! 10).toNat
          capHeight := 0 : Ix.Cert.V7.V7Params } = friToV7Params k.sys.fri := by
        simp only [friToV7Params, Ix.Cert.V7.V7Params.mk.injEq]
        exact ⟨hlb, by omega, hcp0.symm, hqp, hmla, hlfp, trivial⟩
      have hcdhzV7 : Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true := by
        rw [← hfriV7Eq]
        exact hcdhz
      have hdecHdr : Ix.Cert.V7.V7Header.decode envelope = .ok {
          zk := true
          extDegree := .fp5
          params := friToV7Params k.sys.fri
          fixedOuterShape := true
          saltBytes := 64
          shrinkerVkDigest64 := vkD
          claimDigest64 := clD } := by
        unfold Ix.Cert.V7.V7Header.decode
        have hnotLt : ¬ envelope.size < Ix.Cert.V7.v7HeaderLen := by
          unfold Ix.Cert.V7.v7HeaderLen; omega
        rw [hnoLeg,
            byteOrZero_eq_getBang (by omega : 0 < envelope.size),
            byteOrZero_eq_getBang (by omega : 1 < envelope.size),
            byteOrZero_eq_getBang (by omega : 2 < envelope.size),
            byteOrZero_eq_getBang (by omega : 3 < envelope.size),
            byteOrZero_eq_getBang (by omega : 4 < envelope.size),
            byteOrZero_eq_getBang (by omega : 5 < envelope.size),
            byteOrZero_eq_getBang (by omega : 8 < envelope.size),
            byteOrZero_eq_getBang (by omega : 9 < envelope.size),
            byteOrZero_eq_getBang (by omega : 10 < envelope.size),
            byteOrZero_eq_getBang (by omega : 11 < envelope.size),
            byteOrZero_eq_getBang (by omega : 12 < envelope.size),
            hb0, hb1, hb2, hb3, hextU8, hfl1, hsaltU8,
            readU16LE_toNat_eq (by omega : 8 ≤ envelope.size)]
        dsimp only
        rw [hfriV7Eq, hcdhzV7, hvkAt, hclAt]
        simp only [hnotLt, Bool.false_eq_true, ↓reduceIte, Ix.Cert.V7.ExtDegree.ofByte?,
          IxVersion.current, Ix.Cert.V7.flagFixedOuterShape, Ix.Cert.V7.zkLeafSaltBytes,
          Bool.not_true]
        rfl
      refine ⟨hge, hle, _, k, expected, hdecHdr, rfl, rfl, rfl, rfl, hvk, rfl,
        hvkBytes.trans hvkEq, hclBytes.trans hclEq, rfl, hbodyVer⟩

/-! ## 6. Protocol `v7-zk` ROM HVZK Composition (`V7ZkFp5Hvzk`) -/

/-- **Executed Hiding `v7-zk` ROM HVZK Theorem (`verifyProtocolV7ZkBytes_hvzk_salt64`):**
Composes an accepted `V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true`
(layout `9`, `8 ≤ randomizerWidth`, `minLogDegree ≤ v7MaxLogDegree`, `meetsCdhz25FloorFri`)
directly with `Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_hvzk_salt64` over `Fp5Model`,
64-byte leaf salts `Salt64` (`|Salt64| = 2^512`), and `Digest64`:
exact perfect algebraic HVZK (`tvDist = 0`), full ROM bound `≤ N_RO * L_unopened / 2^512`, and
concrete `≤ 1 / 2^355` distinguishing advantage for `N_RO ≤ 2^128` and `L_unopened ≤ 2^29`! -/
theorem verifyProtocolV7ZkBytes_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    {P : V6ZkParams} {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model P) (ch : V6ZkChallenges Fp5Model P)
    (hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card) (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model P pub ch) (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model P → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model P ch → {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model P) (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model P ch L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    8 ≤ k.hidingParams.randomizerWidth ∧
    k.hidingParams.minLogDegree ≤ v7MaxLogDegree k.sys.fri.logBlowup true ∧
    meetsCdhz25FloorFri 0 k.sys.fri = true ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hB.1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → (Finset.univ \ opened).card ≤ 2 ^ 29 →
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hB.1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 355) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have hk := decodeV7ZkKeyWith_sound_guards hvk
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  exact ⟨hg.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.1, htv, hrom,
    fun hN hUn => hrom.trans (v7Zk_salt64_advantage_le_two_neg_355 hN hUn)⟩

/-- Concrete `v7-zk` `lb = 3` (`mla = 4, lfp = 8, q = 187`, `logTraceHeight ≥ 13`) HVZK corollary
delegating directly to `Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb3_hvzk_salt64`. -/
theorem verifyProtocolV7ZkBytes_lb3_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    (hfri : k.sys.fri = v7ZkLb3FriParams)
    (logTraceHeight : ℕ) (hlogN : 13 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).numQueries *
      (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    k.sys.fri = v7ZkLb3FriParams ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → (Finset.univ \ opened).card ≤ 2 ^ 29 →
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 355) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have _ := decodeV7ZkKeyWith_sound_guards hvk
  have ⟨htv, hrom, h355⟩ := goldilocksExt5_v7Zk_lb3_hvzk_salt64 logTraceHeight hlogN arities
    numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth
    hq1 pub ch hopen hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  exact ⟨hg.1, hfri, htv, hrom, h355⟩

/-- Concrete `v7-zk` Endpoint-1 `lb = 4` (`mla = 3, lfp = 8, q = 136`, `logTraceHeight ≥ 12`) HVZK
corollary delegating directly to `Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64`. -/
theorem verifyProtocolV7ZkBytes_lb4_ep1_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    (hfri : k.sys.fri = v7ZkLb4Ep1FriParams)
    (logTraceHeight : ℕ) (hlogN : 12 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).numQueries *
      (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (SaltedMerkleAns L_total Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    k.sys.fri = v7ZkLb4Ep1FriParams ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGame pub ch w depth opened leafRows D -
      v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → (Finset.univ \ opened).card ≤ 2 ^ 29 →
      |v6ZkRealGame pub ch w depth opened leafRows D -
        v6ZkSimulator pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 355) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have _ := decodeV7ZkKeyWith_sound_guards hvk
  have ⟨htv, hrom, h355⟩ := goldilocksExt5_v7Zk_lb4_ep1_hvzk_salt64 logTraceHeight hlogN arities
    numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth
    hq1 pub ch hopen hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  exact ⟨hg.1, hfri, htv, hrom, h355⟩

/-- **Executed Hiding `v7-zk` Shipped Unindexed-Leaf (`UnindexedSaltedAns`, `RO(payload || salt_64B)`)
ROM HVZK Theorem (`verifyProtocolV7ZkBytes_unindexed_hvzk_salt64`):**
Composes an accepted `V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true`
(layout `9`, `8 ≤ randomizerWidth`, `minZkLogDegree ≤ minLogDegree ≤ v7MaxLogDegree`,
`meetsCdhz25FloorFri`) directly with `Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_unindexed_hvzk_salt64`
matching `Blake2b8Way.v7ZkInputMmcs` (`v7ZkBaseHasher` / `v7ZkExt5Hasher` hash Merkle leaves
without a leaf index): exact algebraic `tvDist = 0`, explicit two-term ROM advantage
`N_RO * L_unopened / 2^512 + L_unopened * (L_total - 1) / 2^512`, and concrete `≤ 1 / 2^354`
distinguishing advantage for `N_RO ≤ 2^128` and `L_total ≤ 2^29`! -/
theorem verifyProtocolV7ZkBytes_unindexed_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    {P : V6ZkParams} {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model P) (ch : V6ZkChallenges Fp5Model P)
    (hB : P.BlindingOk ch.traceEvalSet.card ch.quotEvalSet.card) (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model P pub ch) (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model P → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model P ch → {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model P) (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model P ch L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    8 ≤ k.hidingParams.randomizerWidth ∧
    Stark.minZkLogDegree k.sys.fri.numQueries 5 k.sys.fri.maxLogArity ≤ k.hidingParams.minLogDegree ∧
    k.hidingParams.minLogDegree ≤ v7MaxLogDegree k.sys.fri.logBlowup true ∧
    meetsCdhz25FloorFri 0 k.sys.fri = true ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hB.1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hB.1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hB.1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 354) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have hk := decodeV7ZkKeyWith_sound_guards hvk
  have ⟨htv, hrom⟩ :=
    goldilocksExt5_v7Zk_unindexed_hvzk_salt64 pub ch hB hch w depth opened leafRows openedRowsOf
      hOpenedMatch D hD
  exact ⟨hg.1, hk.2.2.2.1, hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hk.2.2.2.2.1, hk.2.1, htv, hrom,
    fun hN hL => hrom.trans (v7Zk_salt64_unindexed_advantage_le_two_neg_354 hN hL)⟩

/-- Concrete `v7-zk` `lb = 3` (`mla = 4, lfp = 8, q = 187`, `logTraceHeight ≥ 13`) shipped
unindexed-leaf (`UnindexedSaltedAns`) HVZK corollary delegating directly to
`Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64`. -/
theorem verifyProtocolV7ZkBytes_lb3_unindexed_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    (hfri : k.sys.fri = v7ZkLb3FriParams)
    (logTraceHeight : ℕ) (hlogN : 13 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).numQueries *
      (v7ZkLb3Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb3Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    k.sys.fri = v7ZkLb3FriParams ∧
    12 ≤ k.hidingParams.minLogDegree ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 354) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have hk := decodeV7ZkKeyWith_sound_guards hvk
  have hmin12 : 12 ≤ k.hidingParams.minLogDegree := by
    have hok := hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hfri] at hok
    unfold v7ZkMinLogDegreeOk v7ZkLb3FriParams at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    have h16 : 2 ^ max 4 1 = 16 := by decide
    rw [h16] at hok
    by_contra hlt
    have h11 : k.hidingParams.minLogDegree ≤ 11 := by omega
    have hpow : 2 ^ k.hidingParams.minLogDegree ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) h11
    omega
  have ⟨htv, hrom, h354⟩ := goldilocksExt5_v7Zk_lb3_unindexed_hvzk_salt64 logTraceHeight hlogN arities
    numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth
    hq1 pub ch hopen hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  exact ⟨hg.1, hfri, hmin12, htv, hrom, h354⟩

/-- Concrete `v7-zk` Endpoint-1 `lb = 4` (`mla = 3, lfp = 8, q = 136`, `logTraceHeight ≥ 12`)
shipped unindexed-leaf (`UnindexedSaltedAns`) HVZK corollary delegating directly to
`Cryptix.CertiFRI.P3.Exec.goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64`. -/
theorem verifyProtocolV7ZkBytes_lb4_ep1_unindexed_hvzk_salt64
    {vkBytes claimsBytes proofBytes : ByteArray}
    (hacc : V7PureVerifier.verifyProtocolV7ZkBytes vkBytes claimsBytes proofBytes = true)
    {k : DecodedV7ZkKey} (hvk : V7PureVerifier.decodeV7ZkKey vkBytes = some k)
    (hfri : k.sys.fri = v7ZkLb4Ep1FriParams)
    (logTraceHeight : ℕ) (hlogN : 12 ≤ logTraceHeight) (arities : List ℕ)
    (numMainCols numLogupCols numCircuits halfQuotientSlices : ℕ)
    (hq1 : 1 ≤ halfQuotientSlices)
    {L_total N_RO : ℕ} {Row : Type} [DecidableEq Row]
    (pub : V6ZkPublic Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (ch : V6ZkChallenges Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
    (hopen : ch.numOpenings ≤ (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).numQueries *
      (v7ZkLb4Ep1Params logTraceHeight arities
        numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth).maxArity)
    (hch : ch.Ok)
    (w : V6ZkWitness Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) pub ch)
    (depth : ℕ) (opened : Finset (Fin L_total))
    (leafRows : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) → Fin L_total → Row)
    (openedRowsOf : V6ZkAlgView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch →
      {i : Fin L_total // i ∈ opened} → Row)
    (hOpenedMatch : ∀ (rand : V6ZkProverRand Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth))
      (i : {i : Fin L_total // i ∈ opened}),
      leafRows rand i.1 = openedRowsOf (v6ZkRealAlgProver pub ch w rand) i)
    (D : V6ZkView Fp5Model (v7ZkLb4Ep1Params logTraceHeight arities
      numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth) ch
      L_total Row Salt64 Digest64 opened →
      OracleComp (UnindexedSaltedAns Row Salt64 Digest64) Bool)
    (hD : ∀ v, (D v).QueryBound N_RO) :
    proofBytes.size ≤ MAX_PROOF_BYTES ∧
    k.sys.fri = v7ZkLb4Ep1FriParams ∧
    11 ≤ k.hidingParams.minLogDegree ∧
    tvDist (v6ZkRealAlgProver pub ch w) (v6ZkAlgSimulator pub ch hq1) = 0 ∧
    |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
      v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
      (N_RO : ℝ) * ((Finset.univ \ opened).card : ℝ) / (2 : ℝ) ^ 512 +
        ((Finset.univ \ opened).card : ℝ) * ((L_total - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 512 ∧
    (N_RO ≤ 2 ^ 128 → L_total ≤ 2 ^ 29 →
      |v6ZkRealGameUnindexed pub ch w depth opened leafRows D -
        v6ZkSimulatorUnindexed pub ch hq1 depth opened openedRowsOf D| ≤
        1 / (2 : ℝ) ^ 354) := by
  have hg := verifyProtocolV7ZkBytes_sound_guards hacc
  have hk := decodeV7ZkKeyWith_sound_guards hvk
  have hmin11 : 11 ≤ k.hidingParams.minLogDegree := by
    have hok := hk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hfri] at hok
    unfold v7ZkMinLogDegreeOk v7ZkLb4Ep1FriParams at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul] at hok
    have h8 : 2 ^ max 3 1 = 8 := by decide
    rw [h8] at hok
    by_contra hlt
    have h10 : k.hidingParams.minLogDegree ≤ 10 := by omega
    have hpow : 2 ^ k.hidingParams.minLogDegree ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) h10
    omega
  have ⟨htv, hrom, h354⟩ := goldilocksExt5_v7Zk_lb4_ep1_unindexed_hvzk_salt64 logTraceHeight hlogN arities
    numMainCols numLogupCols numCircuits halfQuotientSlices k.hidingParams.randomizerWidth
    hq1 pub ch hopen hch w depth opened leafRows openedRowsOf hOpenedMatch D hD
  exact ⟨hg.1, hfri, hmin11, htv, hrom, h354⟩

end Ix.Cert.MultiStark.V7PureVerifierSound
