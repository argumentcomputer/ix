import Ix.Cert.MultiStark.PinnedSoundness
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedKeyedTight

set_option autoImplicit false

/-! # Soundness of `verifyBatchBytes` for an imported pinned key, with base-field tables

`Ix.Cert.MultiStark.Pinned.soundness_verifyBatchBytes_pinned_keyed_field` is about a key generated
inside the experiment and concludes the extension-field statement `BatchStatementHoldsFieldPlain`.
A consumer of `ix verify` holds fixed key bytes `vkBytes` that commit to their fixed traces by one
root. This file states, for such bytes, the base-field form at the tight bound:

* the key is the key that key generation from the fixed traces `T` produces against keyed BLAKE3,
  and on every run of the experiment whose final log agrees with keyed BLAKE3 the generated key
  is the key itself (CertiFRI's imported-key reading, `VerifyBytesPinnedImported`);
* `verifyBatchBytes` accepts on `vkBytes` only batches passing Ix's batch checks
  (`batchPolicyOk`: the message policy, the row bound, the proof-of-work witnesses) that the
  pinned byte-level verifier accepts against keyed BLAKE3;
* the probability that the pinned byte-level verifier accepts an adversary's output for the
  generated key while the decoded preamble fails `BatchStatementHoldsFieldPlainBase` (base-field
  tables `t q r i`, every constraint vanishing on every row of every table in `ZMod p`, fixed
  columns equal to `T`, lookup balance in the field) is at most `tightBound S N_T N SQ Q W`.

The key hypotheses are those of the keyed statement (`keyOk`, `keyedBaseOk`, `keyedPlainOk`, the
parameters), the shape check `fixedTraceOk` of `T`, and the root equation `hroot`, all runnable
on the decoded key and `T`.
-/

namespace Ix.Cert.MultiStark.Pinned

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned Encoding
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (Profile System)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)

/-- **What acceptance by `verifyBatchBytes` on a pinned key means**: Ix's batch checks pass on the
messages the proof carries, and the pinned byte-level verifier of the key's Aiur profile accepts
against keyed BLAKE3. -/
theorem verifyBatchBytes_policy_pinnedOf {vkBytes : ByteArray} {key : Key}
    (hk : decodeKey vkBytes = some key) (hpin : key.params.stage1Pinning = true)
    {claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat}
    (h : verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true) :
    batchPolicyOk key (proofMessagesBytes proofBytes) proofBytes = true ∧
      (aiurProfile key).verifyBytesPinnedOf keyedDigest vkBytes claimsBytes
        (proofMessagesBytes proofBytes) proofBytes = true := by
  obtain ⟨-, hpol, hv⟩ := verifyBatchBytes_pinned_eq_true hk hpin h
  refine ⟨hpol, ?_⟩
  rw [Profile.verifyBytesPinnedOf_keyedDigest]
  exact hv

/-- **Field-balance soundness of `verifyBatchBytes` for an imported pinned key, with base-field
tables, at the tight bound.**

`vkBytes` decodes to `key`, which passes `keyOk`, `keyedBaseOk` and `keyedPlainOk`, has fixed
traces, has the pinned system `sys`, and commits to the root `FixedKeygen.fixedRoot sys T` of
fixed traces `T` of its shape. With `P = aiurProfile key`, `S = P.bounds.shards`,
`N_T = fixedRootQueries`, `N = pinnedBatchQueries q S`, `SQ = S · shardQueriesPinnedSponge`:

1. `keyWith key (fixedRoot sys T) = key`;
2. on every run of the experiment `byteExperiment _ (keyedAdversary key sys T adv) _` whose final
   log agrees with keyed BLAKE3, the generated key is `key`;
3. the byte-level verifier reads `vkBytes` as the bytes of `key`;
4. `verifyBatchBytes vkBytes` accepts only batches passing `batchPolicyOk` that
   `P.verifyBytesPinnedOf keyedDigest vkBytes` accepts, with the messages the proof carries;
5. for every adversary with at most `Q` queries and transcript load at most `W`, the probability
   that `P.verifyBytesPinnedOf G` (for an oracle `G` agreeing with the final log) accepts the
   generated key with the adversary's claims, messages and proof while the decoded preamble fails
   `BatchStatementHoldsFieldPlainBase starkModel sys T Goldilocks.toZMod P.bounds` is at most
   `tightBound S N_T N SQ Q W`. -/
theorem soundness_verifyBatchBytes_imported_field_base_tight {vkBytes : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hdec : decodeKey vkBytes = some key) (hkey : keyOk key = true)
    (hbase : keyedBaseOk key = true) (hplain : keyedPlainOk key = true)
    (hfix : noFixedOk key = false) (hks : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    keyWith key (FixedKeygen.fixedRoot sys T) = key ∧
    (∀ {A Att : Type} (verifyM : Att → OracleComp ByteAns Bool)
        (adv : ByteArray → OracleComp ByteAns A) (attempt : Digest × A → Att)
        (out : (Digest × A) × Bool) (l : Log ByteAns),
      Outcome (byteExperiment verifyM (keyedAdversary key sys T adv) attempt) [] out l →
      (∀ x y, l.dlookup x = some y → keyedDigest x = y) → keyWith key out.1.1 = key) ∧
    (∀ (G : DomainSep.KeyedInput → Digest) (claimsBytes messagesBytes proofBytes : ByteArray),
      (aiurProfile key).verifyBytesPinnedOf G vkBytes claimsBytes messagesBytes proofBytes =
        (aiurProfile key).verifyBytesPinnedOf G (encodeKey key) claimsBytes messagesBytes
          proofBytes) ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      verifyBatchBytes vkBytes claimsBytes proofBytes maxLogDeg? = true →
        batchPolicyOk key (proofMessagesBytes proofBytes) proofBytes = true ∧
        (aiurProfile key).verifyBytesPinnedOf keyedDigest vkBytes claimsBytes
          (proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ output : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith key out.1.1)) (output out.1.2).1
                  (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              ¬ BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T
                Goldilocks.toZMod P.bounds (pinnedBatchOf (output out.1.2).2.2).batch.preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W := by
  obtain ⟨hpin, hfloor, _, -, hbs, -, -, -, -⟩ := keyOk_checks hkey
  have hw : key.wireOk = true := by
    simp only [keyOk, Bool.and_eq_true] at hkey; exact hkey.1.2
  have hck : key.check = true := by
    unfold decodeKey at hdec
    split at hdec
    · split at hdec
      · rename_i hc; cases hdec; exact hc
      · cases hdec
    · cases hdec
  have hkd : keyWith key (FixedKeygen.fixedRoot sys T) = key :=
    VerifyBytesPinnedImported.keyWith_eq_self hroot
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hfam : familySystem key = some (sys.withFixedCommit default) := by
    simp [familySystem, hfix, templateKey_eq, hsysT]
  simp only [keyedBaseOk, hfix, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  have hpl : Stark.Admissible.constraintsPlainOk (sys.withFixedCommit default) = true := by
    simpa [keyedPlainOk, hfam] using hplain
  have hdec' : decodeKey (encodeKey key) = some key :=
    Wire.decodeKey_encodeKey key (Wire.Key.wireOk_spec hw) hck
  refine ⟨hkd, fun verifyM adv attempt out l hout hG => ?_, fun G c m p =>
    VerifyBytesPinnedImported.verifyBytesPinnedOf_congr_key (hdec.trans hdec'.symm) c m p,
    fun claimsBytes proofBytes maxLogDeg? h => verifyBatchBytes_policy_pinnedOf hdec hpin h, ?_⟩
  · rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot key sys T hout hG, hkd]
  · exact VerifyBytesPinnedKeyed.verifyBytesPinned_soundness_v6_569_keyed_plain_field_base_tight
      (sys := sys.withFixedCommit default) hw (by simpa [templateKey_eq] using hckT)
      (by simpa [templateKey_eq] using hsysT default) hT (aiurProfile_multiArity hfloor) hbl hqn
      hqpow (by have := (keyFloorOk_spec hfloor).2; show key.params.commitPowBits ≤ 64; omega)
      hadm hpinOk hmainOk hpl s₀

end Ix.Cert.MultiStark.Pinned
