import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import Ix.Cli.BatchVerifierOnce
import CryptixProofs.CertiFRI.P3.FixedKeygenEq
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedBaseImported
import CryptixProofs.CertiFRI.P3.KeyChecks
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-! # What `ix verify`'s acceptance gives for the pinned headlines' events

`ix verify` accepts an IxVM proof on the default compiled route when the Lean batch verifier
installed at startup accepts it (`Main.lean` runs `Ix.Cli.BatchVerifierLean.install`, which installs
`Ix.Cert.MultiStark.Pinned.ixVerifyOnce`; `Ix.Cli.BatchVerifier.check` and `checkProduction` read it).
The Rust verifier, the pure-Lean production verifier and the key check `checkFixed` can only add
rejections. The decider gets:

* the verifying-key bytes `vk` (from the `.ixa` through the Rust FFI, or from `--ixvm-vk`). The CLI
  accepts them only if their BLAKE3 digest and the entry index are the `ixvm-c` pin's;
* the claims bytes `Ix.Cli.FormalAiur.ixvmClaimsBytes 0 claim`;
* the proof bytes of the wrapper, after the magic.

The pinned headlines of `Refine.EndToEnd.StreamDriverFixedE2E` bound the probability of an event over
a random-oracle experiment. The event is
`AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧ ∃ d, ClaimsFor 0 d (out r.1.2).1 ∧ ¬ …`.
This file proves that the decider's acceptance gives that event for the decider's bytes, in every
outcome of the experiment whose oracle log agrees with keyed BLAKE3 (`Encoding.keyedDigest`, which
the decider computes):

* `acceptedBatchInWithCap_of_ixVerifyOnce`: acceptance on key bytes `vk` that decode to a key with
  single-root commitment `d` gives `AcceptedBatchInWithCap (2 ^ 39) key l d (claims, messages, proof)`,
  with the messages the decider reads from the proof (`Pinned.proofMessagesBytes`). The cap `2 ^ 39` is
  the decider's own row budget (`MAX_BATCH_ROWS`).
* `acceptedAtRoot_of_ixVerifyOnce`: the same, at the root `r.1.1` that the experiment generated.
  The key facts come from `keyChecksPinnedImported`, which is a conjunct of both headlines'
  conclusions.
* `cli_direct_accept_headline_event` and `cli_two_run_accept_headline_event`: the single-run and
  two-run headline events, for the claims bytes `ix verify` builds, when the claim's conclusion fails.

## What stays assumed

The theorems do not cover the following. The notes of lane `clievent` list each item.

* The model reading: the headlines bound a probability over a random oracle, and the decider uses
  BLAKE3. The theorems below hold for outcomes whose log agrees with keyed BLAKE3. They do not bound
  the probability of anything over real BLAKE3.
* That `vk` decodes to the key the headline is about (`hvk`). The CLI checks only the BLAKE3 digest
  of `vk` against the `ixvm-c` pin, so this rests on collision resistance and on the pin naming the
  key of the gated package.
* That the installed verifier is `ixVerifyOnce` (an `IO.Ref` set at startup, read by
  `Ix.Cli.BatchVerifier`), and that its compiled code computes the Lean definition.
* `--rust-verifier`, where the Rust verifier alone decides; the CLI prints `theorem: none` there. -/

set_option autoImplicit false

namespace Refine.EndToEnd.CliAcceptanceEvent

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.IxVMBridge
open IxCCAiur.IxVM.CompiledChain
open Refine.EndToEnd.CompiledIxVMAggrE2E (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion)

universe u

/-- **The CLI decider's acceptance is the event at keyed BLAKE3.** If `ixVerifyOnce` accepts
`claims` and `proof` on key bytes `vk` that decode to `key`, and `key` commits to the single root `d`
and round-trips through `encodeKey`, then for every log `l` that agrees with keyed BLAKE3 the batch
`(claims, proofMessagesBytes proof, proof)` is accepted under `keyWith key d` at the row cap `2 ^ 39`. -/
theorem acceptedBatchInWithCap_of_ixVerifyOnce {vk claims proof : ByteArray} {key : Key}
    {d : Digest} (hvk : decodeKey vk = some key) (hround : decodeKey (encodeKey key) = some key)
    (hcommit : key.preprocessedCommit = some #[d])
    (hacc : Pinned.ixVerifyOnce vk claims proof = true)
    {l : Log ByteAns} (hl : ∀ x y, l.dlookup x = some y → Encoding.keyedDigest x = y) :
    AcceptedBatchInWithCap (2 ^ 39) key l d (claims, Pinned.proofMessagesBytes proof, proof) := by
  rw [Pinned.ixVerifyOnce_eq, Bool.and_eq_true] at hacc
  obtain ⟨key₁, hvk₁, hv, hkey, -⟩ := Pinned.ixVerifyAccepts_spec hacc.2
  obtain rfl := Option.some.inj (hvk₁.symm.trans hvk)
  rw [verifyBatchBytes_of_pinned hvk (Pinned.keyOk_checks hkey).1] at hv
  unfold Pinned.verifyBatchBytesPinned at hv
  obtain ⟨key₂, hvk₂, -, hpol, hver⟩ := Pinned.verifyBatchBytesPinnedWith_eq_true hv
  obtain rfl := Option.some.inj (hvk₂.symm.trans hvk)
  have hmax : (2 ^ 39 : Nat) = Ix.Cert.MultiStark.MAX_BATCH_ROWS := by decide
  rw [hmax, acceptedBatchInWithCap_max]
  unfold AcceptedBatchIn
  refine ⟨⟨Encoding.keyedDigest, hl, ?_⟩, hpol⟩
  rw [Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.keyWith_eq_self hcommit,
    Cryptix.CertiFRI.P3.VerifyBytesPinnedImported.verifyBytesPinnedOf_congr_key (hround.trans hvk.symm),
    Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOf_keyedDigest]
  exact hver

/-- The key facts `keyChecksPinnedImported` gives on key bytes that decode to `key`: `key`
round-trips through `encodeKey`, and it commits to the single root `fixedRoot sys T`. -/
theorem key_facts_of_keyChecksPinnedImported {P : Profile} {pre : Cryptix.CertiFRI.Stark.Preset}
    {vkBytes : ByteArray} {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance plain : Bool}
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (h : P.keyChecksPinnedImported pre vkBytes T balance plain = true) :
    decodeKey (encodeKey key) = some key ∧
      key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] := by
  obtain ⟨k, sys', hk, hks, hw, hck, -, hroot, -⟩ := KeyChecked.keyChecksPinnedImported_spec h
  obtain rfl := Option.some.inj (hk.symm.trans hdec)
  obtain rfl := Option.some.inj (hks.symm.trans hsys)
  exact ⟨Wire.decodeKey_encodeKey _ (Wire.Key.wireOk_spec hw) hck, hroot⟩

/-- **The event at the generated root.** In an outcome `r` of the keyed experiment for `key`, `sys`
and `T`, with an oracle log `l` that agrees with keyed BLAKE3, the decider's acceptance on key bytes
`vk` that decode to `key` gives the event at the root the experiment generated. `hdec`, `hsys` and
`hkc` are facts about `key` that both pinned headlines give (`hkc` is a conjunct of their
conclusions). -/
theorem acceptedAtRoot_of_ixVerifyOnce {P : Profile} {pre : Cryptix.CertiFRI.Stark.Preset}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {vkBytes vk : ByteArray} {balance plain : Bool}
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance plain = true)
    (hvk : decodeKey vk = some key)
    {A Att : Type} {verifyM : Att → OracleComp ByteAns Bool}
    {adv : ByteArray → OracleComp ByteAns A} {attempt : Digest × A → Att}
    {r : (Digest × A) × Bool} {l : Log ByteAns}
    (hr : Outcome (byteExperiment verifyM (keyedAdversary key sys T adv) attempt) [] r l)
    (hl : ∀ x y, l.dlookup x = some y → Encoding.keyedDigest x = y)
    {claims proof : ByteArray} (hacc : Pinned.ixVerifyOnce vk claims proof = true) :
    AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (claims, Pinned.proofMessagesBytes proof, proof) := by
  obtain ⟨hround, hroot⟩ := key_facts_of_keyChecksPinnedImported hdec hsys hkc
  rw [FixedKeygenEq.keyedExperiment_root_eq_fixedRoot key sys T hr hl]
  exact acceptedBatchInWithCap_of_ixVerifyOnce hvk hround hroot hacc hl

/-- **Single-run headline event from the CLI's acceptance.** In an outcome of the experiment of
`compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked` (entry index `0`), whose
log agrees with keyed BLAKE3 and where the adversary outputs the bytes `ix verify` checks for
`claim`: if the decider accepts them and the headline's conclusion fails for the claim's digest, the
headline's event holds. -/
theorem cli_direct_accept_headline_event (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {P : Profile} {pre : Cryptix.CertiFRI.Stark.Preset}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {vkBytes vk : ByteArray} {balance plain : Bool}
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance plain = true)
    (hvk : decodeKey vk = some key)
    {A : Type} {verifyM : Digest × Wire.PinnedBatch → OracleComp ByteAns Bool}
    {adv : ByteArray → OracleComp ByteAns A} {out : A → ByteArray × ByteArray × ByteArray}
    {r : (Digest × A) × Bool} {l : Log ByteAns}
    (hr : Outcome (byteExperiment verifyM (keyedAdversary key sys T adv)
      fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] r l)
    (hl : ∀ x y, l.dlookup x = some y → Encoding.keyedDigest x = y)
    {claim : Ix.Claim} {proof : ByteArray}
    (hout : out r.1.2 =
      (Ix.Cli.FormalAiur.ixvmClaimsBytes 0 claim, Pinned.proofMessagesBytes proof, proof))
    (hacc : Pinned.ixVerifyOnce vk (Ix.Cli.FormalAiur.ixvmClaimsBytes 0 claim) proof = true)
    (hnot : ¬ IxVMVSetFullLeafConclusion hΩ
      (IxVM.Refinement.packDigest (Address.blake3 (Ix.Claim.ser claim)))) :
    AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
      ∃ d : Digest16, ClaimsFor 0 d (out r.1.2).1 ∧ ¬ IxVMVSetFullLeafConclusion hΩ d := by
  rw [hout]
  exact ⟨acceptedAtRoot_of_ixVerifyOnce hdec hsys hkc hvk hr hl hacc, _,
    claimsFor_ixvmClaimsBytes 0 claim, hnot⟩

/-- **Two-run headline event from the CLI's two acceptances.** In an outcome of the two-batch
experiment of `compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked` (entry index
`0`), whose log agrees with keyed BLAKE3 and where the adversary outputs the bytes `ix verify` checks
for the binding claim `claimB` and the typing claim `claimA`: if the decider accepts both and the
headline's two-run conclusion fails for their digests, the headline's event holds. -/
theorem cli_two_run_accept_headline_event (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {P : Profile} {pre : Cryptix.CertiFRI.Stark.Preset}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {vkBytes vk : ByteArray} {balance plain : Bool}
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance plain = true)
    (hvk : decodeKey vk = some key)
    {A : Type} {verifyM : Digest × Wire.PinnedBatch → OracleComp ByteAns Bool}
    {adv : ByteArray → OracleComp ByteAns A} {outB outA : A → ByteArray × ByteArray × ByteArray}
    {r : (Digest × (A × Bool)) × Bool} {l : Log ByteAns}
    (hr : Outcome (twoBatchExperiment verifyM key sys T adv outB outA) [] r l)
    (hl : ∀ x y, l.dlookup x = some y → Encoding.keyedDigest x = y)
    {claimB claimA : Ix.Claim} {proofB proofA : ByteArray}
    (houtB : outB r.1.2.1 =
      (Ix.Cli.FormalAiur.ixvmClaimsBytes 0 claimB, Pinned.proofMessagesBytes proofB, proofB))
    (houtA : outA r.1.2.1 =
      (Ix.Cli.FormalAiur.ixvmClaimsBytes 0 claimA, Pinned.proofMessagesBytes proofA, proofA))
    (haccB : Pinned.ixVerifyOnce vk (Ix.Cli.FormalAiur.ixvmClaimsBytes 0 claimB) proofB = true)
    (haccA : Pinned.ixVerifyOnce vk (Ix.Cli.FormalAiur.ixvmClaimsBytes 0 claimA) proofA = true)
    (hnot : ¬ IxVMVSetFullTwoRunConclusion hΩ
      (IxVM.Refinement.packDigest (Address.blake3 (Ix.Claim.ser claimA)))
      (IxVM.Refinement.packDigest (Address.blake3 (Ix.Claim.ser claimB)))) :
    AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (outB r.1.2.1) ∧
      AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (outA r.1.2.1) ∧
      ∃ dB dA : Digest16,
        ClaimsFor 0 dB (outB r.1.2.1).1 ∧
        ClaimsFor 0 dA (outA r.1.2.1).1 ∧
        ¬ IxVMVSetFullTwoRunConclusion hΩ dA dB := by
  unfold twoBatchExperiment at hr
  rw [houtB, houtA]
  exact ⟨acceptedAtRoot_of_ixVerifyOnce hdec hsys hkc hvk hr hl haccB,
    acceptedAtRoot_of_ixVerifyOnce hdec hsys hkc hvk hr hl haccA, _, _,
    claimsFor_ixvmClaimsBytes 0 claimB, claimsFor_ixvmClaimsBytes 0 claimA, hnot⟩

/-- info: 'Refine.EndToEnd.CliAcceptanceEvent.acceptedBatchInWithCap_of_ixVerifyOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedBatchInWithCap_of_ixVerifyOnce

/-- info: 'Refine.EndToEnd.CliAcceptanceEvent.key_facts_of_keyChecksPinnedImported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_facts_of_keyChecksPinnedImported

/-- info: 'Refine.EndToEnd.CliAcceptanceEvent.acceptedAtRoot_of_ixVerifyOnce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAtRoot_of_ixVerifyOnce

/-- info: 'Refine.EndToEnd.CliAcceptanceEvent.cli_direct_accept_headline_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cli_direct_accept_headline_event

/-- info: 'Refine.EndToEnd.CliAcceptanceEvent.cli_two_run_accept_headline_event' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cli_two_run_accept_headline_event

end Refine.EndToEnd.CliAcceptanceEvent
