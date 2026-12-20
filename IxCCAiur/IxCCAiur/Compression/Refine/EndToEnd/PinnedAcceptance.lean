import IxCCAiur.Compression.Refine.EndToEnd.CliAcceptanceEvent
import IxCCAiur.Compression.Refine.EndToEnd.SelectedSoundness
import Ix.Cli.RetiredKeys

/-! # Direct verifier acceptance at the displayed claim

The public key check compares the bytes supplied to the decider against the
digest in the release pin. The two accepted batches use the same key. If its
bytes differ from the release encoding, they witness a collision. Otherwise
the decider's observations feed the displayed-claim events at the same root.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CliAcceptanceEvent

open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed
open CertiFri.Stark (System Profile)
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.IxVMBridge
open IxCCAiur.IxVM.CompiledChain
open Refine.EndToEnd.CompiledIxVMAggrE2E (IxVMVSetFullLeafConclusion IxVMVSetFullTwoRunConclusion)

universe u

open Refine.EndToEnd.ShippedLinkGateSound (DisplayedLeaf DisplayedPair)
open IxCCAiur.IxVM.Wire (addressOfDigestWords specDigestWords)
open Ix.Cli.FormalAiur (ixvmClaimsBytes)

theorem cli_direct_accept_displayed (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {P : Profile} {pre : CertiFri.Stark.Preset}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {vkBytes vk : ByteArray} {balance plain : Bool}
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance plain = true)
    {hex : String} {index : Nat}
    (pinned : Ix.Cli.RetiredKeys.checkDirect (some (hex, some 0)) vk index = .ok ())
    (release : Address.fromString hex = some (Address.blake3Pure vkBytes))
    {A : Type} {verifyM : Digest × Wire.PinnedBatch → OracleComp ByteAns Bool}
    {adv : ByteArray → OracleComp ByteAns A} {out : A → ByteArray × ByteArray × ByteArray}
    {r : (Digest × A) × Bool} {l : Log ByteAns}
    (hr : Outcome (byteExperiment verifyM (keyedAdversary key sys T adv)
      fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] r l)
    (hl : ∀ x y, l.dlookup x = some y → Encoding.keyedDigest x = y)
    {claim : Ix.Claim} {proof : ByteArray}
    (hout : out r.1.2 =
      (ixvmClaimsBytes index claim, Pinned.proofMessagesBytes proof, proof))
    (hacc : Pinned.ixVerifyOnce vk (ixvmClaimsBytes index claim) proof = true)
    (failed : ¬ DisplayedLeaf hΩ claim) :
    (vk ≠ vkBytes ∧ Address.blake3Pure vk = Address.blake3Pure vkBytes) ∨
    (AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (out r.1.2) ∧
      ∃ c : Ix.Claim, (out r.1.2).1 = ixvmClaimsBytes 0 c ∧ ¬ DisplayedLeaf hΩ c) := by
  obtain ⟨idx, same | clash⟩ := Ix.Cli.RetiredKeys.checkDirect_bytes pinned release
  · obtain rfl := Option.some.inj idx.symm
    subst vk
    rw [hout]
    exact .inr ⟨acceptedAtRoot_of_ixVerifyOnce hdec hsys hkc hdec hr hl hacc, claim, rfl, failed⟩
  · exact .inl clash

theorem cli_two_run_accept_displayed (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {P : Profile} {pre : CertiFri.Stark.Preset}
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {vkBytes vk : ByteArray} {balance plain : Bool}
    (hdec : decodeKey vkBytes = some key) (hsys : key.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance plain = true)
    {hex : String} {index : Nat}
    (pinned : Ix.Cli.RetiredKeys.checkDirect (some (hex, some 0)) vk index = .ok ())
    (release : Address.fromString hex = some (Address.blake3Pure vkBytes))
    {A : Type} {verifyM : Digest × Wire.PinnedBatch → OracleComp ByteAns Bool}
    {adv : ByteArray → OracleComp ByteAns A} {outB outA : A → ByteArray × ByteArray × ByteArray}
    {r : (Digest × (A × Bool)) × Bool} {l : Log ByteAns}
    (hr : Outcome (twoBatchExperiment verifyM key sys T adv outB outA) [] r l)
    (hl : ∀ x y, l.dlookup x = some y → Encoding.keyedDigest x = y)
    {claimA : Ix.Claim} {table : Address}
    {claimB : Ix.Claim}
    (binding : claimB = Ix.Claim.binding (addressOfDigestWords specDigestWords) table)
    (wfA : claimA.WF) (wfB : claimB.WF)
    (matched : Ix.Cli.ClaimPolicy.bindingMatches table claimA = true)
    (spec : Ix.Cli.ClaimPolicy.specOf? claimA = some (addressOfDigestWords specDigestWords))
    {proofB proofA : ByteArray}
    (houtB : outB r.1.2.1 =
      (ixvmClaimsBytes index claimB, Pinned.proofMessagesBytes proofB, proofB))
    (houtA : outA r.1.2.1 =
      (ixvmClaimsBytes index claimA, Pinned.proofMessagesBytes proofA, proofA))
    (haccB : Pinned.ixVerifyOnce vk (ixvmClaimsBytes index claimB) proofB = true)
    (haccA : Pinned.ixVerifyOnce vk (ixvmClaimsBytes index claimA) proofA = true)
    (failed : ¬ DisplayedPair hΩ claimA table) :
    (vk ≠ vkBytes ∧ Address.blake3Pure vk = Address.blake3Pure vkBytes) ∨
    (AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (outB r.1.2.1) ∧
      AcceptedBatchInWithCap (2 ^ 39) key l r.1.1 (outA r.1.2.1) ∧
      ∃ (c : Ix.Claim) (t : Address),
        let b := Ix.Claim.binding (addressOfDigestWords specDigestWords) t
        (outB r.1.2.1).1 = ixvmClaimsBytes 0 b ∧ (outA r.1.2.1).1 = ixvmClaimsBytes 0 c ∧
        c.WF ∧ b.WF ∧ Ix.Cli.ClaimPolicy.bindingMatches t c = true ∧
        Ix.Cli.ClaimPolicy.specOf? c = some (addressOfDigestWords specDigestWords) ∧
        ¬ DisplayedPair hΩ c t) := by
  obtain ⟨idx, same | clash⟩ := Ix.Cli.RetiredKeys.checkDirect_bytes pinned release
  · obtain rfl := Option.some.inj idx.symm
    subst vk claimB
    unfold twoBatchExperiment at hr
    rw [houtB, houtA]
    exact .inr ⟨acceptedAtRoot_of_ixVerifyOnce hdec hsys hkc hdec hr hl haccB,
      acceptedAtRoot_of_ixVerifyOnce hdec hsys hkc hdec hr hl haccA, claimA, table,
      rfl, rfl, wfA, wfB, matched, spec, failed⟩
  · exact .inl clash

end Refine.EndToEnd.CliAcceptanceEvent

#guard_kernel_axioms Refine.EndToEnd.CliAcceptanceEvent.cli_direct_accept_displayed
  [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms Refine.EndToEnd.CliAcceptanceEvent.cli_two_run_accept_displayed
  [propext, Classical.choice, Quot.sound]
