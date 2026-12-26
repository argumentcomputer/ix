import Ix.Cert.IxVMBridge.KeyGraph
import Ix.Cert.ProgramBridge.Link

set_option autoImplicit false

/-! # The claims of an accepted batch, for any entry

`Ix.Cert.IxVMBridge.facts_of_accepted` ends with the claims of an accepted batch for claims bytes
of `verify_claim` on a digest. Here the claims bytes are those of any entry at index `idx` whose
claim words are `ws` (`ClaimsForOf idx ws`): the batch claims are then the single claim
`claimFpOf idx ws`, the form the `hclaims` hypothesis of
`Ix.Cert.ProgramBridge.consumerOf_fieldPlainBase` takes.

* `batchClaimsFp_of_acceptedOf`: from acceptance by the pinned byte-level verifier alone.
* `factsOf_accepted`: `Ix.Cert.IxVMBridge.facts_of_accepted` with this generic last conjunct.
-/

namespace Ix.Cert.ProgramBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Ix.Cert.IxVMBridge

/-- **The claims of an accepted batch are the claims its claims bytes decode to**: when the
pinned byte-level verifier accepts claims bytes `o.1` that decode to the single claim
`claimFpOf idx ws`, the preamble of the batch `o.2.2` decodes to has exactly that claim. -/
theorem batchClaimsFp_of_acceptedOf {key : Key} {G : DomainSep.KeyedInput → Digest}
    {vk : ByteArray} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedOf G vk o.1 o.2.1 o.2.2 = true)
    {idx : ℕ} {ws : List Fp} (hcl : ClaimsForOf idx ws o.1) :
    batchClaimsFp (pinnedBatchOf o.2.2).batch.preamble = [claimFpOf idx ws] := by
  obtain ⟨-, -, key', sys', expected, msgs, pb, -, -, -, hc, -, hb, -, -, hcl', -, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  obtain ⟨cc, hdc, hcc⟩ := hcl
  rw [hc] at hdc
  cases hdc
  rw [hpb, batchClaimsFp_eq, hcl']
  simp [hcc]

/-- **What an accepted batch gives the deterministic step of any entry**:
`Ix.Cert.IxVMBridge.facts_of_accepted`, with the claims of the batch for claims bytes of any
entry at index `idx` with claim words `ws`. -/
theorem factsOf_accepted {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) =
      some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedOf G
      (encodeKey (keyWith key d)) o.1 o.2.1 o.2.2 = true)
    (hpol : batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    messagesOk key pre.headers.size pre.messages = true ∧
    batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx ws, ClaimsForOf idx ws o.1 → batchClaimsFp pre = [claimFpOf idx ws]) := by
  obtain ⟨hmsg, hrows, hheights, htwo, hlk, -⟩ :=
    facts_of_accepted hks hroot hdecK hfixed hacc hpol
  exact ⟨hmsg, hrows, hheights, htwo, hlk, fun _ _ h => batchClaimsFp_of_acceptedOf hacc h⟩

end Ix.Cert.ProgramBridge
