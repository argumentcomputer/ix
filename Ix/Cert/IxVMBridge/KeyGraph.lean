import Ix.Cert.IxVMBridge.Imported
import Ix.Cert.IxVMBridge.TwoRun
import Ix.Cert.IxVMBridge.Adapt
import Ix.Cert.IxVMBridge.Messages
import Ix.Cert.IxVMBridge.Budget
import Ix.Cert.IxVMBridge.ShardedRom
import Ix.Cert.IxVMBridge.ShardedCheckMemo
import Ix.Cert.IxVMBridge.ClaimsBytes

set_option autoImplicit false

/-! # Program-independent key-graph, claim, and batch-acceptance bridge

Re-exports the generic verifying-key semantics (`KeyGraphSem`, `FixedTableSem`, `keyNodeVal`,
`loweredExprVal`, `fixedRowFp` from `Ix.Cert.IxVMBridge.KeySem`), sharded lowering/ROM/budget
adaptation (`Adapt`, `Messages`, `Budget`, `ShardedRom`, `ShardedCheckMemo`), and byte-level
claims and batch-acceptance lemmas (`foldl_append_claims`, `batchClaimsFp_eq`, `AcceptedIn`,
`facts_of_accepted`), with zero `IxVM_A` imports.

`Ix.Cert.IxVMBridge.Final` imports this module and layers the `IxVM_A`-specific `IxVMLink`,
`consumer_of_fieldPlainBase`, and `ixvm_two_run_soundness` on top; generic consumers under
`Ix.Cert.ProgramBridge` import this module directly without pulling in `IxVM_A`.
-/

namespace Ix.Cert.IxVMBridge

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink
open Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.Pinned

/-! ## Claims -/

theorem foldl_append_claims (hs : List (Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest))
    (acc : Array (Array Goldilocks)) :
    (hs.foldl (fun acc h => acc ++ h.claims) acc).toList =
      acc.toList ++ hs.flatMap fun h => h.claims.toList := by
  induction hs generalizing acc with
  | nil => simp
  | cons h t ih => simp [ih]

/-- The base-field claims of a batch are its claims (`batchClaims`, in shard order) read through
`Goldilocks.toZMod`. -/
theorem batchClaimsFp_eq (b : Wire.Batch) :
    batchClaimsFp b.preamble =
      (batchClaims b).toList.map fun c => c.toList.map Ix.Cert.MultiStark.baseToFp := by
  simp only [batchClaimsFp, batchClaims, ← Array.foldl_toList, foldl_append_claims,
    List.nil_append, List.map_flatMap]
  rfl

/-! ## Acceptance in the experiment -/

/-- **A batch accepted in the experiment**: some oracle agreeing with the log `l` makes the pinned
byte-level verifier of the key's Aiur profile accept the claims, messages and proof bytes `o` for
the key with root `d`, and the batch passes Ix's batch checks (`batchPolicyOk`, which
`verifyBatchBytes` runs). -/
def AcceptedIn (key : Key) (l : Log ByteAns) (d : Digest)
    (o : ByteArray × ByteArray × ByteArray) : Prop :=
  (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
    (aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d)) o.1 o.2.1 o.2.2 = true) ∧
  batchPolicyOk key o.2.1 o.2.2 = true

/-- **What an accepted batch gives the deterministic step**: its preamble passes the message
policy and the row bound, its trace heights the height and two-adicity checks, its lookup rows
the key's budget (below `2 ^ 63`), and its claims are the claims the claims bytes decode to. -/
theorem facts_of_accepted {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d)) o.1 o.2.1 o.2.2
      = true)
    (hpol : batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    messagesOk key pre.headers.size pre.messages = true ∧ batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [aiurProfile_bounds hbs] at hlk
    have := lookupRowsBudget_lt sys (aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

end Ix.Cert.IxVMBridge
