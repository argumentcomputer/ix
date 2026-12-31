import Ix.Cert.Aggr.RecursionDeployed
import Ix.Cert.IxVMBridge.EndToEnd
import Ix.Cert.IxVMBridge.RootFacts

set_option autoImplicit false

/-! # The IxVM consumer statement of the leaves of an aggregation tree (`Ix.Cert.Aggr.RecursionConsumer`)

The IxVM bridge (`Ix.Cert.IxVMBridge.Final`) turns the base-field statement of an IxVM batch, with
facts the verifier checks on the batch, into the statement an IxVM consumer reads:
`consumer_of_fieldPlainBase` (one claim) and `consumer2_of_fieldPlainBase` (a `binding` claim and
a typing claim). This file states those statements for the leaves of an aggregation tree; the
theorems that bound their failure are in `Ix.Cert.Aggr.RecursionPcdIx`,
`Ix.Cert.Aggr.RecursionPcdIxTight` and `Ix.Cert.Aggr.RecursionPcdDepth`.

## The leaf statements

For a leaf whose claims bytes are the claim of `verify_claim(d)` at the entry index `idx`
(`ClaimsFor idx d`):

* `ConsumerHolds d`: for every source statement `P` the IxVM circuit is sound for
  (`CircuitSound P`), some observed derivation of `verify_claim(d)` in the IxVM source semantics
  has calls satisfying `P`.
* For a `binding` leaf `dB` and a typing leaf `dA`, `Consumer2 dA dB`: observed derivations of
  `verify_claim(dB)` and `verify_claim(dA)` whose calls satisfy `IxVM.Consistency.ComposedSpec`.
  For a `binding spec a` claim behind `dB` and an in-scope typing claim (`check`/`checkEnv` with
  no user axioms, no assumed leaves, not a literal class) behind `dA` whose context names the
  table address `a`, and every view of its seeds: either the two runs hashed a BLAKE3 collision
  (or computed one side of one from a block they hashed), or the `binding` run hashed table bytes
  that admit as a role table `t` at `a` binding every role, `t` is valid on every group with a
  witness environment over records the `binding` run loaded, and the typing run's environment
  extends it, covers the seeds and has a model (`ConsistentReadOver`). It is a statement of model
  existence and consistency of the environment the typing run read, relative to the table the
  `binding` run fixed, up to a collision among hashed bytes; not a statement that some term
  typechecks in an unspecified environment.

## The facts

`LeafFacts` collects what the bridge's deterministic step needs of one batch preamble: the
base-field statement, Ix's message policy and row bound, trace heights, two-adicity, the
lookup-row budget and the claim. `consumerHolds_of_leafFacts` and `consumer2_of_leafFacts` give
the consumer statements from it; `leafFacts_of_accepted` gives it from the pinned byte-level
verifier's acceptance, the batch policy and the base-field statement. `ConsumerFails` is the event
that some IxVM leaf below the root at depth at most `d` fails its consumer statement, or some
`binding` leaf and typing leaf there fail `Consumer2`.
-/

namespace Ix.Cert.Aggr.RecursionConsumer

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest16 claimFp Consumer2 batchClaimsFp)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Stark (Profile System)
open IxVM.Refinement (CircuitSound digestValue verifyClaim)

/-! ## Paths -/

section Paths

variable {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}

omit [DecidableEq X] in
/-- The node at the path `p ++ [i]` is a child of the node at `p`. -/
theorem nodeAt_snoc {children : Log Y → Node → List Node} {l : Log Y} {n₀ n : Node}
    {p : List ℕ} {i : ℕ} (h : nodeAt children l n₀ (p ++ [i]) = some n) :
    ∃ m, nodeAt children l n₀ p = some m ∧ n ∈ children l m := by
  induction p generalizing n₀ with
  | nil =>
    refine ⟨n₀, rfl, ?_⟩
    simp only [List.nil_append, nodeAt] at h
    split at h
    · rename_i c hc
      simp only [Option.some.injEq] at h
      subst h
      exact List.mem_of_getElem? hc
    · cases h
  | cons j p ih =>
    simp only [List.cons_append, nodeAt] at h
    split at h
    · rename_i c hc
      obtain ⟨m, hm, hmem⟩ := ih h
      exact ⟨m, by simp [nodeAt, hc, hm], hmem⟩
    · cases h

/-- A path that is not empty ends in some last index. -/
theorem exists_snoc_of_ne_nil {p : List ℕ} (h : p ≠ []) : ∃ q i, p = q ++ [i] :=
  ⟨p.dropLast, p.getLast h, (List.dropLast_append_getLast h).symm⟩

end Paths

/-! ## The facts the bridge needs -/

/-- **The consumer statement of one IxVM claim**: for every source statement the IxVM circuit is
sound for, some observed derivation of `verify_claim(d)` has calls satisfying it. -/
def ConsumerHolds (d : Digest16) : Prop :=
  ∀ P : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F) → Digest16 → Prop, CircuitSound P →
    ∃ (value : Aiur.SourceValue IxVM_A.F) (heap : Aiur.Heap IxVM_A.F)
      (calls : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)),
      Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world verifyClaim [digestValue d] [] value
        heap calls ∧ P calls d

/-- What the deterministic step of the bridge needs of one batch preamble: the base-field
statement at the IxVM key's system and fixed traces, the message policy, the row bound, the trace
heights, two-adicity, the lookup-row budget, and the claim of `verify_claim(d)`. -/
def LeafFacts (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idx : ℕ) (d : Digest16) (pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest) : Prop :=
  BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod (aiurProfile kV).bounds
      pre ∧
    messagesOk kV pre.headers.size pre.messages = true ∧ batchRowsOk kV pre = true ∧
    (∀ q ∈ shardPairs pre, (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
    batchClaimsFp pre = [claimFp idx d]

/-- One batch with the facts gives the consumer statement of its claim. -/
theorem consumerHolds_of_leafFacts {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink kV sysV TV idx) {d : Digest16}
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} (h : LeafFacts kV sysV TV idx d pre) :
    ConsumerHolds d := by
  obtain ⟨hs, hm, hr, hh, ht, hl, hc⟩ := h
  exact Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase L hs hm hr hh ht hl hc

/-- A `binding` batch and a typing batch with the facts give the two-run consumer statement;
`IxVM.Refinement.Endpoint.circuitComposed` is the circuit's two-run statement. -/
theorem consumer2_of_leafFacts {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink kV sysV TV idx) {dA dB : Digest16}
    {preA preB : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    (hB : LeafFacts kV sysV TV idx dB preB) (hA : LeafFacts kV sysV TV idx dA preA) :
    Consumer2 dA dB := by
  obtain ⟨sB, fB⟩ := hB
  obtain ⟨sA, fA⟩ := hA
  exact Ix.Cert.IxVMBridge.consumer2_of_fieldPlainBase L
    IxVM.Refinement.Endpoint.circuitComposed.{0} sB sA fB fA

/-- **An accepted IxVM child gives the facts.** Let the deployed IxVM key `kV` have pinned system
`sysV`, commit to the root of `TV`, read back at every root, and pass admissibility. If the node
`n` is under the IxVM family, the pinned byte-level verifier accepts it against some oracle, Ix's
batch policy holds of it, its claims bytes are the claim of `verify_claim(d)`, and its preamble
satisfies the base-field statement at `sysV`, then `LeafFacts` holds at its preamble. -/
theorem leafFacts_of_accepted {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} (hks : kV.toPinnedSystem = some sysV)
    (hroot : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith kV d)) = some (keyWith kV d))
    (hfixed : sysV.FixedOk) {n : ByteNode}
    (hfam : ∃ d, n.1 = encodeKey (keyWith kV d))
    (hacc : ∃ G : DomainSep.KeyedInput → Digest,
      (aiurProfile kV).verifyBytesPinnedOf G n.1 n.2.1 (proofMessagesBytes n.2.2) n.2.2 = true)
    (hpol : batchPolicyOk kV (proofMessagesBytes n.2.2) n.2.2 = true) {idx : ℕ} {d : Digest16}
    (hcl : ClaimsFor idx d n.2.1)
    (hs : BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod
      (aiurProfile kV).bounds (pinnedBatchOf n.2.2).batch.preamble) :
    LeafFacts kV sysV TV idx d (pinnedBatchOf n.2.2).batch.preamble := by
  obtain ⟨e, he⟩ := hfam
  obtain ⟨G, hG⟩ := hacc
  rw [he] at hG
  obtain ⟨hm, hr, hh, ht, hl, hc⟩ := Ix.Cert.IxVMBridge.facts_of_accepted
    (o := (n.2.1, proofMessagesBytes n.2.2, n.2.2)) hks hroot hdecK hfixed hG hpol
  exact ⟨hs, hm, hr, hh, ht, hl, hc idx d hcl⟩

/-! ## Acceptance of a child -/

/-- The tree's verifier accepting an IxVM node from some table gives the pinned byte-level
verifier's acceptance against some oracle and the node's membership in the IxVM family. -/
theorem vm_accepted {PA PV : Profile} {kA kV : Key} {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {n : ByteNode} {T : Log ByteAns} (hV : IsVmNode kA kV n)
    (h : Outcome ((twoKeyVerifier PA PV kA kV msgsOf hvA hvV).verifyM n) T true T) :
    (∃ d, n.1 = encodeKey (keyWith kV d)) ∧
      ∃ G : DomainSep.KeyedInput → Digest,
        PV.verifyBytesPinnedOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true := by
  obtain ⟨G, -, hv⟩ := accepts_of_outcome h
  unfold IsVmNode at hV
  simp only [twoKeyVerifier, RomVerifier.dispatch, hV, Option.elim, twoKeyVerifiers,
    Bool.cond_false, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
  exact ⟨hv.2.1, hv.2.2.1⟩

/-- **The leaf-statement event.** The root is accepted, and some IxVM node below the root at
depth at most `d` carries the claim of `verify_claim(dd)` with `ConsumerHolds dd` false, or some
two IxVM nodes below the root at depth at most `d` carry the claims of `verify_claim(dB)` and
`verify_claim(dA)` with `Consumer2 dA dB` false. -/
def ConsumerFails (kA kV : Key) (idx : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest16), p ≠ [] ∧ p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idx dd n.2.1 ∧
      ¬ ConsumerHolds dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest16),
      pB ≠ [] ∧ pB.length ≤ d ∧ nodeAt children l n₀ pB = some nB ∧ IsVmNode kA kV nB ∧
      ClaimsFor idx dB nB.2.1 ∧
      pA ≠ [] ∧ pA.length ≤ d ∧ nodeAt children l n₀ pA = some nA ∧ IsVmNode kA kV nA ∧
      ClaimsFor idx dA nA.2.1 ∧ ¬ Consumer2 dA dB)

/-- The key facts the deterministic step needs, from the imported-key checker of the deployed
IxVM key. -/
theorem vm_key_facts {vkV : ByteArray} {kV : Key} {TV : FixedTrace Goldilocks}
    {sysV : System Goldilocks Digest} (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) :
    kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV] ∧
      (∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e)) ∧ sysV.FixedOk := by
  obtain ⟨sysV', hsV', -, hrootV, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  obtain rfl : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwV, hckV, -, -, -, -, -, -, -, hadmV, -, -, -⟩ := checked_hyps hchkV' htsV
  exact ⟨hrootV, VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV,
    (Cryptix.CertiFRI.Stark.System.admissible_sound hadmV).1⟩

end Ix.Cert.Aggr.RecursionConsumer
