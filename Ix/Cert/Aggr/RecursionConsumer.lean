import Ix.Cert.Aggr.RecursionDeployed
import Ix.Cert.Aggr.RecursionSim
import Ix.Cert.IxVMBridge.EndToEnd
import Ix.Cert.IxVMBridge.RootFacts

set_option autoImplicit false

/-! # Aggregation soundness for the IxVM consumer statement (`Ix.Cert.Aggr.RecursionConsumer`)

`Ix.Cert.Aggr.RecursionDeployed.ix_aggregation_sound_deployed` bounds the probability that the
root of an aggregation tree is accepted while some IxVM node of the extracted tree has a false
base-field statement (`¬ LeafHolds`). The IxVM bridge (`Ix.Cert.IxVMBridge.Final`) turns that
statement, with facts the verifier checks on the batch, into the statement an IxVM consumer reads:
`consumer_of_fieldPlainBase` (one claim) and `consumer2_of_fieldPlainBase` (a `binding` claim and
a typing claim). This file composes the two.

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

## The tree

The tree theorem bounds the event that some node at depth at most `d` has an invalid extracted
witness. Outside it, every node at depth at most `d` is valid; a node below the root is a child
of a valid aggregation node, so the in-circuit verification accepted it (`CircuitVerifies`), and
that verification gives the facts the bridge needs besides the statement: the pinned byte-level
verifier accepts the child against some oracle (trace heights, two-adicity, the lookup-row
budget, the claims), and Ix's batch policy (`batchPolicyOk`: message policy and row bound)
holds of it (`ChildPolicyRefines`). So every IxVM leaf below the root, at depth at most `d`, has
its consumer statement, and every pair of a `binding` leaf and a typing leaf has `Consumer2`.
Both events are covered by the same bound, with no factor for the number of leaves or pairs: the
bound is already over all node positions of the tree.
-/

namespace Ix.Cert.Aggr.RecursionConsumer

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 claimFp Consumer2 batchClaimsFp)
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.Stark (Profile System)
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

/-- **Ix's batch policy holds of every IxVM child the circuit verifies.** Under source soundness
of the verifier modules (`RecursionSourceSound preparedR`, by which each in-circuit child
verification is a run of `verifyBatchBytes`, which runs `batchPolicyOk`), every IxVM child of a
valid aggregation node passes `batchPolicyOk` at the IxVM key: the message policy, the row bound
and the proof-of-work witness checks. -/
def ChildPolicyRefines (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
    (kA kV : Key) (R : RecSystem ByteAns ByteNode) : Prop :=
  RecursionSourceSound preparedR → ∀ l n, IsAggrNode kA kV n → R.Good l n →
    ∀ c ∈ R.children l n, IsVmNode kA kV c →
      batchPolicyOk kV (proofMessagesBytes c.2.2) c.2.2 = true

/-- **The consumer statement of one IxVM claim**: for every source statement the IxVM circuit is
sound for, some observed derivation of `verify_claim(d)` has calls satisfying it. -/
def ConsumerHolds (d : Digest8) : Prop :=
  ∀ P : List (Aiur.Generic.SourceSemantics.Call IxVM.F) → Digest8 → Prop, CircuitSound P →
    ∃ (value : Aiur.SourceValue IxVM.F) (heap : Aiur.Heap IxVM.F)
      (calls : List (Aiur.Generic.SourceSemantics.Call IxVM.F)),
      Aiur.Generic.SourceSemantics.ObsFn IxVM.source.world verifyClaim [digestValue d] [] value
        heap calls ∧ P calls d

/-- What the deterministic step of the bridge needs of one batch preamble: the base-field
statement at the IxVM key's system and fixed traces, the message policy, the row bound, the trace
heights, two-adicity, the lookup-row budget, and the claim of `verify_claim(d)`. -/
def LeafFacts (kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idx : ℕ) (d : Digest8) (pre : CertiFri.Stark.BatchPreamble Goldilocks Digest) : Prop :=
  BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod (aiurProfile kV).bounds
      pre ∧
    messagesOk kV pre.headers.size pre.messages = true ∧ batchRowsOk kV pre = true ∧
    (∀ q ∈ shardPairs pre, (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
    batchClaimsFp pre = [claimFp idx d]

/-- One batch with the facts gives the consumer statement of its claim. -/
theorem consumerHolds_of_leafFacts {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink kV sysV TV idx) {d : Digest8}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest} (h : LeafFacts kV sysV TV idx d pre) :
    ConsumerHolds d := by
  obtain ⟨hs, hm, hr, hh, ht, hl, hc⟩ := h
  exact Ix.Cert.IxVMBridge.consumer_of_fieldPlainBase L hs hm hr hh ht hl hc

/-- A `binding` batch and a typing batch with the facts give the two-run consumer statement;
`IxVM.Refinement.Endpoint.circuitComposed` is the circuit's two-run statement. -/
theorem consumer2_of_leafFacts {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink kV sysV TV idx) {dA dB : Digest8}
    {preA preB : CertiFri.Stark.BatchPreamble Goldilocks Digest}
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
    (hpol : batchPolicyOk kV (proofMessagesBytes n.2.2) n.2.2 = true) {idx : ℕ} {d : Digest8}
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
  exact hv.2

/-- **Below a valid level, every node is a verified child.** If every node on the path `p` from
the root is valid, the node at `p ++ [i]` is a child of a valid node and the tree's verifier,
answered from that node's circuit table, accepts it. -/
theorem child_accepted {R : RecSystem ByteAns ByteNode} {b : ℕ} (hCV : CircuitVerifies R b)
    {l : Log ByteAns} {n₀ n : ByteNode} {p : List ℕ} {i : ℕ}
    (h : nodeAt R.children l n₀ (p ++ [i]) = some n)
    (hG : ∀ m, nodeAt R.children l n₀ p = some m → R.Good l m) :
    ∃ m, R.Good l m ∧ n ∈ R.children l m ∧
      Outcome (R.verifier.verifyM n) (R.calls l m n) true (R.calls l m n) := by
  obtain ⟨m, hm, hmem⟩ := nodeAt_snoc h
  exact ⟨m, hG m hm, hmem, hCV.verifies l m (hG m hm) n hmem⟩

/-- **The leaf-statement event.** The root is accepted, and some IxVM node below the root at
depth at most `d` carries the claim of `verify_claim(dd)` with `ConsumerHolds dd` false, or some
two IxVM nodes below the root at depth at most `d` carry the claims of `verify_claim(dB)` and
`verify_claim(dA)` with `Consumer2 dA dB` false. -/
def ConsumerFails (kA kV : Key) (idx : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  (∃ (p : List ℕ) (n : ByteNode) (dd : Digest8), p ≠ [] ∧ p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ IsVmNode kA kV n ∧ ClaimsFor idx dd n.2.1 ∧
      ¬ ConsumerHolds dd) ∨
    (∃ (pB pA : List ℕ) (nB nA : ByteNode) (dB dA : Digest8),
      pB ≠ [] ∧ pB.length ≤ d ∧ nodeAt children l n₀ pB = some nB ∧ IsVmNode kA kV nB ∧
      ClaimsFor idx dB nB.2.1 ∧
      pA ≠ [] ∧ pA.length ≤ d ∧ nodeAt children l n₀ pA = some nA ∧ IsVmNode kA kV nA ∧
      ClaimsFor idx dA nA.2.1 ∧ ¬ Consumer2 dA dB)

/-- **The consumer event lies in the tree event.** For the tree's recursive system `R` over the
deployed IxVM key `kV` (pinned system `sysV`, committing to the root of `TV`, reading back at every
root, `sysV.FixedOk`) and the link `L`: if the circuit verifies its children, nodes not under the
aggregation key have no children, and Ix's batch policy holds of every IxVM child of a valid
aggregation node, then whenever `ConsumerFails` holds of a log at depth `d`, some node at depth at
most `d` of the tree extracted from that log has an invalid witness. -/
theorem exists_bad_of_consumerFails {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {b idx : ℕ}
    (L : IxVMLink kV sysV TV idx) (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk)
    (hCV : CircuitVerifies
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) b)
    (hleaf : ∀ l n, ¬ IsAggrNode kA kV n → children l n = [])
    (hpol : ∀ l n, IsAggrNode kA kV n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n →
      ∀ c ∈ children l n, IsVmNode kA kV c →
        batchPolicyOk kV (proofMessagesBytes c.2.2) c.2.2 = true)
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ} (hE : ConsumerFails kA kV idx children n₀ d l) :
    ∃ p : List ℕ, p.length ≤ d ∧ ∃ n, nodeAt children l n₀ p = some n ∧
      ¬ (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children
        calls).Good l n := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls
    with hR
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have facts : ∀ (p : List ℕ) (n : ByteNode) (dd : Digest8), p ≠ [] → p.length ≤ d →
      nodeAt children l n₀ p = some n → IsVmNode kA kV n → ClaimsFor idx dd n.2.1 →
      LeafFacts kV sysV TV idx dd (pinnedBatchOf n.2.2).batch.preamble := by
    intro p n dd hne hp hn hV hcl
    obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
    have hq : q.length ≤ d := by simp at hp; omega
    obtain ⟨m, hGm, hmem, hout⟩ := child_accepted (R := R) hCV hn (hall q hq)
    have hAm : IsAggrNode kA kV m := by
      by_contra hna
      have hnil : R.children l m = [] := hleaf l m hna
      rw [hnil] at hmem
      cases hmem
    obtain ⟨hfam, hacc'⟩ := vm_accepted hV hout
    have hp' := hpol l m hAm hGm n hmem hV
    have hlh : LeafHolds kV (sysV.withFixedCommit default) TV n :=
      leafHolds_of_good hV (hall _ hp n hn)
    exact leafFacts_of_accepted hsV hrootV hdecK hfixed hfam hacc' hp' hcl hlh
  rcases hE with ⟨p, n, dd, hne, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hneB, hpB, hnB, hVB, hclB, hneA, hpA, hnA, hVA, hclA, hnot⟩
  · exact hnot (consumerHolds_of_leafFacts L (facts p n dd hne hp hn hV hcl))
  · exact hnot (consumer2_of_leafFacts L (facts pB nB dB hneB hpB hnB hVB hclB)
      (facts pA nA dA hneA hpA hnA hVA hclA))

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
    (CertiFri.Stark.System.admissible_sound hadmV).1⟩

/-! ## The theorem -/

/-- **Soundness of Ix aggregation for the IxVM consumer statement.**

`vkA`, `vkV` are the deployed aggregation and IxVM key bytes with fixed traces `TA`, `TV`; each
decodes, passes CertiFRI's imported-key checker at its Aiur profile (implied by what `ix verify`
runs, `keyChecksPinnedImported_of_ixVerify`), and has pinned system `sysA`, `sysV`. `L` links the
IxVM key to the IxVM program at the entry index `idx` (`ixvmLink_formalKey` builds it for the
Lean-computed IxVM key from the root-message facts). Then:

* `verifyBatchBytes` on `vkA` accepts only what the pinned byte-level verifier of the key's Aiur
  profile accepts with keyed BLAKE3 on `encodeKey kA`, the root node's key bytes;
* there are computations `vA`, `vV` of the two node checks such that, for the recursive system
  `R` of the tree, under `AggregateSourceRefines`, `RecursionSourceSound`, `ChildPolicyRefines`
  and the recursion heuristic `InCircuitHashesAreOracleQueriesAfter` with error `δ`, for every
  adversary that runs after the key generation, reads both roots and makes at most `Q` queries:

  ```
  Pr[root accepted ∧ (some IxVM leaf below the root at depth ≤ d has a claim whose consumer
       statement fails ∨ some binding leaf and typing leaf there fail Consumer2)]
    ≤ nodeBound b d · (∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + δ (NS + (Q + N)))
  ```

  the bound of `ix_aggregation_sound_deployed`. -/
theorem ix_aggregation_consumer_sound {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idx) (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
        (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
          List ByteNode)
        (callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
          Log ByteAns)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) (b : ℕ),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
          callsOf b →
        RecursionSourceSound preparedR →
        ChildPolicyRefines preparedR kA kV R →
        ∀ δ : ℕ → ℝ, InCircuitHashesAreOracleQueriesAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R δ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode) (d : ℕ),
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx R.children (root r.1) d l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (nodeBound b d : ℝ) *
              ((∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                    (sysV.withFixedCommit default) TA TV
                    (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                      (sysV.withFixedCommit default) TA TV) i
                  (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) +
                δ (NS + (Q + R.verifier.queries))) := by
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  obtain rfl : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  obtain rfl : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_tree_not_good_le hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA preparedR argsOf childrenOf callsOf children calls b R hAgg hRec hPol δ hH A adv
    Q hQ root d _
  have hCV := circuitVerifies_of_aggregateSourceRefines hAgg hRec
  exact (prob_mono (fun r l ⟨hacc, hE⟩ => ⟨hacc, exists_bad_of_consumerFails L hsV hrootV hdecK
      hfixed hCV hAgg.leaf (hPol hRec) hE⟩) _ _).trans
    (H children calls b hCV δ hH A adv Q hQ root d)

/-- **Soundness of Ix aggregation for the IxVM consumer statement, simultaneous form.** For any
computations `vA`, `vV` of the two node checks and the tree's recursive system `R`, under
`AggregateSourceRefines`, `RecursionSourceSound`, `ChildPolicyRefines`, simultaneous knowledge
soundness of `R`'s verifier after the key generation with error `κ`
(`KnowledgeSoundSimAfter`), and the recursion heuristic as one event of the log with error `δ`
(`InCircuitHashesAreOracleQueriesSimAfter`): for every adversary that runs after the key
generation and makes at most `Q` queries, and every depth `d`,

```
Pr[root accepted ∧ (some IxVM leaf below the root at depth ≤ d has a claim whose consumer
     statement fails ∨ some binding leaf and typing leaf there fail Consumer2)]
  ≤ κ (Q + N) + δ (Q + N)
```

with `N` the verifier's query bound. The bound does not depend on `d`, the arity, or the number of
leaves. -/
theorem ix_aggregation_consumer_sound_sim {vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx : ℕ}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idx) {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
    (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode)
    (callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
      Log ByteAns)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) (b : ℕ)
    (hAgg : AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV)
      (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
        children calls) argsOf childrenOf callsOf b)
    (hRec : RecursionSourceSound preparedR)
    (hPol : ChildPolicyRefines preparedR kA kV
      (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
        children calls))
    {κ δ : ℕ → ℝ}
    (hKS : KnowledgeSoundSimAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
        children calls).verifier
      (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
        children calls).Good κ)
    (hH : InCircuitHashesAreOracleQueriesSimAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
        children calls) δ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode) (d : ℕ) :
    let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV
      children calls
    prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx R.children (root r.1) d l)
      (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      κ (Q + R.verifier.queries) + δ (Q + R.verifier.queries) := by
  intro R
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  have hCV := circuitVerifies_of_aggregateSourceRefines hAgg hRec
  refine (prob_mono (fun r l ⟨hacc, hE⟩ => ?_) _ _).trans
    (prob_tree_not_good_le_sim_after R hCV _ hKS hH adv hQ root)
  obtain ⟨p, -, n, hn, hbad⟩ := exists_bad_of_consumerFails L hsV hrootV hdecK hfixed hCV
    hAgg.leaf (hPol hRec) hE
  exact ⟨hacc, p, n, hn, hbad⟩


/-- **Soundness of Ix aggregation for the IxVM consumer statement, for the Lean-computed IxVM
key.** `ix_aggregation_consumer_sound` with the link built from runnable checks
(`ixvmLink_formalKey_of_checks`): the certified compilation `buildExported groups`, the export of
the IxVM entry, the key `formalKeyOfCert` computes (which the deployed bytes `vkV` decode to), and
the root-message checks `rootChecksB`; `TV` is the fixed trace of the compiled bytecode and the
entry index is `FormalKey.entryIndex`. -/
theorem ix_aggregation_consumer_sound_formal {vkA vkV : ByteArray} {kA kV : Key}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : IxVM.CompiledCert id} {ex : Aiur.Execution.Export IxVM.F}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hb : Ix.Cert.MultiStark.FormalKey.buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM.source.exportExecution [IxVM.entry] = .ok ex)
    (hk : Ix.Cert.MultiStark.FormalKey.formalKeyOfCert cert ex = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hroots : Ix.Cert.IxVMBridge.rootChecksB cert
      (Ix.Cert.MultiStark.FormalKey.callableIndexOf
        (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex))
      Ix.Cert.MultiStark.FormalKey.entryIndex = true)
    {TV : FixedTrace Goldilocks}
    (hTV : TV = Ix.Cert.MultiStark.FixedTables.fixedTrace sysV
      (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
        (Ix.Cert.MultiStark.FormalKey.certBytecode cert ex)).fixedTables)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes vkA claimsBytes proofBytes maxLogDeg? = true →
        (aiurProfile kA).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
        (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
          List ByteNode)
        (callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
          Log ByteAns)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) (b : ℕ),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
          callsOf b →
        RecursionSourceSound preparedR →
        ChildPolicyRefines preparedR kA kV R →
        ∀ δ : ℕ → ℝ, InCircuitHashesAreOracleQueriesAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R δ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode) (d : ℕ),
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV Ix.Cert.MultiStark.FormalKey.entryIndex
              R.children (root r.1) d l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (nodeBound b d : ℝ) *
              ((∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                    (sysV.withFixedCommit default) TA TV
                    (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                      (sysV.withFixedCommit default) TA TV) i
                  (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) +
                δ (NS + (Q + R.verifier.queries))) := by
  obtain ⟨sysV', hsV', -, hrootV, -⟩ := deployed_family hdecV hchkV
  obtain rfl : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  have hc : kV.preprocessedCommit.isSome = true := by rw [hrootV]; rfl
  obtain ⟨-, ⟨L⟩⟩ := Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks hb hex hk hsV hc hroots
  subst hTV
  exact ix_aggregation_consumer_sound hdecA hchkA hsA hdecV hchkV hsV L s₀

end Ix.Cert.Aggr.RecursionConsumer
