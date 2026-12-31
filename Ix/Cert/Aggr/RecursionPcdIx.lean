import Ix.Cert.Aggr.RecursionConsumer
import Ix.Cert.Aggr.RecursionPcd

set_option autoImplicit false

/-! # Ix aggregation under the recursive-composition assumption (`Ix.Cert.Aggr.RecursionPcdIx`)

One aggregation step over IxVM leaves: the root is a proof for the deployed aggregation key,
verified against the random oracle; its children are IxVM proofs verified inside the aggregation
circuit with keyed BLAKE3.

* The root's knowledge error is CertiFRI's keyed bound, a theorem in the random-oracle model.
* The children are those of the root's extracted witness, an accepting execution of
  `MultiStark::ix_aggr` (`AggregateExecution`), and they are the byte strings the execution's child
  checks consume (`ChildArgsDecode`).
* The children's statements rest on the recursive-composition assumption in its soundness form
  (`ChildSoundAfter`) with `Holds := VmChildStatement`: every IxVM child that a valid aggregation
  witness carries, for every claim `verify_claim(d)` it carries, has the facts `LeafFacts` its
  consumer reads (the base-field statement at the IxVM key, Ix's message policy and row bound,
  the trace heights, two-adicity, the lookup-row budget, the claim as the batch's only claim). A
  heuristic about the circuit's own child check with a concrete hash, not provable in the
  random-oracle model; it does not route through any other verifier's acceptance of the child.
* `ix_aggregation_consumer_sound_pcd`: for the deployed keys, Pr[root accepted ∧ (some IxVM child
  of the root carries the claim of `verify_claim(dd)` with `¬ ConsumerHolds dd` ∨ some `binding`
  and typing children fail `Consumer2`)] ≤ the root's error + `κ`. No node factor and no
  recursion-heuristic `δ`.
-/

namespace Ix.Cert.Aggr.RecursionPcdIx

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest16 Consumer2)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Stark (Profile System)

/-- The statement of a child under the soundness form: an IxVM child has CertiFRI's base-field
statement at the IxVM key's template system. -/
def VmChildHolds (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (c : ByteNode) : Prop :=
  IsVmNode kA kV c → LeafHolds kV (sysV.withFixedCommit default) TV c

/-- **The statement of an IxVM child as its consumer reads it.** For every claim `verify_claim(d)`
its claims bytes carry at entry index `idx`, the preamble CertiFRI's decoder reads from its proof
bytes satisfies `LeafFacts`: the base-field statement at the IxVM key's system and fixed traces,
Ix's message policy and row bound, the trace heights, two-adicity, the lookup-row budget, and
that claim as the batch's only claim. It does not mention any verifier: it is what must be true of
an accepted child for the consumer statement to follow. -/
def VmChildStatement (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idx : ℕ) (c : ByteNode) : Prop :=
  IsVmNode kA kV c → ∀ d : Digest16, ClaimsFor idx d c.2.1 →
    LeafFacts kV sysV TV idx d (pinnedBatchOf c.2.2).batch.preamble

/-- **Children with their statements give the consumer statement at depth one.** If every child of
`n₀` has `VmChildStatement`, no IxVM child of `n₀` fails `ConsumerHolds`, and no two fail
`Consumer2`. Nothing is assumed about how the children were verified. -/
theorem not_consumerFails_of_statements {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink kV sysV TV idx)
    {children : Log ByteAns → ByteNode → List ByteNode} {l : Log ByteAns} {n₀ : ByteNode}
    (hH : ∀ c ∈ children l n₀, VmChildStatement kA kV sysV TV idx c) :
    ¬ ConsumerFails kA kV idx children n₀ 1 l := by
  have facts : ∀ (p : List ℕ) (n : ByteNode) (dd : Digest16), p ≠ [] → p.length ≤ 1 →
      nodeAt children l n₀ p = some n → IsVmNode kA kV n → ClaimsFor idx dd n.2.1 →
      LeafFacts kV sysV TV idx dd (pinnedBatchOf n.2.2).batch.preamble := by
    intro p n dd hne hp hn hV hcl
    obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
    have hq : q = [] := by simpa using hp
    subst hq
    obtain ⟨m, hm0, hmem⟩ := nodeAt_snoc (children := children) hn
    simp only [nodeAt, Option.some.injEq] at hm0
    subst hm0
    exact hH n hmem hV dd hcl
  rintro (⟨p, n, dd, hne, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hneB, hpB, hnB, hVB, hclB, hneA, hpA, hnA, hVA, hclA, hnot⟩)
  · exact hnot (consumerHolds_of_leafFacts L (facts p n dd hne hp hn hV hcl))
  · exact hnot (consumer2_of_leafFacts L (facts pB nB dB hneB hpB hnB hVB hclB)
      (facts pA nA dA hneA hpA hnA hVA hclA))

/-- **Deriving `VmChildStatement` from acceptance, batch policy, and `VmChildHolds` (IX-79).**
On a deployed IxVM key (`hdecV`, `hchkV`, `hsV`), if an IxVM node `c` is accepted by
`twoKeyVerifier`, satisfies Ix's batch policy `batchPolicyOk`, and satisfies the base-field
statement `VmChildHolds`, then all seven conjuncts of `LeafFacts` (`VmChildStatement`) follow
from acceptance (`leafFacts_of_accepted`) rather than being assumed separately. -/
theorem vmChildStatement_of_accepted {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ} (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) {l : Log ByteAns} {c : ByteNode}
    (hacc : Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c)
    (hpol : batchPolicyOk kV (proofMessagesBytes c.2.2) c.2.2 = true)
    (hH : VmChildHolds kA kV sysV TV c) :
    VmChildStatement kA kV sysV TV idx c := by
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  intro hV d hcl
  obtain ⟨G, -, hv⟩ := hacc
  have hV' : familyIdx kA kV c = some false := hV
  simp only [twoKeyVerifier, RomVerifier.dispatch, hV', Option.elim, twoKeyVerifiers,
    Bool.cond_false, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
  exact leafFacts_of_accepted hsV hrootV hdecK hfixed hv.2.1 hv.2.2.1 hpol hcl (hH hV)

/-- **An accepted IxVM node with a valid extracted witness has `VmChildStatement` (IX-2).** On a
deployed IxVM key (`hdecV`, `hchkV`, `hsV`), if the tree's verifier accepts the IxVM node `c`
against an oracle agreeing with the log and its witness extracted from the log is valid
(`twoKeyGood`), all seven conjuncts of `LeafFacts` hold of it. Nothing is assumed: the verifier's
gate checks Ix's batch policy (`batchPolicyOk_of_twoKey_accepts`), validity gives the base-field
statement (`leafHolds_of_good`), and acceptance gives the rest (`leafFacts_of_accepted`). This is
the leaf clause of the knowledge form at every node its acceptance clause reaches. -/
theorem vmChildStatement_of_accepted_good {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ} (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) {l : Log ByteAns} {c : ByteNode}
    (hacc : Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c)
    (hG : twoKeyGood PA (aiurProfile kV) kA kV sysA (sysV.withFixedCommit default) TA TV l c) :
    VmChildStatement kA kV sysV TV idx c := fun hV =>
  vmChildStatement_of_accepted hdecV hchkV hsV hacc ((batchPolicyOk_of_twoKey_accepts hacc).2 hV)
    (fun hV' => leafHolds_of_good hV' hG) hV

/-- **Deriving `ChildSoundAfter` for `VmChildStatement` from `ChildSoundAfter` for
`VmChildHolds` plus child acceptance and batch policy (IX-79).** When every IxVM child of an
accepted valid witness is accepted by the verifier and passes `batchPolicyOk`, the soundness
assumption needs only the base-field statement `VmChildHolds`; the policy and claim conjuncts of
`LeafFacts` are derived from acceptance via `vmChildStatement_of_accepted`. -/
theorem childSound_vmChildStatement_of_holds {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ : ℕ → ℝ}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hC : ChildSoundAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      Class (VmChildHolds kA kV sysV TV) κ)
    (hchildAcc : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n, IsVmNode kA kV c →
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c ∧
      batchPolicyOk kV (proofMessagesBytes c.2.2) c.2.2 = true) :
    ChildSoundAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      Class (VmChildStatement kA kV sysV TV idx) κ := by
  intro A adv Q hQ root hcl
  refine (prob_mono_of_outcome
    (E' := fun r l => r.2 = true ∧
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l (root r.1) ∧
      ∃ c ∈ children l (root r.1), ¬ VmChildHolds kA kV sysV TV c)
    fun r l hr ⟨hacc, hG, c, hc, hn⟩ => ?_).trans (hC A adv Q hQ root hcl)
  have hAcc : Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
      l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
  refine ⟨hacc, hG, c, hc, fun hH => hn ?_⟩
  intro hV
  have ⟨hcAcc, hcPol⟩ := hchildAcc l (root r.1) hAcc hG c hc hV
  exact vmChildStatement_of_accepted hdecV hchkV hsV hcAcc hcPol hH hV

/-- **Depth one from the root's error and the soundness form.** For any recursive system `R`
whose root has knowledge error `κ₀` and whose children satisfy the soundness form with
`Holds := VmChildStatement`, Pr[root accepted ∧ `ConsumerFails` at depth one] ≤ `κ₀ Q + κ Q`. -/
theorem prob_consumerFails_one_le {K : Type} {setup : OracleComp ByteAns K}
    {R : RecSystem ByteAns ByteNode} {Class : AdversaryClass ByteAns K ByteNode}
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx) {κ₀ κ : ℕ → ℝ} (h₀ : RootKnowledgeAfter setup R κ₀)
    (hC : ChildSoundAfter setup R Class (VmChildStatement kA kV sysV TV idx) κ) {A : Type}
    (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) :
    prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx R.children (root r.1) 1 l)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ₀ Q + κ Q :=
  (prob_mono (fun r l ⟨hacc, hE⟩ => ⟨hacc, by
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      exact not_consumerFails_of_statements L hall hE⟩) _ _).trans
    (prob_children_not_holds_le h₀ hC adv hQ root hcl)

/-- **Depth one with root `ix_aggr` execution extraction (IX-24).** Genuinely uses both
`AggregateExecution.execution` (acceptance-bound) and `ChildArgsDecode`: on an accepted
aggregation root, either the root fails knowledge soundness (`κ₀ Q`), or an accepting
`MultiStark::ix_aggr` execution witnesses `R.children l (root r.1) = decodedChildren dec cs` and
every IxVM child satisfies the consumer statement (outside error `κ Q`). -/
theorem prob_exec_consumerFails_one_le {K : Type} {setup : OracleComp ByteAns K}
    {R : RecSystem ByteAns ByteNode} {Class : AdversaryClass ByteAns K ByteNode}
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {dec : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ℕ → ByteNode}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    (L : IxVMLink kV sysV TV idx)
    (hDec : ChildArgsDecode preparedA dec childrenOf)
    (hAgg : AggregateExecution preparedA (IsAggrNode kA kV) R argsOf childrenOf)
    {κ₀ κ : ℕ → ℝ} (h₀ : RootKnowledgeAfter setup R κ₀)
    (hC : ChildSoundAfter setup R Class (VmChildStatement kA kV sysV TV idx) κ) {A : Type}
    (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) :
    prob (fun r l => r.2 = true ∧
        ((IsAggrNode kA kV (root r.1) ∧
          ¬ ∃ (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp)
              (heap : Aiur.Heap Ix.Cert.MultiStark.Fp)
              (cs : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
              preparedA.ObsFn ixAggrEntry (argsOf (root r.1).2.1) value heap cs ∧
              R.children l (root r.1) = decodedChildren dec cs) ∨
         ConsumerFails kA kV idx R.children (root r.1) 1 l))
      (experiment R.verifier (afterSetup setup adv) root) [] ≤ κ₀ Q + κ Q := by
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      ∃ c ∈ R.children l (root r.1), ¬ VmChildStatement kA kV sysV TV idx c)
    fun r l hr ⟨hacc, hbad⟩ => ?_).trans
      (add_le_add (h₀ A adv Q hQ root) (hC A adv Q hQ root hcl))
  by_cases hG : R.Good l (root r.1)
  · rcases hbad with ⟨hAggr, hno⟩ | hF
    · have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
      obtain ⟨value, heap, cs, hobs, hch⟩ := hAgg.execution l (root r.1) hAggr hAcc hG
      rw [hDec _ _ _ _ hobs] at hch
      exact absurd ⟨value, heap, cs, hobs, hch⟩ hno
    · refine Or.inr ⟨hacc, hG, ?_⟩
      by_contra hall
      simp only [not_exists, not_and, not_not] at hall
      exact not_consumerFails_of_statements L hall hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Soundness of Ix aggregation for the IxVM consumer statement, one aggregation step, under the
recursive-composition assumption.**

`vkA`, `vkV` are the deployed aggregation and IxVM key bytes with fixed traces `TA`, `TV`, pinned
systems `sysA`, `sysV`; each decodes (`decodeKey`) and passes CertiFRI's imported-key checker at
its Aiur profile (implied by what `ix verify` runs, `keyChecksPinnedImported_of_ixVerify`). `L`
links the IxVM key to the IxVM program at the entry index `idx`.
There are computations `vA`, `vV` of the node checks such that, for the recursive system `R` of
the aggregation circuit whose children are those of the root's witness, an accepting execution of
`MultiStark::ix_aggr` (`AggregateExecution`), read off that execution's child checks
(`ChildArgsDecode` with decoder `dec`), and under the recursive-composition assumption in its
soundness form for an adversary class `Class` with error `κ`
(`ChildSoundAfter … Class (VmChildStatement …) κ`, a heuristic): for every adversary of the class
that runs after the key generation, reads both roots and makes at most `Q` queries,

```
Pr[root accepted ∧ (some IxVM child of the root carries the claim of verify_claim(dd) and
     ¬ ConsumerHolds dd ∨ some binding child and typing child fail Consumer2)]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + κ Q
```

The first term is CertiFRI's knowledge error of the root, a theorem in the random-oracle model;
`κ` is the assumed soundness error of the circuit's child check with keyed BLAKE3. -/
theorem ix_aggregation_consumer_sound_pcd {vkA vkV : ByteArray} {kA kV : Key}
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
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildStatement kA kV sysV TV idx) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx R.children (root r.1) 1 l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                (sysV.withFixedCommit default) TA TV
                (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                  (sysV.withFixedCommit default) TA TV) i
              (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) + κ Q := by
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_knowledgeSoundAfter hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro children calls R Class κ hC A adv Q hQ root hcl _
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV) :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  exact prob_consumerFails_one_le L (rootKnowledgeAfter_of_knowledgeSoundAfter (R := R) hS H) hC
    adv hQ root hcl

/-- **`ix_aggregation_consumer_sound_pcd` for the Lean-computed IxVM key**, with the IxVM link
from runnable checks (`ixvmLink_formalKey_of_checks`): the certified compilation
`buildExported groups`, the export of the IxVM entry, the key `formalKeyOfCert` computes (which
the deployed bytes `vkV` decode to), the root-message checks `rootChecksB`, and `TV` the fixed
trace of the compiled bytecode; the entry index is `FormalKey.entryIndex`. -/
theorem ix_aggregation_consumer_sound_pcd_formal {vkA vkV : ByteArray} {kA kV : Key}
    {TA : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : IxVM_A.CompiledCert id} {ex : Aiur.Execution.Export IxVM_A.F}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hb : Ix.Cert.MultiStark.FormalKey.buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM_A.source.exportExecution [IxVM_A.entry] = .ok ex)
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
        (aiurProfile kA).verifyBytesPinnedOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℝ),
        ChildSoundAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (VmChildStatement kA kV sysV TV Ix.Cert.MultiStark.FormalKey.entryIndex) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ConsumerFails kA kV Ix.Cert.MultiStark.FormalKey.entryIndex
              R.children (root r.1) 1 l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                (sysV.withFixedCommit default) TA TV
                (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                  (sysV.withFixedCommit default) TA TV) i
              (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) + κ Q := by
  obtain ⟨sysV', hsV', -⟩ := deployed_family hdecV hchkV
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysV'
  obtain ⟨-, ⟨L⟩⟩ := Ix.Cert.IxVMBridge.ixvmLink_formalKey_of_checks hb hex hk hsV hroots
  subst hTV
  exact ix_aggregation_consumer_sound_pcd hdecA hchkA hsA hdecV hchkV hsV L s₀

end Ix.Cert.Aggr.RecursionPcdIx
