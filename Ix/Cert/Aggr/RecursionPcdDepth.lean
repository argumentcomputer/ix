import Ix.Cert.Aggr.RecursionPcdIx

set_option autoImplicit false

/-! # Ix aggregation trees of any depth under the recursive-composition assumption (`Ix.Cert.Aggr.RecursionPcdDepth`)

`Ix.Cert.Aggr.RecursionPcdIx.ix_aggregation_consumer_sound_pcd` covers the IxVM children of the
root, under the soundness form of the recursive-composition assumption. A tree whose root verifies
aggregation proofs, which verify further proofs, needs the knowledge form (`ChildKnowledgeAfter`):
the statement of a node two levels down is about the witness of an aggregation proof that was
itself only verified inside a circuit, so an extractor for that inner proof is needed.

## The instance

For the two-key system of the tree (`twoKeyRecSystem` with the aggregation key `kA` and the IxVM
key `kV`):

* `Leaf := IsVmNode kA kV`: the IxVM nodes are the leaves;
* `Holds := VmChildHolds kA kV sysV TV`: CertiFRI's base-field statement of an IxVM node;
* `Witnessed := AggrWitnessed preparedA argsOf childrenOf kA kV`: an inner node is an aggregation
  node with an accepting execution of `MultiStark::ix_aggr` (source semantics of
  `MultiStark.aggregateProgram`, as in `AggregateSourceRefines`) on the public inputs of its claims
  whose child verifications are the nodes `cs` (`childrenOf calls = cs`), or a node of neither
  family, which carries no children.

The knowledge form then supplies, per adversary, an extractor (`Valid`, `children`). The facts the
IxVM bridge needs besides the statement (trace heights, two-adicity, lookup-row budget, claims,
batch policy) come from the parent's execution: `AggregateExecRefines` states that, under
`RecursionSourceSound`, every child verification of an accepting `ix_aggr` execution is an
accepting run of the tree's verifier answered from that verification's hash table (`callsOf`),
and that every IxVM child passes `batchPolicyOk`. It is `AggregateSourceRefines.verifies` and
`ChildPolicyRefines` stated for every accepting execution rather than for the witnesses extracted
from the root's log (`childPolicyRefines_of_execRefines`), which is what an adversary-dependent
extractor needs: its witnesses are executions, not necessarily the ones `R.Good` describes.

## Results

* `ix_consumer_depth_le` (root error a parameter `κ₀`, `RootKnowledgeAfter`) and
  `ix_aggregation_consumer_sound_pcd_depth` (deployed keys, `κ₀` the loose two-key bound through
  `rootKnowledge_of_treeBound`): for every adversary of the class there is an extractor such that
  Pr[root accepted ∧ `ConsumerFails` over the extractor's tree at depth ≤ d] ≤
  `κ₀ Q + ∑ k < d, κ k Q`.
* `ix_consumer_one_le`: at `d = 1` the event over `R.children` (the depth-one shape of
  `ix_aggregation_consumer_sound_pcd`) has the bound `κ₀ Q + κ 0 Q`.
* `childSound_of_childKnowledge`: the knowledge form with errors `κ` gives the soundness form with
  error `κ 0`, the hypothesis of `ix_aggregation_consumer_sound_pcd`.
* Controls: `childKnowledge_of_forall` (satisfiable at error `0` when every child of a valid
  witness is valid), `falseChild_childKnowledge` (an instance with a leaf), `ixChildKnowledge_of_closed`
  (the Ix instance at error `0` for a closed tree), and `not_childKnowledge_leafChild`
  (refutable: an accepted root whose only child is a leaf with a false statement violates the
  level-`0` clause at any error below `1`).

## The per-level extractor

The extractor of level `k` runs on the adversary composed with the extractors of the levels above
it. With standard (rewinding or non-black-box) extraction its running time and its error can grow
with `k`; this is the usual depth caveat of knowledge-based recursive composition. The theorems have
no depth restriction of their own: the cost of each level is in its error `κ k`, and the bound is
meaningful only for depths at which the assumed `κ k` are small.
-/

namespace Ix.Cert.Aggr.RecursionPcdDepth

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 Consumer2)
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.Stark (Profile System)

/-! ## Generic facts about the knowledge form -/

section Generic

variable {X : Type} {Y : X → Type} [DecidableEq X] {Node : Type}

/-- The children with every node satisfying `Leaf` made a leaf. -/
noncomputable def pruneLeaves (Leaf : Node → Prop) (children : Log Y → Node → List Node) :
    Log Y → Node → List Node := fun l n =>
  @ite _ (Leaf n) (Classical.propDecidable _) [] (children l n)

omit [DecidableEq X] in
theorem pruneLeaves_of_leaf {Leaf : Node → Prop} {children : Log Y → Node → List Node}
    {l : Log Y} {n : Node} (h : Leaf n) : pruneLeaves Leaf children l n = [] := by
  simp [pruneLeaves, h]

omit [DecidableEq X] in
theorem pruneLeaves_of_not_leaf {Leaf : Node → Prop} {children : Log Y → Node → List Node}
    {l : Log Y} {n : Node} (h : ¬ Leaf n) : pruneLeaves Leaf children l n = children l n := by
  simp [pruneLeaves, h]

omit [DecidableEq X] in
/-- A node of the pruned tree is the node at the same path of the tree. -/
theorem nodeAt_pruneLeaves {Leaf : Node → Prop} {children : Log Y → Node → List Node}
    {l : Log Y} {n₀ m : Node} {p : List ℕ}
    (h : nodeAt (pruneLeaves Leaf children) l n₀ p = some m) : nodeAt children l n₀ p = some m := by
  induction p generalizing n₀ with
  | nil => simpa [nodeAt] using h
  | cons i p ih =>
    simp only [nodeAt] at h ⊢
    by_cases hL : Leaf n₀
    · rw [pruneLeaves_of_leaf hL] at h
      simp at h
    · rw [pruneLeaves_of_not_leaf hL] at h
      split at h
      · exact ih h
      · cases h

omit [DecidableEq X] in
/-- Paths of length at most one depend only on the children of the root. -/
theorem nodeAt_congr_one {c₁ c₂ : Log Y → Node → List Node} {l : Log Y} {n : Node}
    (h : c₁ l n = c₂ l n) {p : List ℕ} (hp : p.length ≤ 1) :
    nodeAt c₁ l n p = nodeAt c₂ l n p := by
  match p, hp with
  | [], _ => rfl
  | [i], _ => simp only [nodeAt, h]
  | _ :: _ :: _, hp => simp at hp

variable [∀ x, Fintype (Y x)]

/-- **Satisfiable.** If every leaf with a valid witness holds, every inner node with a valid
witness is witnessed with its children, and every child of a valid witness is valid, the knowledge
form holds with error `0`: the extractor is the one of the log (`R.Good`, `R.children`). -/
theorem childKnowledge_of_forall [∀ x, Nonempty (Y x)] {K : Type} (setup : OracleComp Y K) (R : RecSystem Y Node)
    (Class : AdversaryClass Y K Node) (Leaf Holds : Node → Prop)
    (Witnessed : Node → List Node → Prop)
    (hleaf : ∀ l n, R.Good l n → Leaf n → Holds n)
    (hwit : ∀ l n, R.Good l n → ¬ Leaf n → Witnessed n (R.children l n))
    (hclosed : ∀ l n, R.Good l n → ∀ c ∈ R.children l n, R.Good l c) :
    ChildKnowledgeAfter setup R Class Leaf Holds Witnessed fun _ _ => 0 := by
  intro A adv Q hQ root hcl
  refine ⟨R.Good, R.children, hleaf, hwit, fun l n h => ⟨h, rfl⟩, fun k => ?_⟩
  refine (prob_eq_zero_of_outcome fun r l _ ⟨_, _, hall, p, hp, m, hm, hv⟩ => ?_).le
  have hne : p ≠ [] := by
    rintro rfl
    simp at hp
  obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
  obtain ⟨m', hm', hmem⟩ := nodeAt_snoc hm
  exact hv (hclosed l m' (hall q (by simp at hp; omega) m' hm') m hmem)

/-- **The knowledge form gives the soundness form.** With errors `κ`, and `Holds` true of every
node that is not a leaf, the soundness form holds with the error `κ 0` of the first level: a child
of a valid root witness with a false statement is a leaf at depth one whose extracted witness is
not valid. -/
theorem childSound_of_childKnowledge {K : Type} {setup : OracleComp Y K} {R : RecSystem Y Node}
    {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ}
    (hK : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ)
    (hnl : ∀ n, ¬ Leaf n → Holds n) : ChildSoundAfter setup R Class Holds (κ 0) := by
  intro A adv Q hQ root hcl
  obtain ⟨Valid, ch, hleaf, -, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine (prob_mono (fun r l ⟨hacc, hG, c, hc, hn⟩ => ⟨hacc, hG, ?_, ?_⟩) _ _).trans (hlev 0)
  · intro p hp m hm
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0
    simp only [nodeAt, Option.some.injEq] at hm
    exact hm ▸ (hgood l _ hG).1
  · rw [← (hgood l _ hG).2] at hc
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
    refine ⟨[i], rfl, c, by simp [nodeAt, hi], fun hv => hn ?_⟩
    by_cases hL : Leaf c
    · exact hleaf l c hv hL
    · exact hnl c hL

end Generic

/-! ## Controls -/

/-- The recursive system whose verifier accepts everything, whose valid witnesses are those of
`true`, and where `true` has the one child `false` and `false` has none. -/
def leafChild : RecSystem BitAns Bool where
  verifier := acceptAll Bool
  Good _ b := b = true
  children _ b := bif b then [false] else []
  calls _ _ _ := []

/-- **Satisfiable with a leaf.** For the system whose every witness is valid and whose every node
has the one child `false`, with `false` the leaf and its statement `b = false`, the knowledge form
holds at error `0`. -/
theorem falseChild_childKnowledge :
    ChildKnowledgeAfter (.pure () : OracleComp BitAns Unit) falseChild (allAdversaries Unit Bool)
      (fun b => b = false) (fun b => b = false) (fun _ cs => cs = [false]) fun _ _ => 0 :=
  childKnowledge_of_forall _ _ _ _ _ _ (fun _ _ _ h => h) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ => trivial)

/-- **Refutable.** The root `true` is accepted with a valid witness, its one child `false` is a
leaf whose statement is false, so no extractor makes `false` valid: the level-`0` event has
probability one, and the knowledge form fails at every error with `κ 0 0 < 1`. -/
theorem not_childKnowledge_leafChild {κ : ℕ → ℕ → ℝ} (hκ : κ 0 0 < 1) :
    ¬ ChildKnowledgeAfter (.pure () : OracleComp BitAns Unit) leafChild
      (allAdversaries Unit Bool) (fun b => b = false) (fun _ => False) (fun _ _ => True) κ := by
  intro h
  obtain ⟨Valid, ch, hleaf, -, hgood, hlev⟩ :=
    h Unit (fun _ => .pure ()) 0 (fun _ => trivial) (fun _ => true) trivial
  have hb := hlev 0
  rw [prob_eq_one_of_outcome] at hb
  · linarith
  · intro r l hr
    obtain ⟨rfl, rfl⟩ := hr
    have hg : leafChild.Good [] true := rfl
    refine ⟨rfl, hg, ?_, [0], rfl, false, ?_, fun hv => hleaf [] false hv rfl⟩
    · intro p hp m hm
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0
      simp only [nodeAt, Option.some.injEq] at hm
      exact hm ▸ (hgood [] true hg).1
    · simp [nodeAt, (hgood [] true hg).2, leafChild]

/-! ## The Ix instance -/

/-- **The relation of an inner node of the tree.** The node is an aggregation node with an
accepting execution of `MultiStark::ix_aggr` on the public inputs of its claims whose child
verifications are the nodes `cs`, or a node of neither family, which carries no children. -/
def AggrWitnessed (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode)
    (kA kV : Key) (n : ByteNode) (cs : List ByteNode) : Prop :=
  (IsAggrNode kA kV n ∧ ∃ (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp)
      (heap : Aiur.Heap Ix.Cert.MultiStark.Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap calls ∧ childrenOf calls = cs) ∨
    (¬ IsAggrNode kA kV n ∧ cs = [])

/-- **Source refinement of every aggregator execution.** Under source soundness of the verifier
modules (`RecursionSourceSound preparedR`), every child `c` that an accepting execution of
`MultiStark::ix_aggr` (calls `calls`, on any public inputs) verifies is accepted by the tree's
verifier `V` answered from that verification's hash table `callsOf calls c`, and, if it is an
IxVM node, passes Ix's batch policy at the IxVM key. -/
def AggregateExecRefines (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram) (kA kV : Key)
    (V : RomVerifier ByteAns ByteNode)
    (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode)
    (callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
      Log ByteAns) : Prop :=
  RecursionSourceSound preparedR →
    ∀ (args : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
      (value : Aiur.SourceValue Ix.Cert.MultiStark.Fp) (heap : Aiur.Heap Ix.Cert.MultiStark.Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp)),
      preparedA.ObsFn ixAggrEntry args value heap calls →
      ∀ c ∈ childrenOf calls,
        Outcome (V.verifyM c) (callsOf calls c) true (callsOf calls c) ∧
          (IsVmNode kA kV c → batchPolicyOk kV (proofMessagesBytes c.2.2) c.2.2 = true)

/-- `AggregateExecRefines` restricted to the witnesses `AggregateSourceRefines` extracts from the
log is `ChildPolicyRefines`. -/
theorem childPolicyRefines_of_execRefines
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram} {kA kV : Key}
    {R : RecSystem ByteAns ByteNode}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
      Log ByteAns} {b : ℕ}
    (hAgg : AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV) R argsOf childrenOf
      callsOf b)
    (hE : AggregateExecRefines preparedA preparedR kA kV R.verifier childrenOf callsOf) :
    ChildPolicyRefines preparedR kA kV R := by
  intro hRec l n hA hG c hc hV
  obtain ⟨value, heap, cs, hobs, hch, -, -⟩ := hAgg.execution l n hA hG
  rw [hch] at hc
  exact (hE hRec _ value heap cs hobs c hc).2 hV

theorem not_isAggrNode_of_isVmNode {kA kV : Key} {n : ByteNode} (h : IsVmNode kA kV n) :
    ¬ IsAggrNode kA kV n := by
  unfold IsVmNode at h
  unfold IsAggrNode
  rw [h]
  simp

/-- **The Ix instance at error `0` for a closed tree.** Under `AggregateSourceRefines`, if every
child of a valid witness is valid, the knowledge form for the IxVM leaves, their base-field
statement and the aggregator's relation holds with error `0`. -/
theorem ixChildKnowledge_of_closed {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
      Log ByteAns} {b : ℕ} {K : Type} (setup : OracleComp ByteAns K)
    (Class : AdversaryClass ByteAns K ByteNode)
    (hAgg : AggregateSourceRefines preparedA preparedR (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      argsOf childrenOf callsOf b)
    (hclosed : ∀ l n,
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildHolds kA kV sysV TV)
      (AggrWitnessed preparedA argsOf childrenOf kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall _ _ _ _ _ _ (fun l n hG hV _ => leafHolds_of_good hV hG)
    (fun l n hG _ => ?_) hclosed
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨value, heap, cs, hobs, hch, -, -⟩ := hAgg.execution l n hA hG
    exact Or.inl ⟨hA, value, heap, cs, hobs, hch.symm⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

/-! ## The consumer statement over the extractor's tree -/

/-- **The deterministic step.** For an extractor (`Valid`, `children`) whose valid IxVM nodes hold
and whose valid inner nodes are witnessed by the aggregator's relation: if every node at depth at
most `d` of the extractor's tree, with IxVM nodes made leaves, is valid, that tree has the consumer
statement at depth at most `d`. Each node below the root is a child of a valid inner node, hence of
an accepting `ix_aggr` execution, whose child verification gives the bridge's facts
(`AggregateExecRefines`). -/
theorem not_consumerFails_of_valid {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
      Log ByteAns}
    (L : IxVMLink kV sysV TV idx) (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk)
    (hE : AggregateExecRefines preparedA preparedR kA kV
      (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) childrenOf callsOf)
    (hRec : RecursionSourceSound preparedR)
    {Valid : Log ByteAns → ByteNode → Prop} {children : Log ByteAns → ByteNode → List ByteNode}
    (hleaf : ∀ l n, Valid l n → IsVmNode kA kV n → VmChildHolds kA kV sysV TV n)
    (hwit : ∀ l n, Valid l n → ¬ IsVmNode kA kV n →
      AggrWitnessed preparedA argsOf childrenOf kA kV n (children l n))
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p : List ℕ, p.length ≤ d → ∀ m,
      nodeAt (pruneLeaves (IsVmNode kA kV) children) l n₀ p = some m → Valid l m) :
    ¬ ConsumerFails kA kV idx (pruneLeaves (IsVmNode kA kV) children) n₀ d l := by
  have facts : ∀ (p : List ℕ) (n : ByteNode) (dd : Digest8), p ≠ [] → p.length ≤ d →
      nodeAt (pruneLeaves (IsVmNode kA kV) children) l n₀ p = some n → IsVmNode kA kV n →
      ClaimsFor idx dd n.2.1 →
      LeafFacts kV sysV TV idx dd (pinnedBatchOf n.2.2).batch.preamble := by
    intro p n dd hne hp hn hV hcl
    obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
    have hq : q.length ≤ d := by simp at hp; omega
    obtain ⟨m, hm, hmem⟩ := nodeAt_snoc hn
    have hVm := hall q hq m hm
    have hLm : ¬ IsVmNode kA kV m := fun h => by
      rw [pruneLeaves_of_leaf h] at hmem
      cases hmem
    rw [pruneLeaves_of_not_leaf hLm] at hmem
    rcases hwit l m hVm hLm with ⟨-, value, heap, cs, hobs, hch⟩ | ⟨-, hnil⟩
    · rw [← hch] at hmem
      obtain ⟨hout, hpol⟩ := hE hRec _ value heap cs hobs n hmem
      obtain ⟨hfam, hacc⟩ := vm_accepted hV hout
      exact leafFacts_of_accepted hsV hrootV hdecK hfixed hfam hacc (hpol hV) hcl
        (hleaf l n (hall _ hp n hn) hV hV)
    · rw [hnil] at hmem
      cases hmem
  rintro (⟨p, n, dd, hne, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hneB, hpB, hnB, hVB, hclB, hneA, hpA, hnA, hVA, hclA, hnot⟩)
  · exact hnot (consumerHolds_of_leafFacts L (facts p n dd hne hp hn hV hcl))
  · exact hnot (consumer2_of_leafFacts L (facts pB nB dB hneB hpB hnB hVB hclB)
      (facts pA nA dA hneA hpA hnA hVA hclA))

/-- **Any depth, root error a parameter.** Let `R` be the tree's recursive system (any children
and hash tables), `κ₀` the root's knowledge error (`RootKnowledgeAfter`), and assume the
recursive-composition assumption in its knowledge form for the IxVM leaves, their base-field
statement and the aggregator's relation, with errors `κ k` (`ChildKnowledgeAfter`, a heuristic),
`AggregateExecRefines` and `RecursionSourceSound`. For every adversary of the class with at most
`Q` queries and every depth `d`, there is an extractor (`Valid`, `children`) whose valid inner
nodes are witnessed by `ix_aggr` executions carrying their children, which agrees with `R` on the
valid non-IxVM nodes of the log, and under which IxVM nodes are leaves, such that

```
Pr[root accepted ∧ ConsumerFails kA kV idx children root d] ≤ κ₀ Q + ∑ k < d, κ k Q
```

The consumer event is over the extractor's `children`, not over `R.children`: below the root's
children, the tree is the one the adversary-dependent extractor returns (`ix_consumer_one_le` is
the depth-one event over `R.children`). The extractor of level `k` runs on the adversary composed
with those of the levels above it, and its cost and error can grow with `k`; the theorem has no
depth restriction, and that cost is in `κ k`. -/
theorem ix_consumer_depth_le {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
      Log ByteAns}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idx) (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk)
    (hE : AggregateExecRefines preparedA preparedR kA kV
      (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) childrenOf callsOf)
    (hRec : RecursionSourceSound preparedR)
    (h₀ : RootKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR) κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) (VmChildHolds kA kV sysV TV)
      (AggrWitnessed preparedA argsOf childrenOf kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) (d : ℕ) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        AggrWitnessed preparedA argsOf childrenOf kA kV n (children l n)) ∧
      (∀ l n, (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR
        callsR).Good l n → ¬ IsVmNode kA kV n → children l n = childrenR l n) ∧
      (∀ l n, IsVmNode kA kV n → children l n = []) ∧
      prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx children (root r.1) d l)
        (experiment (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
          (afterSetup setup adv) root) [] ≤
        κ₀ Q + ∑ k : Fin d, κ k Q := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR
    with hR
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l _ ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact not_consumerFails_of_valid L hsV hrootV hdecK hfixed hE hRec hleaf hwit
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) hF
  · exact Or.inl ⟨hacc, hG⟩

/-- `ConsumerFails` at depth one depends only on the children of the root. -/
theorem consumerFails_one_congr {kA kV : Key} {idx : ℕ}
    {c₁ c₂ : Log ByteAns → ByteNode → List ByteNode} {l : Log ByteAns} {n₀ : ByteNode}
    (h : c₁ l n₀ = c₂ l n₀) (hF : ConsumerFails kA kV idx c₁ n₀ 1 l) :
    ConsumerFails kA kV idx c₂ n₀ 1 l := by
  rcases hF with ⟨p, n, dd, hne, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hneB, hpB, hnB, hVB, hclB, hneA, hpA, hnA, hVA, hclA, hnot⟩
  · exact Or.inl ⟨p, n, dd, hne, hp, (nodeAt_congr_one h hp).symm.trans hn, hV, hcl, hnot⟩
  · exact Or.inr ⟨pB, pA, nB, nA, dB, dA, hneB, hpB, (nodeAt_congr_one h hpB).symm.trans hnB,
      hVB, hclB, hneA, hpA, (nodeAt_congr_one h hpA).symm.trans hnA, hVA, hclA, hnot⟩

/-- **Depth one under the knowledge form.** With the hypotheses of `ix_consumer_depth_le` and
IxVM nodes of `R` carrying no children (`AggregateSourceRefines.leaf`), the event of
`ix_aggregation_consumer_sound_pcd`, over `R.children`, has probability at most
`κ₀ Q + κ 0 Q`: on a valid root the extractor's children of the root are `R`'s. -/
theorem ix_consumer_one_le {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {preparedR : Aiur.Modules.Prepared MultiStark.recursionProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {callsOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) → ByteNode →
      Log ByteAns}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idx) (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk)
    (hE : AggregateExecRefines preparedA preparedR kA kV
      (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) childrenOf callsOf)
    (hRec : RecursionSourceSound preparedR)
    (hleafR : ∀ l n, ¬ IsAggrNode kA kV n → childrenR l n = [])
    (h₀ : RootKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR) κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) (VmChildHolds kA kV sysV TV)
      (AggrWitnessed preparedA argsOf childrenOf kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) :
    prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx childrenR (root r.1) 1 l)
      (experiment (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
        (afterSetup setup adv) root) [] ≤ κ₀ Q + κ 0 Q := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR
    with hR
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ 0 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = 0 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l _ ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (hlev 0))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hG).1
      (d := 1) fun k hk hk' => by
        obtain rfl : k = 0 := by omega
        exact hno ⟨hacc, hG, hk'⟩
    have hroot : childrenR l (root r.1) = pruneLeaves (IsVmNode kA kV) ch l (root r.1) := by
      by_cases hL : IsVmNode kA kV (root r.1)
      · rw [pruneLeaves_of_leaf hL, hleafR l _ (not_isAggrNode_of_isVmNode hL)]
      · rw [pruneLeaves_of_not_leaf hL]
        exact (hgood l _ hG).2.symm
    exact not_consumerFails_of_valid L hsV hrootV hdecK hfixed hE hRec hleaf hwit
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) (consumerFails_one_congr hroot hF)
  · exact Or.inl ⟨hacc, hG⟩

/-- **Soundness of Ix aggregation for the IxVM consumer statement, trees of any depth, under the
recursive-composition assumption in its knowledge form.**

`vkA`, `vkV` are the deployed aggregation and IxVM key bytes with fixed traces `TA`, `TV`, pinned
systems `sysA`, `sysV`, the checks of `ix_aggregation_consumer_sound`, and the IxVM link `L`.
There are computations `vA`, `vV` of the node checks such that, for the recursive system `R` of
the tree (any children and hash tables), under `AggregateExecRefines` (every child verification of
an accepting `ix_aggr` execution is an accepting run of the tree's verifier answered from its hash
table, and IxVM children pass Ix's batch policy, under source soundness of the verifier modules),
`RecursionSourceSound` and the recursive-composition assumption in its knowledge form for an
adversary class `Class` with errors `κ k` (`ChildKnowledgeAfter … Class (IsVmNode kA kV)
(VmChildHolds …) (AggrWitnessed …) κ`, a heuristic): for every adversary of the class that runs
after the key generation, reads both roots and makes at most `Q` queries, and every depth `d`,
there is an extractor (`Valid`, `children`) whose valid inner nodes are witnessed by `ix_aggr`
executions carrying their children, agreeing with `R` on valid non-IxVM nodes and with the IxVM
nodes as leaves, such that

```
Pr[root accepted ∧ ConsumerFails kA kV idx children root d]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + ∑ k < d, κ k Q
```

The consumer event is over the extractor's `children`. The first term is CertiFRI's knowledge
error of the root (the non-tight keyed two-key bound, through `rootKnowledge_of_treeBound`); any
other root error enters through `ix_consumer_depth_le`. The extractor of level `k` runs on the
adversary composed with the extractors of the levels above it, so its cost and error can grow with
`k`; the theorem has no depth restriction, and that cost is in `κ k`. -/
theorem ix_aggregation_consumer_sound_pcd_depth {vkA vkV : ByteArray} {kA kV : Key}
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
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        AggregateExecRefines preparedA preparedR kA kV R.verifier childrenOf callsOf →
        RecursionSourceSound preparedR →
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildHolds kA kV sysV TV)
          (AggrWitnessed preparedA argsOf childrenOf kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root → ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessed preparedA argsOf childrenOf kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (∑ i, twoKeyErr (aiurProfile kA) (aiurProfile kV) (sysA.withFixedCommit default)
                  (sysV.withFixedCommit default) TA TV
                  (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
                    (sysV.withFixedCommit default) TA TV) i
                (NS + ((NS + (Q + R.verifier.queries)) + R.verifier.queries))) +
                ∑ k : Fin d, κ k Q := by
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
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_tree_not_good_le hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA preparedR argsOf childrenOf callsOf children calls R hE hRec Class κ hK
    A adv Q hQ root hcl d _
  have h₀ := rootKnowledge_of_treeBound (κ₀ := fun Q => ∑ i, twoKeyErr (aiurProfile kA)
      (aiurProfile kV) (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
      (vmKeyedErr (aiurProfile kV) (sysA.withFixedCommit default)
        (sysV.withFixedCommit default) TA TV) i
      ((fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries starkModel (sysV.withFixedCommit default) TV) +
        (((fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries starkModel (sysV.withFixedCommit default) TV) +
          (Q + R.verifier.queries)) + R.verifier.queries)))
    (fun calls' hCV' hH' A' adv' Q' hQ' root' => by
      have := H (fun _ _ => []) calls' 0 hCV' (fun _ => 0) hH' A' adv' Q' hQ' root' 0
      refine this.trans (le_of_eq ?_)
      rw [show (nodeBound 0 0 : ℝ) = 1 by simp [nodeBound], one_mul, add_zero]
      rfl) children calls
  exact ix_consumer_depth_le L hsV hrootV hdecK hfixed hE hRec h₀ hK adv hQ root hcl d

end Ix.Cert.Aggr.RecursionPcdDepth
