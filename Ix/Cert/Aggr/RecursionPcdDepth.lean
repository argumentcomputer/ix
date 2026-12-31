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
* `Holds := VmChildStatement kA kV sysV TV idx`: for every claim `verify_claim(d)` an IxVM node
  carries, the facts `LeafFacts` its consumer reads (the base-field statement, Ix's message policy
  and row bound, trace heights, two-adicity, the lookup-row budget, the claim);
* `Witnessed := AggrWitnessed preparedA argsOf childrenOf kA kV`: an inner node is an aggregation
  node with an accepting execution of `MultiStark::ix_aggr` (source semantics of
  `MultiStark.aggregateProgram`) on the public inputs of its claims whose child checks determine
  the nodes `cs` (`childrenOf calls = cs`), or a node of neither family, which carries no children.
  With `ChildArgsDecode`, `childrenOf` reads the byte strings the child checks consume.

The knowledge form then supplies, per adversary, an extractor (`Valid`, `children`). A valid IxVM
leaf has `VmChildStatement`, which gives its consumer statement directly; no verifier other than
the circuit's own child check enters.

## Results

* `ix_consumer_depth_le` (root error a parameter `κ₀`, `RootKnowledgeAfter`) and
  `ix_aggregation_consumer_sound_pcd_depth` (deployed keys, `κ₀` the loose two-key bound through
  `rootKnowledgeAfter_of_knowledgeSoundAfter`): for every adversary of the class there is an
  extractor such that Pr[root accepted ∧ `ConsumerFails` over the extractor's tree at depth ≤ d] ≤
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
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 Digest16 Consumer2)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Stark (Profile System)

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
private theorem nodeAt_congr_one {c₁ c₂ : Log Y → Node → List Node} {l : Log Y} {n : Node}
    (h : c₁ l n = c₂ l n) {p : List ℕ} (hp : p.length ≤ 1) :
    nodeAt c₁ l n p = nodeAt c₂ l n p := by
  match p, hp with
  | [], _ => rfl
  | [i], _ => simp only [nodeAt, h]
  | _ :: _ :: _, hp => simp at hp

variable [∀ x, Fintype (Y x)]

/-- **Satisfiable.** If every accepted leaf with a valid witness holds, every accepted inner node
with a valid witness is witnessed with its children, and every child of an accepted valid witness
is accepted and valid, the knowledge form holds with error `0`: the extractor is acceptance
combined with the log's validity (`Accepts ∧ R.Good`, `R.children`). -/
theorem childKnowledge_of_forall [∀ x, Nonempty (Y x)] {K : Type} (setup : OracleComp Y K)
    (R : RecSystem Y Node) (Class : AdversaryClass Y K Node) (Leaf Holds : Node → Prop)
    (Witnessed : Node → List Node → Prop)
    (hleaf : ∀ l n, Accepts R.verifier l n → R.Good l n → Leaf n → Holds n)
    (hwit : ∀ l n, Accepts R.verifier l n → R.Good l n → ¬ Leaf n → Witnessed n (R.children l n))
    (hclosed : ∀ l n, Accepts R.verifier l n → R.Good l n → ∀ c ∈ R.children l n,
      Accepts R.verifier l c ∧ R.Good l c) :
    ChildKnowledgeAfter setup R Class Leaf Holds Witnessed fun _ _ => 0 := by
  intro A adv Q hQ root hcl
  refine ⟨fun l n => Accepts R.verifier l n ∧ R.Good l n, R.children,
    fun l n ⟨hA, hG⟩ hL => hleaf l n hA hG hL,
    fun l n ⟨hA, hG⟩ hL => hwit l n hA hG hL,
    fun l n hA hG => ⟨⟨hA, hG⟩, rfl⟩, fun k => ?_⟩
  refine (prob_eq_zero_of_outcome fun r l _ ⟨_, _, hall, p, hp, m, hm, hv⟩ => ?_).le
  have hne : p ≠ [] := by
    rintro rfl
    simp at hp
  obtain ⟨q, i, rfl⟩ := exists_snoc_of_ne_nil hne
  obtain ⟨m', hm', hmem⟩ := nodeAt_snoc hm
  have ⟨hAm', hGm'⟩ := hall q (by simp at hp; omega) m' hm'
  exact hv (hclosed l m' hAm' hGm' m hmem)

/-- **The knowledge form gives the soundness form.** With errors `κ`, and `Holds` true of every
node that is not a leaf, the soundness form holds with the error `κ 0` of the first level: a child
of a valid root witness with a false statement is a leaf at depth one whose extracted witness is
not valid. -/
theorem childSound_of_childKnowledge [∀ x, Nonempty (Y x)] {K : Type} {setup : OracleComp Y K}
    {R : RecSystem Y Node} {Class : AdversaryClass Y K Node} {Leaf Holds : Node → Prop}
    {Witnessed : Node → List Node → Prop} {κ : ℕ → ℕ → ℝ}
    (hK : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ)
    (hnl : ∀ n, ¬ Leaf n → Holds n) : ChildSoundAfter setup R Class Holds (κ 0) := by
  intro A adv Q hQ root hcl
  obtain ⟨Valid, ch, hleaf, -, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine (prob_mono_of_outcome
    (E' := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ 0 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = 0 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧ ¬ Valid l m)
    fun r l hr ⟨hacc, hG, c, hc, hn⟩ => by
      have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
      refine ⟨hacc, hG, ?_, ?_⟩
      · intro p hp m hm
        have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp0
        simp only [nodeAt, Option.some.injEq] at hm
        exact hm ▸ (hgood l _ hAcc hG).1
      · rw [← (hgood l _ hAcc hG).2] at hc
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hc
        refine ⟨[i], rfl, c, by simp [nodeAt, hi], fun hv => hn ?_⟩
        by_cases hL : Leaf c
        · exact hleaf l c hv hL
        · exact hnl c hL).trans (hlev 0)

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
  childKnowledge_of_forall _ _ _ _ _ _ (fun _ _ _ _ h => h) (fun _ _ _ _ _ => rfl)
    (fun l _ _ _ _ _ => ⟨⟨l.toFun fun _ => false, fun _ _ h => Log.toFun_of_dlookup _ h, rfl⟩,
      trivial⟩)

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
    have hAcc : Accepts leafChild.verifier [] true :=
      ⟨fun _ => false, fun _ _ hl => by simp at hl, rfl⟩
    have hg : leafChild.Good [] true := rfl
    refine ⟨rfl, hg, ?_, [0], rfl, false, ?_, fun hv => hleaf [] false hv rfl⟩
    · intro p hp m hm
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0
      simp only [nodeAt, Option.some.injEq] at hm
      exact hm ▸ (hgood [] true hAcc hg).1
    · simp [nodeAt, (hgood [] true hAcc hg).2, leafChild]

/-- **The assumption proper is refutable.** The same system refutes `ChildExtractionAfter` at
every error with `κ 0 0 < 1`: the child `false` of the accepted root has no valid extracted
witness (`Good [] false` is `false = true`), so the restricted leaf clause still applies to it,
and its statement is false. Restricting the leaf and inner-node clauses to nodes the acceptance
clause does not reach removes the claims about accepted nodes and keeps the claim about
children. -/
theorem not_childExtraction_leafChild {κ : ℕ → ℕ → ℝ} (hκ : κ 0 0 < 1) :
    ¬ ChildExtractionAfter (.pure () : OracleComp BitAns Unit) leafChild
      (allAdversaries Unit Bool) (fun b => b = false) (fun _ => False) (fun _ _ => True) κ := by
  intro h
  obtain ⟨Valid, ch, hleaf, -, hgood, hlev⟩ :=
    h Unit (fun _ => .pure ()) 0 (fun _ => trivial) (fun _ => true) trivial
  have hb := hlev 0
  rw [prob_eq_one_of_outcome] at hb
  · linarith
  · intro r l hr
    obtain ⟨rfl, rfl⟩ := hr
    have hAcc : Accepts leafChild.verifier [] true :=
      ⟨fun _ => false, fun _ _ hl => by simp at hl, rfl⟩
    have hg : leafChild.Good [] true := rfl
    have hbad : ¬ (Accepts leafChild.verifier [] false ∧ leafChild.Good [] false) := fun hAG => by
      have h2 : false = true := hAG.2
      cases h2
    refine ⟨rfl, hg, ?_, [0], rfl, false, ?_, fun hv => hleaf [] false hv hbad rfl⟩
    · intro p hp m hm
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0
      simp only [nodeAt, Option.some.injEq] at hm
      exact hm ▸ (hgood [] true hAcc hg).1
    · simp [nodeAt, (hgood [] true hAcc hg).2, leafChild]

/-! ## The Ix instance -/

/-- **The relation of an inner node of the tree.** The node is an aggregation node with an
accepting execution of `MultiStark::ix_aggr` on the public inputs of its claims whose child
checks determine the nodes `cs` (`childrenOf calls = cs`; with `ChildArgsDecode` these are the
byte strings the child checks consume), or a node of neither family, which carries no
children. -/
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

theorem not_isAggrNode_of_isVmNode {kA kV : Key} {n : ByteNode} (h : IsVmNode kA kV n) :
    ¬ IsAggrNode kA kV n := by
  unfold IsVmNode at h
  unfold IsAggrNode
  rw [h]
  simp

/-- **The Ix instance at error `0` for a closed tree (acceptance-bound).** Under
`AggregateExecution`, if every accepted valid IxVM witness has `VmChildStatement` and every child
of an accepted valid witness is accepted and valid, the knowledge form for the IxVM leaves,
`VmChildStatement` and the aggregator's relation holds with error `0`. -/
theorem ixChildKnowledge_of_closed {PA : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hAgg : AggregateExecution preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      argsOf childrenOf)
    (hstmt : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsVmNode kA kV n → VmChildStatement kA kV sysV TV idx n)
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c ∧
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessed preparedA argsOf childrenOf kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall _ _ _ _ _ _ hstmt (fun l n hAcc hG _ => ?_) hclosed
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨value, heap, cs, hobs, hch⟩ := hAgg.execution l n hA hAcc hG
    exact Or.inl ⟨hA, value, heap, cs, hobs, hch.symm⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

/-- **The closed-tree instance with the batch policy proved (IX-2).**
On a deployed IxVM key (`hdecV`, `hchkV`, `hsV`), the tree's verifier checks Ix's batch policy in
its gate (`batchPolicyOk_of_twoKey_accepts`), so an accepted IxVM node with a valid extracted
witness satisfies `VmChildStatement` without an external policy hypothesis. -/
theorem ixChildKnowledge_of_accepted {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAgg : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ¬ IsVmNode kA kV n →
        AggrWitnessed preparedA argsOf childrenOf kA kV n (children l n))
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ∀ c ∈ children l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c ∧
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessed preparedA argsOf childrenOf kA kV) fun _ _ => 0 :=
  childKnowledge_of_forall setup _ Class _ _ _
    (fun _ _ hAcc hG _ => vmChildStatement_of_accepted_good hdecV hchkV hsV hAcc hG) hAgg hclosed

/-! ## The deterministic part of the Ix instance

`Recursion.AcceptedSound` for the tree: what the knowledge form says of the nodes its acceptance
clause reaches. Its leaf half is a theorem on a deployed IxVM key; its inner-node half is the
hypothesis `hwit`, a statement about the aggregation circuit and the map `children` in which no
probability and no extractor occur. -/

/-- **The deterministic part of the Ix instance, from its inner-node half (IX-2).** On a deployed
IxVM key (`hdecV`, `hchkV`, `hsV`), every IxVM node the tree's verifier accepts with a valid
extracted witness has `VmChildStatement` (`vmChildStatement_of_accepted_good`: nothing assumed).
So `AcceptedSound` of the tree, for any inner-node relation `Witnessed`, follows from its
inner-node half alone: every accepted node outside the IxVM family with a valid extracted witness
is `Witnessed` with the system's children. -/
theorem ix_acceptedSound {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {Witnessed : ByteNode → List ByteNode → Prop}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hwit : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ¬ IsVmNode kA kV n → Witnessed n (children l n)) :
    AcceptedSound
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx) Witnessed :=
  ⟨fun _ _ hAcc hG _ => vmChildStatement_of_accepted_good hdecV hchkV hsV hAcc hG, hwit⟩

/-- **The Ix instance of the knowledge form from the assumption proper (IX-2).** On a deployed
IxVM key, the hypothesis `ChildKnowledgeAfter` of the depth theorems follows from
`ChildExtractionAfter` (which says nothing of accepted nodes and is satisfiable at error `1`
with no premise) and the inner-node half `hwit` of the deterministic part, at the same errors.
The leaf half is proved. -/
theorem ixChildKnowledge_of_extraction {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {Witnessed : ByteNode → List ByteNode → Prop}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ : ℕ → ℕ → ℝ}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hwit : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ¬ IsVmNode kA kV n → Witnessed n (children l n))
    (hE : ChildExtractionAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx) Witnessed κ) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx) Witnessed κ :=
  childKnowledge_of_extraction hE (ix_acceptedSound hdecV hchkV hsV hwit)

/-- **The Ix instance is consistent without a closed tree (IX-2).** On a deployed IxVM key, the
hypothesis `ChildKnowledgeAfter` of the depth theorems holds at error `1`, for every class of
adversaries and every `children`, as soon as the inner-node half `hwit` of the deterministic part
holds. Unlike `ixChildKnowledge_of_closed` and `ixChildKnowledge_of_accepted`, nothing is asked of
the children of a valid witness (no `hclosed`) and nothing of the batch policy (no `hpol`). -/
theorem ixChildKnowledge_one {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {Witnessed : ByteNode → List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hwit : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → ¬ IsVmNode kA kV n → Witnessed n (children l n)) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx) Witnessed fun _ _ => 1 :=
  childKnowledge_one_of_acceptedSound setup _ Class (ix_acceptedSound hdecV hchkV hsV hwit)

/-! ## The consumer statement over the extractor's tree -/

/-- **The deterministic step.** For an extractor (`Valid`, `children`) whose valid IxVM nodes have
`VmChildStatement`: if every node at depth at most `d` of the extractor's tree, with IxVM nodes
made leaves, is valid, that tree has the consumer statement at depth at most `d`. -/
theorem not_consumerFails_of_valid {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink kV sysV TV idx)
    {Valid : Log ByteAns → ByteNode → Prop} {children : Log ByteAns → ByteNode → List ByteNode}
    (hleaf : ∀ l n, Valid l n → IsVmNode kA kV n → VmChildStatement kA kV sysV TV idx n)
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p : List ℕ, p.length ≤ d → ∀ m,
      nodeAt (pruneLeaves (IsVmNode kA kV) children) l n₀ p = some m → Valid l m) :
    ¬ ConsumerFails kA kV idx (pruneLeaves (IsVmNode kA kV) children) n₀ d l := by
  have facts : ∀ (p : List ℕ) (n : ByteNode) (dd : Digest16), p.length ≤ d →
      nodeAt (pruneLeaves (IsVmNode kA kV) children) l n₀ p = some n → IsVmNode kA kV n →
      ClaimsFor idx dd n.2.1 →
      LeafFacts kV sysV TV idx dd (pinnedBatchOf n.2.2).batch.preamble :=
    fun p n dd hp hn hV hcl => hleaf l n (hall p hp n hn) hV hV dd hcl
  rintro (⟨p, n, dd, -, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, -, hpB, hnB, hVB, hclB, -, hpA, hnA, hVA, hclA, hnot⟩)
  · exact hnot (consumerHolds_of_leafFacts L (facts p n dd hp hn hV hcl))
  · exact hnot (consumer2_of_leafFacts L (facts pB nB dB hpB hnB hVB hclB)
      (facts pA nA dA hpA hnA hVA hclA))

/-- **Any depth, root error a parameter.** Let `R` be the tree's recursive system (any children
and hash tables), `κ₀` the root's knowledge error (`RootKnowledgeAfter`), and assume the
recursive-composition assumption in its knowledge form for the IxVM leaves, `VmChildStatement`
and the aggregator's relation, with errors `κ k` (`ChildKnowledgeAfter`, a heuristic). For every
adversary of the class with at most `Q` queries and every depth `d`, there is an extractor
(`Valid`, `children`) whose valid inner nodes are witnessed by `ix_aggr` executions carrying their
children, which agrees with `R` on the valid non-IxVM nodes of the log, and under which IxVM nodes
are leaves, such that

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
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idx)
    (h₀ : RootKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR) κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessed preparedA argsOf childrenOf kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) (d : ℕ) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        AggrWitnessed preparedA argsOf childrenOf kA kV n (children l n)) ∧
      (∀ l n, Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
        (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR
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
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact not_consumerFails_of_valid L hleaf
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
IxVM nodes of `R` carrying no children (`AggregateExecution.leaf`), the event of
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
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idx)
    (hleafR : ∀ l n, ¬ IsAggrNode kA kV n → childrenR l n = [])
    (h₀ : RootKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR) κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessed preparedA argsOf childrenOf kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) :
    prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx childrenR (root r.1) 1 l)
      (experiment (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
        (afterSetup setup adv) root) [] ≤ κ₀ Q + κ 0 Q := by
  set R := twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV childrenR callsR
    with hR
  obtain ⟨Valid, ch, hleaf, -, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ 0 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = 0 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (hlev 0))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := 1) fun k hk hk' => by
        obtain rfl : k = 0 := by omega
        exact hno ⟨hacc, hG, hk'⟩
    have hroot : childrenR l (root r.1) = pruneLeaves (IsVmNode kA kV) ch l (root r.1) := by
      by_cases hL : IsVmNode kA kV (root r.1)
      · rw [pruneLeaves_of_leaf hL, hleafR l _ (not_isAggrNode_of_isVmNode hL)]
      · rw [pruneLeaves_of_not_leaf hL]
        exact (hgood l _ hAcc hG).2.symm
    exact not_consumerFails_of_valid L hleaf
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) (consumerFails_one_congr hroot hF)
  · exact Or.inl ⟨hacc, hG⟩

/-- **Soundness of Ix aggregation for the IxVM consumer statement, trees of any depth, under the
recursive-composition assumption in its knowledge form.**

`vkA`, `vkV` are the deployed aggregation and IxVM key bytes with fixed traces `TA`, `TV`, pinned
systems `sysA`, `sysV`, the key checks of `ix_aggregation_consumer_sound_pcd`, and the IxVM
link `L`.
There are computations `vA`, `vV` of the node checks such that, for the recursive system `R` of
the tree (any children and hash tables), with the children an `ix_aggr` execution determines read
off its child checks (`ChildArgsDecode` with decoder `dec`), and under the recursive-composition
assumption in its knowledge form for an adversary class `Class` with errors `κ k`
(`ChildKnowledgeAfter … Class (IsVmNode kA kV) (VmChildStatement …) (AggrWitnessed …) κ`, a
heuristic): for every adversary of the class that runs after the key generation, reads both roots
and makes at most `Q` queries, and every depth `d`, there is an extractor (`Valid`, `children`)
whose valid inner nodes are witnessed by `ix_aggr` executions carrying their children, agreeing
with `R` on valid non-IxVM nodes and with the IxVM nodes as leaves, such that

```
Pr[root accepted ∧ ConsumerFails kA kV idx children root d]
  ≤ ∑ i, twoKeyErr i (NS + ((NS + (Q + N)) + N)) + ∑ k < d, κ k Q
```

The consumer event is over the extractor's `children`. The first term is CertiFRI's knowledge
error of the root (the non-tight keyed two-key bound, through
`rootKnowledgeAfter_of_knowledgeSoundAfter`); any other root error enters through `ix_consumer_depth_le`. The extractor of level `k` runs on the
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
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
        (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
          List ByteNode)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n →
              ch l n = R.children l n) ∧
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
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_knowledgeSoundAfter hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf childrenOf children calls R Class κ hK A adv Q hQ root hcl d _
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV) :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  exact ix_consumer_depth_le L (rootKnowledgeAfter_of_knowledgeSoundAfter (R := R) hS H) hK adv hQ
    root hcl d

/-! ## The entry-claim check (IX-2, the inner-node half)

After the batch policy is in the verifier's gate, the knowledge form of the tree still implies,
of *every* aggregation-family node the verifier accepts with a valid extracted witness, that it is
witnessed by an `ix_aggr` execution: also of a node whose proof carries no `ix_aggr` entry claim,
for which there is no such execution to exhibit. The deployed pipeline accepts no such node: the
verifier of a root is run on a statement that is the single entry claim
(`entryClaimOk_of_accepted`), and the aggregation circuit asserts the entry claim of every
recursive child. `twoKeyEntryRecSystem` is the tree's system whose verifier makes that check too
(`RecSystem.gate`), so that its knowledge form speaks only of nodes that carry an entry claim:

* `twoKeyEntry_childKnowledge`: the knowledge form of `twoKeyRecSystem` gives that of
  `twoKeyEntryRecSystem` at the same errors, so a theorem stated with the latter assumes less;
* `ix_entry_acceptedSound`: its deterministic part follows from the inner-node relation of
  accepted aggregation nodes *that carry an entry claim*, the leaf half being proved;
* `ix_consumer_depth_le_of`, `ix_entry_aggregation_consumer_sound_pcd_depth`: the depth theorem
  for it, with the root error of `ix_aggregation_consumer_sound_pcd_depth`. -/

/-- **The entry-claim check.** The node's decoded proof carries exactly one claim, on the function
channel (`1`), at the entry index `idx`, followed by sixteen words (the two eight-word digests of
an `ix_aggr` claim). -/
def entryClaimOk (idx : ℕ) (n : ByteNode) : Bool :=
  match Ix.Cert.IxVMBridge.batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble with
  | [tag :: i :: ws] => tag == 1 && i == (idx : Ix.Cert.MultiStark.Fp) && ws.length == 16
  | _ => false

/-- **A proof the pinned byte-level verifier accepts on entry-claim bytes passes the entry-claim
check.** The verifier compares the claims of the proof with the claims bytes it is given
(`carriesStatement`), so when those bytes are the single claim `1 :: idx :: ws` with sixteen words
`ws`, the proof carries that claim. The deployed verifier of an aggregation root is run on such
bytes, built from the pinned entry index. -/
theorem entryClaimOk_of_accepted {P : Profile} {G : DomainSep.KeyedInput → Digest}
    {n : ByteNode} {msgs : ByteArray} {idx : ℕ} {c : Array Goldilocks}
    {ws : List Ix.Cert.MultiStark.Fp}
    (hacc : P.verifyBytesPinnedOf G n.1 n.2.1 msgs n.2.2 = true)
    (hc : Cryptix.CertiFRI.P3.Wire.decodeClaims n.2.1 = some #[c])
    (hw : c.toList.map Ix.Cert.MultiStark.baseToFp =
      (1 : Ix.Cert.MultiStark.Fp) :: (idx : Ix.Cert.MultiStark.Fp) :: ws)
    (hlen : ws.length = 16) : entryClaimOk idx n = true := by
  obtain ⟨-, -, _, _, expected, _, pb, -, -, -, hc', -, hb, -, -, hcl, -, -⟩ :=
    Cryptix.CertiFRI.Stark.Profile.verifyBytesPinnedOf_accepts hacc
  have hpb : pinnedBatchOf n.2.2 = pb := by simp [pinnedBatchOf, hb]
  cases hc.symm.trans hc'
  simp [entryClaimOk, hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hcl, hw, hlen]

/-- **Negative control.** A node whose proof carries no claim fails the entry-claim check. -/
theorem entryClaimOk_eq_false_of_no_claim {idx : ℕ} {n : ByteNode}
    (h : Ix.Cert.IxVMBridge.batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble = []) :
    entryClaimOk idx n = false := by
  simp [entryClaimOk, h]

/-- The check `twoKeyEntryRecSystem` adds: a node of the aggregation family passes the entry-claim
check at the aggregation entry index `idxA`. A node of the IxVM family is not constrained: its
statement `VmChildStatement` is already conditional on the claim it carries. -/
noncomputable def aggrEntryGate (kA kV : Key) (idxA : ℕ) (n : ByteNode) : Bool :=
  @decide (IsAggrNode kA kV n → entryClaimOk idxA n = true) (Classical.propDecidable _)

/-- What `aggrEntryGate` checks. -/
theorem aggrEntryGate_eq_true_iff {kA kV : Key} {idxA : ℕ} {n : ByteNode} :
    aggrEntryGate kA kV idxA n = true ↔ (IsAggrNode kA kV n → entryClaimOk idxA n = true) := by
  unfold aggrEntryGate
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
    @decide_eq_true _ (Classical.propDecidable _)⟩

/-- **The tree's system with the entry-claim check**: `twoKeyRecSystem` whose verifier also
rejects a node of the aggregation family that carries no `ix_aggr` entry claim at index `idxA`. -/
noncomputable def twoKeyEntryRecSystem (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode :=
  (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV children calls).gate (aggrEntryGate kA kV idxA)

/-- **What the entry-gated verifier accepts**: the nodes `twoKeyVerifier` accepts whose
aggregation-family members carry the entry claim. -/
theorem accepts_twoKeyEntry_iff {PA PV : Profile} {kA kV : Key} {msgsOf : ByteArray → ByteArray}
    {idxA : ℕ} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {l : Log ByteAns} {n : ByteNode} :
    Accepts (twoKeyEntryRecSystem PA PV kA kV msgsOf idxA hvA hvV children calls).verifier l n ↔
      Accepts (twoKeyVerifier PA PV kA kV msgsOf hvA hvV) l n ∧
        (IsAggrNode kA kV n → entryClaimOk idxA n = true) :=
  (accepts_recSystem_gate (R := twoKeyRecSystem PA PV kA kV msgsOf hvA hvV children calls)
    (g := aggrEntryGate kA kV idxA)).trans (and_congr_right fun _ => aggrEntryGate_eq_true_iff)

/-- **Negative control.** The entry-gated verifier accepts, from no log, no node of the
aggregation family that fails the entry-claim check. -/
theorem not_accepts_twoKeyEntry_of_entry {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {l : Log ByteAns} {n : ByteNode}
    (ha : IsAggrNode kA kV n) (hno : entryClaimOk idxA n = false) :
    ¬ Accepts (twoKeyEntryRecSystem PA PV kA kV msgsOf idxA hvA hvV children calls).verifier
      l n := fun h => by
  rw [(accepts_twoKeyEntry_iff.mp h).2 ha] at hno
  cases hno

/-- A node the tree's verifier accepts is in one of the two key families: outside the IxVM family
it is an aggregation node. -/
theorem isAggrNode_of_accepts_of_not_isVmNode {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (twoKeyVerifier PA PV kA kV msgsOf hvA hvV) l n) (hV : ¬ IsVmNode kA kV n) :
    IsAggrNode kA kV n := by
  obtain ⟨G, -, hv⟩ := hAcc
  unfold IsVmNode at hV
  unfold IsAggrNode
  cases hi : familyIdx kA kV n with
  | none => exact absurd hv (by simp [twoKeyVerifier, RomVerifier.dispatch, hi])
  | some b =>
    cases b with
    | true => rfl
    | false => exact absurd hi hV

/-- **The knowledge form of the tree gives that of the entry-gated tree**, with the same
extractor and the same errors (`ChildKnowledgeAfter.gate`). A theorem stated with the knowledge
form of `twoKeyEntryRecSystem` therefore assumes less than the same theorem stated with that of
`twoKeyRecSystem`. -/
theorem twoKeyEntry_childKnowledge {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {Leaf Holds : ByteNode → Prop} {Witnessed : ByteNode → List ByteNode → Prop} {κ : ℕ → ℕ → ℝ}
    (h : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA PV kA kV msgsOf hvA hvV children calls) Class Leaf Holds Witnessed κ) :
    ChildKnowledgeAfter setup
      (twoKeyEntryRecSystem PA PV kA kV msgsOf idxA hvA hvV children calls) Class Leaf Holds
      Witnessed κ :=
  h.gate (aggrEntryGate kA kV idxA)

/-- **The deterministic part of the entry-gated Ix instance, from its inner-node half.** On a
deployed IxVM key, `AcceptedSound` of the entry-gated tree, for any inner-node relation
`Witnessed`, follows from one statement: every aggregation-family node the verifier accepts with a
valid extracted witness *and whose proof carries the entry claim* is `Witnessed` with the system's
children. The leaf half is proved (`vmChildStatement_of_accepted_good`), and an accepted node is in
one of the two families. Compare `ix_acceptedSound`, whose hypothesis also covers accepted
aggregation nodes with no entry claim. -/
theorem ix_entry_acceptedSound {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {Witnessed : ByteNode → List ByteNode → Prop}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hwit : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsAggrNode kA kV n → entryClaimOk idxA n = true → Witnessed n (children l n)) :
    AcceptedSound
      (twoKeyEntryRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx) Witnessed := by
  unfold twoKeyEntryRecSystem
  exact acceptedSound_gate_iff.mpr
    ⟨fun _ _ hAcc _ hG _ => vmChildStatement_of_accepted_good hdecV hchkV hsV hAcc hG,
      fun l n hAcc hg hG hL =>
        hwit l n hAcc hG (isAggrNode_of_accepts_of_not_isVmNode hAcc hL)
          (aggrEntryGate_eq_true_iff.mp hg (isAggrNode_of_accepts_of_not_isVmNode hAcc hL))⟩

/-- **The knowledge form of the entry-gated Ix instance from the assumption proper.** On a
deployed IxVM key, `ChildKnowledgeAfter` of the entry-gated tree follows, at the same errors, from
`ChildExtractionAfter` and the inner-node relation of accepted aggregation nodes that carry the
entry claim. -/
theorem ixEntryChildKnowledge_of_extraction {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {Witnessed : ByteNode → List ByteNode → Prop}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ : ℕ → ℕ → ℝ}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hwit : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsAggrNode kA kV n → entryClaimOk idxA n = true → Witnessed n (children l n))
    (hE : ChildExtractionAfter setup
      (twoKeyEntryRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx) Witnessed κ) :
    ChildKnowledgeAfter setup
      (twoKeyEntryRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls) Class
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx) Witnessed κ :=
  childKnowledge_of_extraction hE (ix_entry_acceptedSound hdecV hchkV hsV hwit)

/-- **The depth theorem for any recursive system on byte nodes.** `ix_consumer_depth_le` with the
system as a parameter: its proof reads the verifier only through acceptance of the root, so it
holds of every system, in particular of `twoKeyEntryRecSystem`. -/
theorem ix_consumer_depth_le_of {R : RecSystem ByteAns ByteNode} {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp)}
    {childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
      List ByteNode}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ₀ : ℕ → ℝ} {κ : ℕ → ℕ → ℝ}
    (L : IxVMLink kV sysV TV idx)
    (h₀ : RootKnowledgeAfter setup R κ₀)
    (hK : ChildKnowledgeAfter setup R
      Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
      (AggrWitnessed preparedA argsOf childrenOf kA kV) κ)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root) (d : ℕ) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (children : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        AggrWitnessed preparedA argsOf childrenOf kA kV n (children l n)) ∧
      (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n →
        children l n = R.children l n) ∧
      (∀ l n, IsVmNode kA kV n → children l n = []) ∧
      prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx children (root r.1) d l)
        (experiment R.verifier (afterSetup setup adv) root) [] ≤
        κ₀ Q + ∑ k : Fin d, κ k Q := by
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m) fun r l hr ⟨hacc, hF⟩ => ?_).trans
    (add_le_add (h₀ A adv Q hQ root) (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact not_consumerFails_of_valid L hleaf
      (fun p hp m hm => hall p hp m (nodeAt_pruneLeaves hm)) hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Arbitrary depth for the entry-gated tree** (`ix_aggregation_consumer_sound_pcd_depth` with
the entry-claim check in the verifier). The statement is that theorem's with
`twoKeyEntryRecSystem` in place of `twoKeyRecSystem`, for every aggregation entry index `idxA`:
the event is "the root is accepted by the entry-gated verifier", the hypothesis is the knowledge
form of the entry-gated tree (implied by that of the ungated tree, `twoKeyEntry_childKnowledge`),
and the bound is the same, the check costing no query and no knowledge error
(`RootKnowledgeAfter.gate`). -/
theorem ix_entry_aggregation_consumer_sound_pcd_depth {vkA vkV : ByteArray} {kA kV : Key}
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
      ∀ (idxA : ℕ) (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Ix.Cert.MultiStark.Fp))
        (childrenOf : List (Aiur.Generic.SourceSemantics.Call Ix.Cert.MultiStark.Fp) →
          List ByteNode)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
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
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n →
              ch l n = R.children l n) ∧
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
  refine ⟨fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := ix_knowledgeSoundAfter hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV
    hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro idxA preparedA argsOf childrenOf children calls R Class κ hK A adv Q hQ root hcl d _
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
        fixedRootQueries starkModel (sysV.withFixedCommit default) TV) :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  exact ix_consumer_depth_le_of L
    ((rootKnowledgeAfter_of_knowledgeSoundAfter
      (R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV children calls) hS H).gate (aggrEntryGate kA kV idxA)) hK adv hQ root hcl d

/-! ## Decoding legacy v6 `entryClaimOk` into two 8-word digests and direct relativized depth soundness (R24) -/

/-- Split a 16-word list of field elements into two 8-word digests `(a, b)`. -/
def splitDigestPair (ws : List Ix.Cert.MultiStark.Fp) : Digest8 × Digest8 :=
  (fun i : Fin 8 => ws.getD i.1 0, fun i : Fin 8 => ws.getD (8 + i.1) 0)

theorem splitDigestPair_ofFn {ws : List Ix.Cert.MultiStark.Fp} (hlen : ws.length = 16) :
    List.ofFn (splitDigestPair ws).1 ++ List.ofFn (splitDigestPair ws).2 = ws := by
  refine List.ext_getElem (by simp [hlen]) fun i hi _ => ?_
  by_cases h8 : i < 8
  · rw [List.getElem_append_left (by simp [h8])]
    simp only [List.getElem_ofFn, splitDigestPair, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < ws.length), Option.getD_some]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, splitDigestPair, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : 8 + (i - 8) < ws.length), Option.getD_some]
    congr 1
    omega

/-- **`entryClaimOk idxA n = true` iff `n`'s decoded preamble carries the single 18-word pair claim
`1 :: idxA :: (List.ofFn a ++ List.ofFn b)`.** -/
theorem entryClaimOk_iff_exists_pair {idxA : ℕ} {n : ByteNode} :
    entryClaimOk idxA n = true ↔
      ∃ a b : Digest8,
        Ix.Cert.IxVMBridge.batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble =
          [(1 : Ix.Cert.MultiStark.Fp) :: (idxA : Ix.Cert.MultiStark.Fp) ::
            (List.ofFn a ++ List.ofFn b)] := by
  constructor
  · intro h
    unfold entryClaimOk at h
    cases hcl : Ix.Cert.IxVMBridge.batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble with
    | nil => rw [hcl] at h; cases h
    | cons c cs =>
      cases cs with
      | cons _ _ => rw [hcl] at h; simp at h
      | nil =>
        cases c with
        | nil => rw [hcl] at h; cases h
        | cons tag rest =>
          cases rest with
          | nil => rw [hcl] at h; cases h
          | cons idxW ws =>
            rw [hcl] at h
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨rfl, rfl⟩, hlen⟩ := h
            exact ⟨(splitDigestPair ws).1, (splitDigestPair ws).2, by
              rw [splitDigestPair_ofFn hlen]⟩
  · rintro ⟨a, b, hcl⟩
    simp [entryClaimOk, hcl]

/-- Decode the two 8-word digest arguments from a node's preamble when it passes `entryClaimOk`. -/
def aggrClaimPairOf (idxA : ℕ) (n : ByteNode) : Option (Digest8 × Digest8) :=
  match Ix.Cert.IxVMBridge.batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble with
  | [tag :: i :: ws] =>
    if tag == 1 && i == (idxA : Ix.Cert.MultiStark.Fp) && ws.length == 16 then
      some (splitDigestPair ws)
    else none
  | _ => none

/-- Source arguments `[digestValue a, digestValue b]` decoded from a node's entry-claim preamble. -/
def aggrArgsOfPreamble (idxA : ℕ) (n : ByteNode) : List (Aiur.SourceValue Ix.Cert.MultiStark.Fp) :=
  match aggrClaimPairOf idxA n with
  | some (a, b) => [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b]
  | none => []

theorem aggrClaimPairOf_of_entryClaimOk {idxA : ℕ} {n : ByteNode} (h : entryClaimOk idxA n = true) :
    ∃ a b : Digest8,
      aggrClaimPairOf idxA n = some (a, b) ∧
      Ix.Cert.IxVMBridge.batchClaimsFp (pinnedBatchOf n.2.2).batch.preamble =
        [(1 : Ix.Cert.MultiStark.Fp) :: (idxA : Ix.Cert.MultiStark.Fp) ::
          (List.ofFn a ++ List.ofFn b)] ∧
      aggrArgsOfPreamble idxA n =
        [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] := by
  obtain ⟨a, b, hcl⟩ := entryClaimOk_iff_exists_pair.mp h
  have hlen : (List.ofFn a ++ List.ofFn b).length = 16 := by simp
  have h1 : splitDigestPair (List.ofFn a ++ List.ofFn b) = (a, b) := by
    ext i
    · change (List.ofFn a ++ List.ofFn b).getD i.1 0 = a i
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some,
        List.getElem_append_left (by simp [i.isLt]), List.getElem_ofFn]
    · change (List.ofFn a ++ List.ofFn b).getD (8 + i.1) 0 = b i
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [hlen]; omega), Option.getD_some,
        List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn]
  have hpair : aggrClaimPairOf idxA n = some (a, b) := by
    unfold aggrClaimPairOf
    rw [hcl]
    simp only [beq_self_eq_true, Bool.true_and, hlen, ↓reduceIte, h1]
  exact ⟨a, b, hpair, hcl, by simp only [aggrArgsOfPreamble, hpair]⟩

/-- **Direct explicit-extractor relativized IxVM consumer soundness (R24, zero `ChildKnowledgeAfter`).**
For any relativized system `R` with knowledge error `κ₁` after `setup` (`NS` queries), whose
accepted valid IxVM leaves satisfy `VmChildStatement`, and any prefix-closed finite list `P` of at
most `N` non-root paths covering all paths of depth `1 … d` reachable from the root: for
`allAdversaries` (no adversary-class restriction and no existential extractor), the probability that
the root is accepted while `ConsumerFails` holds over `R.children` at depth `≤ d` is at most
`((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries))`. -/
theorem ix_consumer_depth_relativized_le {K : Type} {setup : OracleComp ByteAns K} {NS : ℕ}
    (hS : setup.QueryBound NS) {R : RecSystem ByteAns ByteNode} {κ₁ : ℕ → ℝ}
    (hKS : KnowledgeSoundAfter setup R.verifier R.Good κ₁)
    (hRel : Relativized R)
    {kA kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx)
    (hLeafSound : ∀ l n, Accepts R.verifier l n → R.Good l n → IsVmNode kA kV n →
      VmChildStatement kA kV sysV TV idx n)
    {P : List (List ℕ)} {N d : ℕ}
    (hPpre : ∀ p' p, p' <+: p → p ∈ P → p' = [] ∨ p' ∈ P)
    (hPlen : P.length ≤ N)
    (hPcov : ∀ l n₀ p m, p ≠ [] → p.length ≤ d → nodeAt R.children l n₀ p = some m → p ∈ P)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) :
    prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx R.children (root r.1) d l)
      (experiment R.verifier (afterSetup setup adv) root) [] ≤
      ((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) := by
  refine (prob_mono (fun r l ⟨hacc, hF⟩ => ?_) _ _).trans
    (prob_nodes_invalid_relativized_le hS hKS hRel hPpre hPlen adv hQ root)
  refine ⟨hacc, ?_⟩
  by_contra hAllValid
  push Not at hAllValid
  have hFacts : ∀ p n dd, p ≠ [] → p.length ≤ d → nodeAt R.children l (root r.1) p = some n →
      IsVmNode kA kV n → ClaimsFor idx dd n.2.1 →
      LeafFacts kV sysV TV idx dd (pinnedBatchOf n.2.2).batch.preamble := by
    intro p n dd hne hp hn hV hcl
    have hpMem : p ∈ [] :: P := List.mem_cons_of_mem _ (hPcov l (root r.1) p n hne hp hn)
    have ⟨hAcc, hG⟩ := hAllValid p hpMem n hn
    exact hLeafSound l n hAcc hG hV hV dd hcl
  rcases hF with ⟨p, n, dd, hne, hp, hn, hV, hcl, hnot⟩ |
    ⟨pB, pA, nB, nA, dB, dA, hneB, hpB, hnB, hVB, hclB, hneA, hpA, hnA, hVA, hclA, hnot⟩
  · exact hnot (consumerHolds_of_leafFacts L (hFacts p n dd hne hp hn hV hcl))
  · exact hnot (consumer2_of_leafFacts L
      (hFacts pB nB dB hneB hpB hnB hVB hclB)
      (hFacts pA nA dA hneA hpA hnA hVA hclA))

end Ix.Cert.Aggr.RecursionPcdDepth

/-! ## Mechanical `#guard_msgs` Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.entryClaimOk_iff_exists_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdDepth.entryClaimOk_iff_exists_pair

/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.aggrClaimPairOf_of_entryClaimOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdDepth.aggrClaimPairOf_of_entryClaimOk

/-- info: 'Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_depth_relativized_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPcdDepth.ix_consumer_depth_relativized_le
