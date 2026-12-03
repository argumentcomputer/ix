import Ix.Cert.Crypto.Extraction
import Ix.Cert.Aggr.RecursionPcdIx

set_option autoImplicit false

/-! # The aggregation crossing in the finite-sample-space chain (`Ix.Cert.Aggr.RecursionChain`)

The compression pipeline ends in a native terminal verifier; every stage before it, including the
verification of the aggregation root `ix_aggr` proof, runs inside a circuit with a concrete hash.
The chain of the pipeline states one assumption per in-circuit crossing as knowledge soundness
against an abstract adversary class with an abstract error (`Ix.Cert.Crypto.KnowledgeSoundAgainst`
over a finite sample space `Ω`). This file adds the last crossing, from an accepted aggregation
witness to its IxVM children, in that form, and composes it with the earlier crossings and with
the deterministic IxVM bridge.

* `VmChildAccepted kV n`: the in-circuit verdict on an IxVM child, the pinned byte-level verifier
  with the concrete keyed hash `keyedDigest` and Ix's batch policy.
* `ksLeaf S kA kV sysV TV`: the argument whose statement is the list of children an aggregation
  witness carries, accepted when every IxVM child is accepted in-circuit, with relation "every
  IxVM child has CertiFRI's base-field statement" (`VmChildHolds`). It has no witness data: the
  assumption `KnowledgeSoundAgainst (ksLeaf …) 𝒜 ε` is the soundness form of the
  recursive-composition heuristic for IxVM children.
* `consumerFailsList`: some IxVM child among a list of nodes carries the claim of
  `verify_claim(d)` with `¬ ConsumerHolds d`, or some two fail `Consumer2`.
* `not_consumerFailsList_of_holds`: the deterministic bridge; accepted IxVM children with their
  statements have the consumer statements.
* `leaf_consumer_sound`: for a root argument `Kr` whose relation exposes the children
  (`childrenOf`) and implies their in-circuit acceptance, the root's extractor and the leaf
  assumption give Pr[root accepted ∧ (root relation fails ∨ some IxVM child's consumer statement
  fails)] ≤ `εr + εl`.
* `pipeline_consumer_sound`: glued to any bound `Pr[T ∧ ¬ C] ≤ ε` whose conclusion `C` implies
  acceptance of the root (the pipeline's terminal theorem), the bound becomes `ε + εr + εl` for
  the event "terminal accepts ∧ (¬ C ∨ the root relation fails ∨ some consumer statement fails)".
* Controls: `ksLeaf_knowledgeSound_honest` (satisfiable at error `0` for the honest class) and
  `not_ksLeaf_knowledgeSound_all` (refutable: a false accepted child refutes every error below
  `1` against all adversaries).
-/

namespace Ix.Cert.Aggr.RecursionChain

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 Consumer2)
open CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.Stark (Profile System)
open Ix.Cert.Crypto (Setting Adversary KsSpec KnowledgeSoundAgainst prob prob_mono prob_or_le)

/-- **The in-circuit verdict on an IxVM child**: the node is under the IxVM key family, the pinned
byte-level verifier with the concrete keyed hash accepts it, and Ix's batch policy holds of it. -/
def VmChildAccepted (kV : Key) (n : ByteNode) : Prop :=
  (∃ d, n.1 = encodeKey (keyWith kV d)) ∧
    (aiurProfile kV).verifyBytesPinnedOf CertiFri.P3.Encoding.keyedDigest n.1 n.2.1
      (proofMessagesBytes n.2.2) n.2.2 = true ∧
    batchPolicyOk kV (proofMessagesBytes n.2.2) n.2.2 = true

/-- **The leaf crossing as an argument.** The statement is the list of children an accepted
aggregation witness carries; the verifier accepts when every IxVM child is accepted in-circuit
(`VmChildAccepted`, with the concrete keyed hash, independent of the sample point); the relation
is that every IxVM child has CertiFRI's base-field statement at the IxVM template system. -/
abbrev ksLeaf {Ω : Type} (S : Setting Ω) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) : KsSpec Ω where
  setting := S
  Stmt := List ByteNode
  Proof := Unit
  Rep := Unit
  Wit := Unit
  verify _ cs _ := ∀ c ∈ cs, IsVmNode kA kV c → VmChildAccepted kV c
  repValid _ _ := True
  rel _ cs _ := ∀ c ∈ cs, VmChildHolds kA kV sysV TV c

/-- **The consumer event over a list of nodes**: some IxVM node carries the claim of
`verify_claim(dd)` at entry index `idx` and `¬ ConsumerHolds dd`, or some `binding` node and
typing node fail `Consumer2`. -/
def consumerFailsList (kA kV : Key) (idx : ℕ) (cs : List ByteNode) : Prop :=
  (∃ n ∈ cs, ∃ dd : Digest8, IsVmNode kA kV n ∧ ClaimsFor idx dd n.2.1 ∧ ¬ ConsumerHolds dd) ∨
    (∃ nB ∈ cs, ∃ nA ∈ cs, ∃ dB dA : Digest8, IsVmNode kA kV nB ∧ ClaimsFor idx dB nB.2.1 ∧
      IsVmNode kA kV nA ∧ ClaimsFor idx dA nA.2.1 ∧ ¬ Consumer2 dA dB)

/-- **The deterministic bridge.** For the deployed IxVM key (pinned system `sysV`, committing to
the root of `TV`, reading back at every root, `sysV.FixedOk`) and the link `L`: if every IxVM
node of `cs` is accepted in-circuit and has its statement, no node of `cs` fails the consumer
statements. -/
theorem not_consumerFailsList_of_holds {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink kV sysV TV idx)
    (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk) {cs : List ByteNode}
    (hacc : ∀ c ∈ cs, IsVmNode kA kV c → VmChildAccepted kV c)
    (hH : ∀ c ∈ cs, VmChildHolds kA kV sysV TV c) :
    ¬ consumerFailsList kA kV idx cs := by
  have facts : ∀ n ∈ cs, ∀ dd : Digest8, IsVmNode kA kV n → ClaimsFor idx dd n.2.1 →
      LeafFacts kV sysV TV idx dd (pinnedBatchOf n.2.2).batch.preamble := by
    intro n hn dd hV hcl
    obtain ⟨hfam, hv, hpol⟩ := hacc n hn hV
    exact leafFacts_of_accepted hsV hrootV hdecK hfixed hfam ⟨_, hv⟩ hpol hcl (hH n hn hV)
  rintro (⟨n, hn, dd, hV, hcl, hnot⟩ | ⟨nB, hnB, nA, hnA, dB, dA, hVB, hclB, hVA, hclA, hnot⟩)
  · exact hnot (consumerHolds_of_leafFacts L (facts n hn dd hV hcl))
  · exact hnot (consumer2_of_leafFacts L (facts nB hnB dB hVB hclB) (facts nA hnA dA hVA hclA))

/-- The adversary of the leaf crossing: the root adversary followed by the root extractor `E`,
outputting the children the extracted witness exposes. -/
def leafAdv {Ω : Type} (Kr : KsSpec Ω) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode) (A : Kr.Adv)
    (E : Kr.Stmt × Kr.Proof × Kr.Rep → Kr.Wit) : (ksLeaf Kr.setting kA kV sysV TV).Adv :=
  A.post fun _ o => (childrenOf o.1 (E o), (), ())

theorem leafAdv_output_fst {Ω : Type} (Kr : KsSpec Ω) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode) (A : Kr.Adv)
    (E : Kr.Stmt × Kr.Proof × Kr.Rep → Kr.Wit) (ω : Ω) :
    (((leafAdv Kr kA kV sysV TV childrenOf A E).output ω).1 : List ByteNode) =
      childrenOf (A.output ω).1 (E (A.output ω)) := by
  unfold leafAdv
  rw [Adversary.output_post]

/-- **The leaf crossing composed with a root argument.** Let `Kr` be a root argument whose
relation, at a witness `w`, implies that every IxVM node among the children `childrenOf x w` is
accepted in-circuit (`hrel`). Under knowledge soundness of `Kr` against `𝒜r` with error `εr`, the
leaf assumption against `𝒜l` with error `εl`, and closure of `𝒜l` under following an adversary
of `𝒜r` by its root extractor (`hclose`): every algebraic adversary of `𝒜r` has an extractor `E`
with

`Pr[root accepted ∧ (¬ Kr.rel x (E …) ∨ some IxVM child of E's witness fails the consumer
statements)] ≤ εr + εl`. -/
theorem leaf_consumer_sound {Ω : Type} [Fintype Ω] {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx) (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk)
    (Kr : KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode)
    (hrel : ∀ ω x w, Kr.rel ω x w → ∀ c ∈ childrenOf x w, IsVmNode kA kV c →
      VmChildAccepted kV c)
    {𝒜r : Kr.Adv → Prop} {εr : ℝ} (hR : KnowledgeSoundAgainst Kr 𝒜r εr)
    {𝒜l : (ksLeaf Kr.setting kA kV sysV TV).Adv → Prop} {εl : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV) 𝒜l εl)
    (A : Kr.Adv) (hA : 𝒜r A) (hAlg : Kr.Algebraic A)
    (hclose : ∀ E, 𝒜l (leafAdv Kr kA kV sysV TV childrenOf A E)) :
    ∃ E : Kr.Stmt × Kr.Proof × Kr.Rep → Kr.Wit,
      prob (fun ω => Kr.verify ω (A.output ω).1 (A.output ω).2.1 ∧
          (¬ Kr.rel ω (A.output ω).1 (E (A.output ω)) ∨
            consumerFailsList kA kV idx (childrenOf (A.output ω).1 (E (A.output ω))))) ≤
        εr + εl := by
  obtain ⟨E, hE⟩ := hR A hA hAlg
  obtain ⟨E', hE'⟩ := hL (leafAdv Kr kA kV sysV TV childrenOf A E) (hclose E) fun _ => trivial
  refine ⟨E, (prob_mono fun ω h => ?_).trans ((prob_or_le _ _).trans (add_le_add hE hE'))⟩
  obtain ⟨hv, hbad⟩ := h
  by_cases hr : Kr.rel ω (A.output ω).1 (E (A.output ω))
  · refine Or.inr ?_
    have hacc := hrel ω _ _ hr
    have hfst := leafAdv_output_fst Kr kA kV sysV TV childrenOf A E ω
    refine ⟨?_, fun hH => ?_⟩
    · show ∀ c ∈ (((leafAdv Kr kA kV sysV TV childrenOf A E).output ω).1 : List ByteNode),
        IsVmNode kA kV c → VmChildAccepted kV c
      rw [hfst]
      exact hacc
    · have hH2 : ∀ c ∈ (((leafAdv Kr kA kV sysV TV childrenOf A E).output ω).1 : List ByteNode),
          VmChildHolds kA kV sysV TV c := hH
      rw [hfst] at hH2
      have hH' := hH2
      exact (not_consumerFailsList_of_holds L hsV hrootV hdecK hfixed hacc hH')
        (hbad.resolve_left (not_not.mpr hr))
  · exact Or.inl ⟨hv, hr⟩

/-- **Glued to the pipeline's chain.** Let `Pr[T ∧ ¬ C] ≤ ε` be the bound of the pipeline's
terminal theorem (terminal verifier accepted, conclusion `C` fails) and let `C` imply acceptance
of the root argument `Kr` on the output of the root adversary `A` (`hCV`). Then, under the
hypotheses of `leaf_consumer_sound`, there is a root extractor `E` with

`Pr[T ∧ (¬ C ∨ ¬ Kr.rel x (E …) ∨ some IxVM child of E's witness fails the consumer statements)]
  ≤ ε + (εr + εl)`. -/
theorem pipeline_consumer_sound {Ω : Type} [Fintype Ω] {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx) (hsV : kV.toPinnedSystem = some sysV)
    (hrootV : kV.preprocessedCommit = some #[FixedKeygen.fixedRoot sysV TV])
    (hdecK : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hfixed : sysV.FixedOk)
    (Kr : KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode)
    (hrel : ∀ ω x w, Kr.rel ω x w → ∀ c ∈ childrenOf x w, IsVmNode kA kV c →
      VmChildAccepted kV c)
    {𝒜r : Kr.Adv → Prop} {εr : ℝ} (hR : KnowledgeSoundAgainst Kr 𝒜r εr)
    {𝒜l : (ksLeaf Kr.setting kA kV sysV TV).Adv → Prop} {εl : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV) 𝒜l εl)
    (A : Kr.Adv) (hA : 𝒜r A) (hAlg : Kr.Algebraic A)
    (hclose : ∀ E, 𝒜l (leafAdv Kr kA kV sysV TV childrenOf A E))
    {T C : Ω → Prop} {ε : ℝ} (hT : prob (fun ω => T ω ∧ ¬ C ω) ≤ ε)
    (hCV : ∀ ω, C ω → Kr.verify ω (A.output ω).1 (A.output ω).2.1) :
    ∃ E : Kr.Stmt × Kr.Proof × Kr.Rep → Kr.Wit,
      prob (fun ω => T ω ∧ (¬ C ω ∨ ¬ Kr.rel ω (A.output ω).1 (E (A.output ω)) ∨
          consumerFailsList kA kV idx (childrenOf (A.output ω).1 (E (A.output ω))))) ≤
        ε + (εr + εl) := by
  obtain ⟨E, hE⟩ := leaf_consumer_sound L hsV hrootV hdecK hfixed Kr childrenOf hrel hR hL A hA
    hAlg hclose
  refine ⟨E, (prob_mono fun ω h => ?_).trans ((prob_or_le _ _).trans (add_le_add hT hE))⟩
  obtain ⟨hTω, hbad⟩ := h
  by_cases hC : C ω
  · exact Or.inr ⟨hCV ω hC, hbad.resolve_left (not_not.mpr hC)⟩
  · exact Or.inl ⟨hTω, hC⟩

/-! ## Controls -/

/-- **Satisfiable.** The leaf assumption holds at error `0` against the honest adversaries of the
leaf argument, those whose child lists always satisfy the relation. -/
theorem ksLeaf_knowledgeSound_honest {Ω : Type} [Fintype Ω] (S : Setting Ω) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) :
    KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV) (ksLeaf S kA kV sysV TV).HonestAdversary 0 :=
  Ix.Cert.Crypto.knowledgeSoundAgainst_honest _

/-- **Refutable.** If a child list is accepted in-circuit while some child fails its statement,
the adversary that outputs that list refutes the leaf assumption against all adversaries at
every error below `1`. -/
theorem not_ksLeaf_knowledgeSound_all {Ω : Type} [Fintype Ω] [Nonempty Ω] (S : Setting Ω)
    (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (cs : List ByteNode) (hacc : ∀ c ∈ cs, IsVmNode kA kV c → VmChildAccepted kV c)
    (hbad : ∃ c ∈ cs, ¬ VmChildHolds kA kV sysV TV c) {ε : ℝ} (hε : ε < 1) :
    ¬ KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV) (fun _ => True) ε :=
  Ix.Cert.Crypto.not_knowledgeSoundAgainst_of_false_accept _
    (Adversary.const (S := S) (cs, (), ())) (fun _ => trivial) (fun _ => hacc)
    (fun _ _ hall => by
      obtain ⟨c, hc, hn⟩ := hbad
      exact hn (hall c hc)) hε

end Ix.Cert.Aggr.RecursionChain
