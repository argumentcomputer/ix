import Ix.Cert.Crypto.ExtractionWith
import Ix.Cert.Aggr.RecursionPcdIx

set_option autoImplicit false

/-! # The aggregation crossing in the finite-sample-space chain (`Ix.Cert.Aggr.RecursionChain`)

The compression pipeline ends in a native terminal verifier; every stage before it, including the
verification of the aggregation root `ix_aggr` proof, runs inside a circuit with a concrete hash.
Each in-circuit crossing is a named heuristic assumption about the concrete-hash verifier over an
abstract adversary class. This file states the last crossing, from an accepted aggregation
witness to its IxVM children, and composes it with a root argument and with the deterministic
IxVM bridge.

* `ksLeaf S kA kV sysV TV idx Acc`: the argument whose statement is a list of children, accepted
  when every IxVM child passes the circuit's own child check `Acc`, with relation "every child has
  its statement" (`VmChildStatement`: the base-field statement of the preamble CertiFRI's decoder
  reads, Ix's runtime facts, and the claim). It has no witness data, so
  `KnowledgeSoundAgainst (ksLeaf …) 𝒜 ε` is a soundness statement: an adversary of `𝒜` outputs
  a child list the circuit accepts with a child whose statement is false with probability at
  most `ε`.
* `not_consumerFailsList_of_statement`: the deterministic bridge, children with their statements
  have the consumer statements.
* `leaf_consumer_sound`: for a root argument `Kr` known to be knowledge sound against `𝒜r` with
  extractors in `ℰr`, the leaf adversary of an adversary `A` is `A` followed by its root
  extractor `E`, and the leaf class is required to contain it only for extractors `E` in
  `ℰr A` (`hclose`).
* `pipeline_consumer_sound`: glued to the pipeline's terminal bound.

Controls.

* `ksLeaf_knowledgeSound_honest`, `not_ksLeaf_knowledgeSound_all`: satisfiable at error `0` for
  the honest leaf class, refuted below `1` against all adversaries by one accepted false list.
* `leaf_hypotheses_honest`: the root assumption, the leaf assumption and the closure hold jointly
  at error `0` for the classes of adversaries with an honest root extractor whose children have
  their statements, with no hypothesis on the world: it holds in particular when the circuit
  accepts child lists with false children (`leaf_hypotheses_honest_with_false_accept`).
* `not_leaf_closure_all_extractors`: the closure over every function `E` (constant ones
  included) together with the leaf assumption below `1` is contradictory as soon as one child
  list the circuit accepts has a child with a false statement. For a fixed hash such a list
  exists by counting; that shape of closure is unsatisfiable.
-/

namespace Ix.Cert.Aggr.RecursionChain

open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest16 Consumer2)
open Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.Stark (Profile System)
open Ix.Cert.Crypto (Setting Adversary KsSpec KnowledgeSoundAgainst KnowledgeSoundWith prob
  prob_mono prob_or_le)

/-- **The leaf crossing as an argument.** The statement is a list of children; the verifier
accepts when every IxVM child passes the circuit's child check `Acc` (with the concrete hash,
independent of the sample point); the relation is that every child has its statement. -/
abbrev ksLeaf {Ω : Type} (S : Setting Ω) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (Acc : ByteNode → Prop) : KsSpec Ω where
  setting := S
  Stmt := List ByteNode
  Proof := Unit
  Rep := Unit
  Wit := Unit
  verify _ cs _ := ∀ c ∈ cs, IsVmNode kA kV c → Acc c
  repValid _ _ := True
  rel _ cs _ := ∀ c ∈ cs, VmChildStatement kA kV sysV TV idx c

/-- **The consumer event over a list of nodes**: some IxVM node carries the claim of
`verify_claim(dd)` at entry index `idx` and `¬ ConsumerHolds dd`, or some `binding` node and
typing node fail `Consumer2`. -/
def consumerFailsList (kA kV : Key) (idx : ℕ) (cs : List ByteNode) : Prop :=
  (∃ n ∈ cs, ∃ dd : Digest16, IsVmNode kA kV n ∧ ClaimsFor idx dd n.2.1 ∧ ¬ ConsumerHolds dd) ∨
    (∃ nB ∈ cs, ∃ nA ∈ cs, ∃ dB dA : Digest16, IsVmNode kA kV nB ∧ ClaimsFor idx dB nB.2.1 ∧
      IsVmNode kA kV nA ∧ ClaimsFor idx dA nA.2.1 ∧ ¬ Consumer2 dA dB)

/-- **The deterministic bridge.** For the IxVM link `L`, a list of children each having its
statement has no failing consumer statement. -/
theorem not_consumerFailsList_of_statement {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} (L : IxVMLink kV sysV TV idx) {cs : List ByteNode}
    (hH : ∀ c ∈ cs, VmChildStatement kA kV sysV TV idx c) :
    ¬ consumerFailsList kA kV idx cs := by
  rintro (⟨n, hn, dd, hV, hcl, hnot⟩ | ⟨nB, hnB, nA, hnA, dB, dA, hVB, hclB, hVA, hclA, hnot⟩)
  · exact hnot (consumerHolds_of_leafFacts L (hH n hn hV dd hcl))
  · exact hnot (consumer2_of_leafFacts L (hH nB hnB hVB dB hclB) (hH nA hnA hVA dA hclA))

/-- The adversary of the leaf crossing: the root adversary followed by the root extractor `E`,
outputting the children the extracted witness exposes. -/
def leafAdv {Ω : Type} (Kr : KsSpec Ω) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (Acc : ByteNode → Prop)
    (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode) (A : Kr.Adv) (E : Kr.Ext) :
    (ksLeaf Kr.setting kA kV sysV TV idx Acc).Adv :=
  A.post fun _ o => (childrenOf o.1 (E o), (), ())

theorem leafAdv_output_fst {Ω : Type} (Kr : KsSpec Ω) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idx : ℕ)
    (Acc : ByteNode → Prop) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode) (A : Kr.Adv)
    (E : Kr.Ext) (ω : Ω) :
    (((leafAdv Kr kA kV sysV TV idx Acc childrenOf A E).output ω).1 : List ByteNode) =
      childrenOf (A.output ω).1 (E (A.output ω)) := by
  unfold leafAdv
  rw [Adversary.output_post]

/-- **The leaf crossing composed with a root argument.** Let `Kr` be a root argument whose
relation, at a witness `w`, implies that every IxVM child of `childrenOf x w` passes the
circuit's child check `Acc` (`hrel`). Under knowledge soundness of `Kr` against `𝒜r` with
extractors in `ℰr` and error `εr`, the leaf assumption against `𝒜l` with error `εl`, and
closure of `𝒜l` under following an adversary of `𝒜r` by an extractor of `ℰr` (`hclose`):
every algebraic adversary `A` of `𝒜r` has an extractor `E` in `ℰr A` with

`Pr[root accepted ∧ (¬ Kr.rel x (E …) ∨ some IxVM child of E's witness fails the consumer
statements)] ≤ εr + εl`. -/
theorem leaf_consumer_sound {Ω : Type} [Fintype Ω] {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx) (Acc : ByteNode → Prop)
    (Kr : KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode)
    (hrel : ∀ ω x w, Kr.rel ω x w → ∀ c ∈ childrenOf x w, IsVmNode kA kV c → Acc c)
    {𝒜r : Kr.Adv → Prop} {ℰr : Kr.ExtClass} {εr : ℝ} (hR : KnowledgeSoundWith Kr 𝒜r ℰr εr)
    {𝒜l : (ksLeaf Kr.setting kA kV sysV TV idx Acc).Adv → Prop} {εl : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV idx Acc) 𝒜l εl)
    (hclose : ∀ A E, 𝒜r A → ℰr A E → 𝒜l (leafAdv Kr kA kV sysV TV idx Acc childrenOf A E))
    (A : Kr.Adv) (hA : 𝒜r A) (hAlg : Kr.Algebraic A) :
    ∃ E : Kr.Ext, ℰr A E ∧
      prob (fun ω => Kr.verify ω (A.output ω).1 (A.output ω).2.1 ∧
          (¬ Kr.rel ω (A.output ω).1 (E (A.output ω)) ∨
            consumerFailsList kA kV idx (childrenOf (A.output ω).1 (E (A.output ω))))) ≤
        εr + εl := by
  obtain ⟨E, hEc, hE⟩ := hR A hA hAlg
  obtain ⟨E', hE'⟩ := hL (leafAdv Kr kA kV sysV TV idx Acc childrenOf A E) (hclose A E hA hEc)
    fun _ => trivial
  refine ⟨E, hEc, (prob_mono fun ω h => ?_).trans ((prob_or_le _ _).trans (add_le_add hE hE'))⟩
  obtain ⟨hv, hbad⟩ := h
  have hfst := leafAdv_output_fst Kr kA kV sysV TV idx Acc childrenOf A E ω
  by_cases hr : Kr.rel ω (A.output ω).1 (E (A.output ω))
  · refine Or.inr ⟨?_, fun hH => ?_⟩
    · show ∀ c ∈ (((leafAdv Kr kA kV sysV TV idx Acc childrenOf A E).output ω).1 :
        List ByteNode), IsVmNode kA kV c → Acc c
      rw [hfst]
      exact hrel ω _ _ hr
    · have hH2 : ∀ c ∈ (((leafAdv Kr kA kV sysV TV idx Acc childrenOf A E).output ω).1 :
          List ByteNode), VmChildStatement kA kV sysV TV idx c := hH
      rw [hfst] at hH2
      exact not_consumerFailsList_of_statement L hH2 (hbad.resolve_left (not_not.mpr hr))
  · exact Or.inl ⟨hv, hr⟩

/-- **Glued to the pipeline's chain.** Let `Pr[T ∧ ¬ C] ≤ ε` be the bound of the pipeline's
terminal theorem and let `C` imply acceptance of the root argument `Kr` on the output of the
root adversary `A` (`hCV`). Then, under the hypotheses of `leaf_consumer_sound`, there is a root
extractor `E` in `ℰr A` with

`Pr[T ∧ (¬ C ∨ ¬ Kr.rel x (E …) ∨ some IxVM child of E's witness fails the consumer statements)]
  ≤ ε + (εr + εl)`. -/
theorem pipeline_consumer_sound {Ω : Type} [Fintype Ω] {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (L : IxVMLink kV sysV TV idx) (Acc : ByteNode → Prop)
    (Kr : KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode)
    (hrel : ∀ ω x w, Kr.rel ω x w → ∀ c ∈ childrenOf x w, IsVmNode kA kV c → Acc c)
    {𝒜r : Kr.Adv → Prop} {ℰr : Kr.ExtClass} {εr : ℝ} (hR : KnowledgeSoundWith Kr 𝒜r ℰr εr)
    {𝒜l : (ksLeaf Kr.setting kA kV sysV TV idx Acc).Adv → Prop} {εl : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV idx Acc) 𝒜l εl)
    (hclose : ∀ A E, 𝒜r A → ℰr A E → 𝒜l (leafAdv Kr kA kV sysV TV idx Acc childrenOf A E))
    (A : Kr.Adv) (hA : 𝒜r A) (hAlg : Kr.Algebraic A)
    {T C : Ω → Prop} {ε : ℝ} (hT : prob (fun ω => T ω ∧ ¬ C ω) ≤ ε)
    (hCV : ∀ ω, C ω → Kr.verify ω (A.output ω).1 (A.output ω).2.1) :
    ∃ E : Kr.Ext, ℰr A E ∧
      prob (fun ω => T ω ∧ (¬ C ω ∨ ¬ Kr.rel ω (A.output ω).1 (E (A.output ω)) ∨
          consumerFailsList kA kV idx (childrenOf (A.output ω).1 (E (A.output ω))))) ≤
        ε + (εr + εl) := by
  obtain ⟨E, hEc, hE⟩ := leaf_consumer_sound L Acc Kr childrenOf hrel hR hL hclose A hA hAlg
  refine ⟨E, hEc, (prob_mono fun ω h => ?_).trans ((prob_or_le _ _).trans (add_le_add hT hE))⟩
  obtain ⟨hTω, hbad⟩ := h
  by_cases hC : C ω
  · exact Or.inr ⟨hCV ω hC, hbad.resolve_left (not_not.mpr hC)⟩
  · exact Or.inl ⟨hTω, hC⟩

/-! ## Controls -/

/-- **Satisfiable.** The leaf assumption holds at error `0` against the honest adversaries of the
leaf argument, those whose child lists always satisfy the relation. -/
theorem ksLeaf_knowledgeSound_honest {Ω : Type} [Fintype Ω] (S : Setting Ω) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idx : ℕ)
    (Acc : ByteNode → Prop) :
    KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV idx Acc)
      (ksLeaf S kA kV sysV TV idx Acc).HonestAdversary 0 :=
  Ix.Cert.Crypto.knowledgeSoundAgainst_honest _

/-- **Refutable.** If a child list passes the circuit's child check while some child's statement
is false, the adversary that outputs that list refutes the leaf assumption against all
adversaries at every error below `1`. -/
theorem not_ksLeaf_knowledgeSound_all {Ω : Type} [Fintype Ω] [Nonempty Ω] (S : Setting Ω)
    (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idx : ℕ)
    (Acc : ByteNode → Prop) (cs : List ByteNode) (hacc : ∀ c ∈ cs, IsVmNode kA kV c → Acc c)
    (hbad : ∃ c ∈ cs, ¬ VmChildStatement kA kV sysV TV idx c) {ε : ℝ} (hε : ε < 1) :
    ¬ KnowledgeSoundAgainst (ksLeaf S kA kV sysV TV idx Acc) (fun _ => True) ε :=
  Ix.Cert.Crypto.not_knowledgeSoundAgainst_of_false_accept _
    (Adversary.const (S := S) (cs, (), ())) (fun _ => trivial) (fun _ => hacc)
    (fun _ _ hall => by
      obtain ⟨c, hc, hn⟩ := hbad
      exact hn (hall c hc)) hε

/-- Root extractors that, on every sample point, return a valid root witness whose children all
have their statements. -/
def HonestRootExtractor {Ω : Type} (Kr : KsSpec Ω) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode) :
    Kr.ExtClass :=
  fun A E => ∀ ω, Kr.rel ω (A.output ω).1 (E (A.output ω)) ∧
    ∀ c ∈ childrenOf (A.output ω).1 (E (A.output ω)), VmChildStatement kA kV sysV TV idx c

/-- **Joint satisfiability without a world assumption.** With `𝒜r` the adversaries that have an
extractor in `HonestRootExtractor`, `ℰr := HonestRootExtractor` and `𝒜l` the honest leaf
adversaries, the root assumption and the leaf assumption hold at error `0` and the closure
holds. Nothing is assumed about which child lists the circuit accepts. -/
theorem leaf_hypotheses_honest {Ω : Type} [Fintype Ω] (Kr : KsSpec Ω) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idx : ℕ)
    (Acc : ByteNode → Prop) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode) :
    KnowledgeSoundWith Kr (fun A => ∃ E, HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E)
        (HonestRootExtractor Kr kA kV sysV TV idx childrenOf) 0 ∧
      KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV idx Acc)
        (ksLeaf Kr.setting kA kV sysV TV idx Acc).HonestAdversary 0 ∧
      ∀ A E, (∃ E', HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E') →
        HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E →
        (ksLeaf Kr.setting kA kV sysV TV idx Acc).HonestAdversary
          (leafAdv Kr kA kV sysV TV idx Acc childrenOf A E) := by
  refine ⟨?_, ksLeaf_knowledgeSound_honest _ _ _ _ _ _ _, ?_⟩
  · rintro A ⟨E, hE⟩ _
    exact ⟨E, hE, (Ix.Cert.Crypto.prob_eq_zero_of_forall_not fun ω h =>
      h.2 (hE ω).1).le⟩
  · intro A E _ hE
    refine ⟨fun _ => (), fun ω => ?_⟩
    show ∀ c ∈ (((leafAdv Kr kA kV sysV TV idx Acc childrenOf A E).output ω).1 : List ByteNode),
      VmChildStatement kA kV sysV TV idx c
    rw [leafAdv_output_fst]
    exact (hE ω).2

/-- The honest instance of `leaf_hypotheses_honest` coexists with a child list that the circuit
accepts and that has a child with a false statement: such a list refutes the leaf assumption
against all adversaries (`not_ksLeaf_knowledgeSound_all`) but not against the honest class. -/
theorem leaf_hypotheses_honest_with_false_accept {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (Kr : KsSpec Ω) (kA kV : Key) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks)
    (idx : ℕ) (Acc : ByteNode → Prop) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode)
    (cs : List ByteNode) (hacc : ∀ c ∈ cs, IsVmNode kA kV c → Acc c)
    (hbad : ∃ c ∈ cs, ¬ VmChildStatement kA kV sysV TV idx c) {ε : ℝ} (hε : ε < 1) :
    ¬ KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV idx Acc) (fun _ => True) ε ∧
      KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV idx Acc)
        (ksLeaf Kr.setting kA kV sysV TV idx Acc).HonestAdversary 0 ∧
      KnowledgeSoundWith Kr
        (fun A => ∃ E, HonestRootExtractor Kr kA kV sysV TV idx childrenOf A E)
        (HonestRootExtractor Kr kA kV sysV TV idx childrenOf) 0 :=
  ⟨not_ksLeaf_knowledgeSound_all _ _ _ _ _ _ _ cs hacc hbad hε,
    (leaf_hypotheses_honest Kr kA kV sysV TV idx Acc childrenOf).2.1,
    (leaf_hypotheses_honest Kr kA kV sysV TV idx Acc childrenOf).1⟩

/-- **The closure over every extractor function is contradictory.** Let the leaf assumption hold
against `𝒜l` below error `1`, and let `𝒜l` contain the leaf adversary of some root adversary `A`
followed by every function `E` (not only the extractors of a class). If some root witness `w`
exposes, for every statement, a child list that passes the circuit's child check and has a child
with a false statement, the hypotheses are contradictory: the constant extractor returning `w`
makes the leaf adversary output that list on every sample point. -/
theorem not_leaf_closure_all_extractors {Ω : Type} [Fintype Ω] [Nonempty Ω] {kA kV : Key}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    (Acc : ByteNode → Prop) (Kr : KsSpec Ω) (childrenOf : Kr.Stmt → Kr.Wit → List ByteNode)
    (A : Kr.Adv) {𝒜l : (ksLeaf Kr.setting kA kV sysV TV idx Acc).Adv → Prop} {εl : ℝ}
    (hL : KnowledgeSoundAgainst (ksLeaf Kr.setting kA kV sysV TV idx Acc) 𝒜l εl)
    (hclose : ∀ E, 𝒜l (leafAdv Kr kA kV sysV TV idx Acc childrenOf A E))
    (hεl : εl < 1) (w : Kr.Wit) (cs : List ByteNode) (hcs : ∀ x, childrenOf x w = cs)
    (hacc : ∀ c ∈ cs, IsVmNode kA kV c → Acc c)
    (hbad : ∃ c ∈ cs, ¬ VmChildStatement kA kV sysV TV idx c) : False := by
  obtain ⟨E', hE'⟩ := hL _ (hclose fun _ => w) (fun _ => trivial)
  have h1 : prob ((ksLeaf Kr.setting kA kV sysV TV idx Acc).FailEvent
      (leafAdv Kr kA kV sysV TV idx Acc childrenOf A fun _ => w) E') = 1 := by
    apply Ix.Cert.Crypto.prob_eq_one_of_forall
    intro ω
    have hfst := leafAdv_output_fst Kr kA kV sysV TV idx Acc childrenOf A (fun _ => w) ω
    refine ⟨?_, ?_⟩
    · show ∀ c ∈ (((leafAdv Kr kA kV sysV TV idx Acc childrenOf A fun _ => w).output ω).1 :
        List ByteNode), IsVmNode kA kV c → Acc c
      rw [hfst, hcs]; exact hacc
    · intro hall
      have hall' : ∀ c ∈ (((leafAdv Kr kA kV sysV TV idx Acc childrenOf A fun _ => w).output ω).1 :
          List ByteNode), VmChildStatement kA kV sysV TV idx c := hall
      rw [hfst, hcs] at hall'
      obtain ⟨c, hc, hn⟩ := hbad
      exact hn (hall' c hc)
  linarith

end Ix.Cert.Aggr.RecursionChain
