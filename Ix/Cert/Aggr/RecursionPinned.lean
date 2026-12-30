import Ix.Cert.Aggr.RecursionKeys
import Ix.Cert.MultiStark.PinnedSoundness
import CryptixProofs.CertiFRI.P3.SetupKeyedExtractBase

set_option maxRecDepth 2000

set_option autoImplicit false

/-! # Recursive knowledge soundness of Ix's pinned verifier on two generated keys
(`Ix.Cert.Aggr.RecursionPinned`)

CertiFRI declarations used, beyond those `Ix.Cert.Aggr.RecursionKeys` uses
(`keygenRoot`, `keyWith`, `fixedCheckOf`, `ComputesByteVerifier`, `Profile.verifyBytesPinnedOf`,
`pinnedBatchOf`, `queryBound_keygenRootComp`):

* `Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base`
  (`P3/VerifyBytesPinnedExtractBase.lean`): knowledge soundness with balance in the field and
  base-field tables of the binary pinned byte-level verifier at `v6` (`θ = 569 / 1024`) for a key
  generated from fixed traces whose constraints pass `Admissible.constraintsPlainOk`, in the keyed
  experiment (`keyedAdversary`), with the extracted-validity predicate
* `Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes` (base-field tables
  of the extracted stage-1 projections, every zero vanishing on every row in `ZMod p`, lookup
  balance in the field, unique stage-1 tuples), whose `holds` is
  `BatchStatementHoldsFieldPlainBase`;
* `Cryptix.CertiFRI.P3.SetupKeyed.verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base`
  (`P3/SetupKeyedExtractBase.lean`): the same bound for the second of two generated keys, in the
  experiment that generates the root of other fixed traces `T'` first, at `N_T' + Q` adversary
  queries;
* `Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.decodeKey_keyWith`,
  `Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed.keyWith_toPinnedSystem`, `Cryptix.CertiFRI.P3.Wire.Key.wireOk_spec`.

Ix declarations used: `Ix.Cert.MultiStark.Pinned.aiurProfile` (the profile `verifyBatchBytes`
runs on a key) and `Ix.Cert.MultiStark.Pinned.proofMessagesBytes` (the messages a proof carries).

## The system

Two key templates with fixed traces: `kA` (the aggregation key, program `MultiStark::ix_aggr`,
fixed traces `TA`, template system `sysA`) at the internal nodes and `kV` (the IxVM key, `TV`,
`sysV`) at the leaves. A node is the bytes `(vk, claims, proof)`.

* `twoKeySetup`: the key generation, the oracle's root of `TA`, then of `TV`.
* `twoKeyVerifier`: dispatch on the family of the node's key (`familyIdx`), then
  `fixedNodeVerifier` of that family: the node's key is `keyWith k d` with `d` the oracle's root of
  the family's fixed traces, and the pinned byte-level verifier of the profile accepts the node.
* `twoKeyGood`: the validity CertiFRI's extractor provides, `ExtractedFieldPlainBaseValidBytes`
  at the node's key commitment and decoded proof.

## The error

With `NT_A`, `NT_V` the root queries of `TA`, `TV` (`fixedRootQueries`), `NS = NT_A + NT_V`, the
node verifier query bounds `N_A' = NT_A + pinnedBatchQueries`, `N_V'` likewise, `N_D` the
dispatching verifier's (`max N_A' N_V'`), and `keyedBound P sys T Q` the bound of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` at `Q`, the
knowledge error of the dispatching verifier after the key generation at `Q` queries is

`∑ i, twoKeyErr i (NS + (Q + N_D))
  = keyedBound PA sysA TA (NT_A + ((NT_V + (NS + (Q + N_D))) + N_A'))
    + κV (NS + ((NS + (Q + N_D)) + N_V'))`

with `κV = vmKeyedErr`, `κV Q = keyedBound PV sysV TV (NT_A + Q)`, for Ix's verifier.

## The two keys

CertiFRI's keyed theorem bounds the experiment that generates the key first. With two keys one of
them is generated second. The first (the aggregation key) is covered by
`knowledgeSoundAfter_pairSetup`: the generation of the IxVM key is a public computation its
adversary runs. The second is covered by CertiFRI's two-key theorem, whose experiment generates
the root of the aggregation key's fixed traces before the IxVM key's. `twoKey_knowledgeSoundAfter`
takes the second as the statement `VmKeyedBound` (`KeyedKnowledgeBound` with setup `twoKeySetup`
and key `Prod.snd`) with error `κV`; `vmKeyedBound_v6_569` proves it with
`κV = vmKeyedErr = keyedBound PV sysV TV ∘ (NT_A + ·)`, and `ix_knowledgeSoundAfter` uses that.
-/

namespace Ix.Cert.Aggr.RecursionPinned

open Ix.Cert.Aggr.Recursion
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes
  verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base)
open Cryptix.CertiFRI.P3.SetupKeyed
  (verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base)

/-! ## One key -/

/-- The bound of `verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` at
`Q` adversary queries. -/
noncomputable def keyedBound (P : Profile) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (Q : ℕ) : ℝ :=
  let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards
  let NT := fixedRootQueries starkModel sys T
  let SQ := P.bounds.shards * shardQueriesPinnedSponge sys P.bounds.toBounds 32
  let c := P.bounds.shards + 11
  ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) / 2 ^ 128 +
    3 * ((c * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
    ((((NT + Q) + (NT + N) : ℕ) : ℝ) * (((NT + Q) + (NT + N) : ℕ) - 1) +
        ((NT + Q) + (NT + N) : ℕ)) / 2 ^ 256 +
      1 / 2 ^ 256 * ((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) *
        (((c * ((NT + Q) + (NT + N)) : ℕ) : ℝ) + 1) / 2

/-- The query bound of CertiFRI's computation of `fixedCheckOf`: the root of the fixed traces,
then the pinned batch check. -/
noncomputable def nodeQueries (P : Profile) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) : ℕ :=
  fixedRootQueries starkModel sys T +
    ByteQueries.pinnedBatchQueries sys.fri.numQueries P.bounds.shards

/-- The validity of a node of the family `k₀`: the family CertiFRI extracts from the log at the
node's key commitment and decoded proof has base-field tables satisfying the plain field statement,
and its stage-1 tuples are determined by the log (`ExtractedFieldPlainBaseValidBytes` at
`θ = 569 / 1024`). -/
def keyGood (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest) (T : FixedTrace Goldilocks)
    (l : Log ByteAns) (n : ByteNode) : Prop :=
  ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l (familyDigest k₀ n.1)
    (pinnedBatchOf n.2.2)

/-- **CertiFRI's keyed knowledge theorem as a `KeyedKnowledgeBound`.** -/
theorem keyedKnowledgeBound_v6_569 {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) (nodeQueries P sys T) verifyM),
      KeyedKnowledgeBound (keygenRoot sys T) (fun d => encodeKey (keyWith k₀ d))
        (RomVerifier.ofComputes hv) (fun d (st : ByteStmt) => (d, pinnedBatchOf st.2.2))
        (fun G d (st : ByteStmt) =>
          P.verifyBytesPinnedOf G (encodeKey (keyWith k₀ d)) st.1 st.2.1 st.2.2 = true)
        (fun l d (st : ByteStmt) => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds
          (569 / 1024) l d (pinnedBatchOf st.2.2))
        (keyedBound P sys T) := by
  obtain ⟨verifyM, hv, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base hw hck hks hT hma
      hbl hqn hqpow hcpow hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, h⟩

/-- **Knowledge soundness of the node verifier of one generated key**, after its own key
generation, with error `Q ↦ keyedBound P sys T (NT + (Q + N'))`. -/
theorem knowledgeSoundAfter_keyed_v6_569 {P : Profile} {k₀ : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} (msgsOf : ByteArray → ByteArray)
    (hw : k₀.wireOk = true) (hck : (keyWith k₀ default).check = true)
    (hks : (keyWith k₀ default).toPinnedSystem = some sys) (hT : fixedTraceOk sys T = true)
    (hma : P.multiArity = false) (hbl : P.fri.logBlowup = 2) (hqn : 128 ≤ P.fri.numQueries)
    (hqpow : P.fri.queryPowBits = 20) (hcpow : P.fri.commitPowBits ≤ 64)
    (hadm : sys.admissible = true)
    (hpinOk : Admissible.pinningOk Goldilocks.order 3 5 P.bounds sys = true)
    (hmainOk : Admissible.mainWidthOk sys = true)
    (hplainC : Admissible.constraintsPlainOk sys = true) (s₀ : Digest) :
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) (nodeQueries P sys T) verifyM),
      KnowledgeSoundAfter (keygenRoot sys T) (fixedNodeVerifier P k₀ msgsOf hv)
        (keyGood P k₀ sys T)
        fun Q => keyedBound P sys T
          (fixedRootQueries starkModel sys T + (Q + nodeQueries P sys T)) := by
  obtain ⟨verifyM, hv, h⟩ := keyedKnowledgeBound_v6_569 hw hck hks hT hma hbl hqn hqpow hcpow
    hadm hpinOk hmainOk hplainC s₀
  exact ⟨verifyM, hv, knowledgeSoundAfter_fixedNode P k₀ msgsOf hv
    (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hck)
    (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hks) (queryBound_keygenRootComp .v6Batch sys T)
    (fun d => d) (fun _ _ hk => rootIs_keygenRoot hk) h⟩

/-! ## Two keys -/

/-- The key generation of the tree: the root of the aggregation key's fixed traces, then the root
of the IxVM key's. -/
noncomputable def twoKeySetup (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) :
    OracleComp ByteAns (Digest × Digest) :=
  pairSetup (keygenRoot sysA TA) (keygenRoot sysV TV)

/-- The family of the node's key: `true` for the aggregation template `kA`, `false` for the IxVM
template `kV`, none otherwise. -/
noncomputable def familyIdx (kA kV : Key) (n : ByteNode) : Option Bool :=
  @ite _ (∃ d, n.1 = encodeKey (keyWith kA d)) (Classical.propDecidable _) (some true)
    (@ite _ (∃ d, n.1 = encodeKey (keyWith kV d)) (Classical.propDecidable _) (some false) none)

/-- The node verifiers of the two families: `true` the aggregation key's, `false` the IxVM
key's. -/
noncomputable def twoKeyVerifiers (PA PV : Profile) (kA kV : Key) (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV) :
    Bool → RomVerifier ByteAns ByteNode := fun b =>
  bif b then fixedNodeVerifier PA kA msgsOf hvA else fixedNodeVerifier PV kV msgsOf hvV

/-- The validity of the nodes of the two families. -/
def twoKeyGoods (PA PV : Profile) (kA kV : Key) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) : Bool → Log ByteAns → ByteNode → Prop := fun b =>
  bif b then keyGood PA kA sysA TA else keyGood PV kV sysV TV

/-- **The verifier of the tree**: the node verifier of the family of the node's key. -/
noncomputable def twoKeyVerifier (PA PV : Profile) (kA kV : Key) (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV) :
    RomVerifier ByteAns ByteNode :=
  RomVerifier.dispatch (familyIdx kA kV) (twoKeyVerifiers PA PV kA kV msgsOf hvA hvV)

/-- The validity of the tree's nodes: that of the family of the node's key. -/
def twoKeyGood (PA PV : Profile) (kA kV : Key) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) : Log ByteAns → ByteNode → Prop :=
  dispatchGood (familyIdx kA kV) (twoKeyGoods PA PV kA kV sysA sysV TA TV)

/-- The recursive system of the tree, with the children and circuit hash tables of the
aggregation circuit. -/
noncomputable def twoKeyRecSystem (PA PV : Profile) (kA kV : Key) (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode where
  verifier := twoKeyVerifier PA PV kA kV msgsOf hvA hvV
  Good := twoKeyGood PA PV kA kV sysA sysV TA TV
  children := children
  calls := calls

/-- **A node the tree's verifier accepts passes Ix's batch policy** for the template of its
family: the aggregation template `kA` for a node of the aggregation family, the IxVM template `kV`
for a node of the IxVM family. The verifier's gate checks it (`familyGate`), so no hypothesis
about the tree's accepted nodes ranges over a node outside the policy. -/
theorem batchPolicyOk_of_twoKey_accepts {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (h : Accepts (twoKeyVerifier PA PV kA kV msgsOf hvA hvV) l n) :
    (familyIdx kA kV n = some true →
      Ix.Cert.MultiStark.Pinned.batchPolicyOk kA (msgsOf n.2.2) n.2.2 = true) ∧
    (familyIdx kA kV n = some false →
      Ix.Cert.MultiStark.Pinned.batchPolicyOk kV (msgsOf n.2.2) n.2.2 = true) := by
  obtain ⟨G, -, hv⟩ := h
  refine ⟨fun hi => ?_, fun hi => ?_⟩
  · simp only [twoKeyVerifier, RomVerifier.dispatch, hi, Option.elim, twoKeyVerifiers,
      Bool.cond_true, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
    exact hv.2.2.2
  · simp only [twoKeyVerifier, RomVerifier.dispatch, hi, Option.elim, twoKeyVerifiers,
      Bool.cond_false, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
    exact hv.2.2.2

/-- **Negative control.** The tree's verifier accepts, from no log, no node of the IxVM family
that fails Ix's batch policy. -/
theorem not_accepts_twoKey_of_policy {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode} (hi : familyIdx kA kV n = some false)
    (hpol : Ix.Cert.MultiStark.Pinned.batchPolicyOk kV (msgsOf n.2.2) n.2.2 = false) :
    ¬ Accepts (twoKeyVerifier PA PV kA kV msgsOf hvA hvV) l n := fun h => by
  rw [(batchPolicyOk_of_twoKey_accepts h).2 hi] at hpol
  cases hpol

/-- The knowledge errors of the two families after `twoKeySetup` at `Q` queries: for the
aggregation key, CertiFRI's bound after the generation of the IxVM key is absorbed into the
adversary (`knowledgeSoundAfter_pairSetup`); for the IxVM key, `κV` after the whole key
generation. -/
noncomputable def twoKeyErr (PA PV : Profile) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (κV : ℕ → ℝ) : Bool → ℕ → ℝ := fun b =>
  bif b
    then fun Q => keyedBound PA sysA TA (fixedRootQueries starkModel sysA TA +
      ((fixedRootQueries starkModel sysV TV + Q) + nodeQueries PA sysA TA))
    else fun Q => κV ((fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) +
      (Q + nodeQueries PV sysV TV))

/-- **The keyed bound for the IxVM key generated second**: the statement of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` for the template
`kV`, in the experiment that runs `twoKeySetup` (the aggregation key's generation, then the IxVM key's) before
the adversary, with error `κV`. -/
def VmKeyedBound (PV : Profile) (kV : Key) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (κV : ℕ → ℝ) : Prop :=
  ∃ (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) (nodeQueries PV sysV TV) vV),
    KeyedKnowledgeBound (twoKeySetup sysA TA sysV TV) (fun k => encodeKey (keyWith kV k.2))
      (RomVerifier.ofComputes hvV) (fun k (st : ByteStmt) => (k.2, pinnedBatchOf st.2.2))
      (fun G k (st : ByteStmt) =>
        PV.verifyBytesPinnedOf G (encodeKey (keyWith kV k.2)) st.1 st.2.1 st.2.2 = true)
      (fun l k (st : ByteStmt) => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds
        (569 / 1024) l k.2 (pinnedBatchOf st.2.2))
      κV

/-- The error of the IxVM key generated second at `Q` adversary queries: the keyed bound of its
template with the root queries of the aggregation key's fixed traces added to the adversary's. -/
noncomputable def vmKeyedErr (PV : Profile) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (Q : ℕ) : ℝ :=
  keyedBound PV sysV TV (fixedRootQueries starkModel sysA TA + Q)

/-- **CertiFRI's two-key theorem as `VmKeyedBound`**, under the hypotheses of
`verifyBytesPinned_knowledgeField_v6_569_keyed_checked_unique_plain_field_base` for the IxVM
template. -/
theorem vmKeyedBound_v6_569 {PV : Profile} {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2) (hqnV : 128 ≤ PV.fri.numQueries)
    (hqpowV : PV.fri.queryPowBits = 20) (hcpowV : PV.fri.commitPowBits ≤ 64)
    (hadmV : sysV.admissible = true)
    (hpinOkV : Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainOkV : Admissible.mainWidthOk sysV = true)
    (hplainCV : Admissible.constraintsPlainOk sysV = true) (s₀ : Digest) :
    VmKeyedBound PV kV sysA sysV TA TV (vmKeyedErr PV sysA sysV TA TV) := by
  obtain ⟨vV, hvV, h⟩ :=
    verifyBytesPinned_knowledgeField_v6_569_twoKey_checked_unique_plain_field_base hwV hckV hksV
      hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀ sysA TA
  exact ⟨vV, hvV, h⟩

/-- **Knowledge soundness of the two-key verifier.** There are computations of the two node
checks such that the verifier of the tree, which dispatches on the family of the node's key, is
knowledge-sound after the key generation `twoKeySetup`, with the validity of the node's family and
error `Q ↦ ∑ i, twoKeyErr i (NS + (Q + N_D))`, `NS` the query bound of the key generation and
`N_D` that of the dispatching verifier. -/
def TwoKeyKnowledgeBound (PA PV : Profile) (kA kV : Key) (msgsOf : ByteArray → ByteArray)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) (κV : ℕ → ℝ) : Prop :=
  ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) (nodeQueries PA sysA TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) (nodeQueries PV sysV TV) vV),
    KnowledgeSoundAfter (twoKeySetup sysA TA sysV TV) (twoKeyVerifier PA PV kA kV msgsOf hvA hvV)
      (twoKeyGood PA PV kA kV sysA sysV TA TV)
      fun Q => ∑ i, twoKeyErr PA PV sysA sysV TA TV κV i
        ((fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) +
          (Q + (twoKeyVerifier PA PV kA kV msgsOf hvA hvV).queries))

/-- **Knowledge soundness of the two-key verifier of the pinned verifier**, from the hypotheses of
CertiFRI's keyed knowledge theorem for the aggregation template, the hypotheses that make the
IxVM template's keys read back, and CertiFRI's keyed bound for the IxVM key generated second
(`VmKeyedBound`). -/
theorem twoKey_knowledgeSoundAfter {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    (msgsOf : ByteArray → ByteArray)
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hksA : (keyWith kA default).toPinnedSystem = some sysA) (hTA : fixedTraceOk sysA TA = true)
    (hmaA : PA.multiArity = false) (hblA : PA.fri.logBlowup = 2)
    (hqnA : 128 ≤ PA.fri.numQueries) (hqpowA : PA.fri.queryPowBits = 20)
    (hcpowA : PA.fri.commitPowBits ≤ 64) (hadmA : sysA.admissible = true)
    (hpinOkA : Admissible.pinningOk Goldilocks.order 3 5 PA.bounds sysA = true)
    (hmainOkA : Admissible.mainWidthOk sysA = true)
    (hplainCA : Admissible.constraintsPlainOk sysA = true) (s₀ : Digest)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) {κV : ℕ → ℝ}
    (hVM : VmKeyedBound PV kV sysA sysV TA TV κV) :
    TwoKeyKnowledgeBound PA PV kA kV msgsOf sysA sysV TA TV κV := by
  obtain ⟨vA, hvA, hKA⟩ := keyedKnowledgeBound_v6_569 hwA hckA hksA hTA hmaA hblA hqnA hqpowA
    hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hKV⟩ := hVM
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  have hSA : (keygenRoot sysA TA).QueryBound (fixedRootQueries starkModel sysA TA) :=
    queryBound_keygenRootComp .v6Batch sysA TA
  have hSV : (keygenRoot sysV TV).QueryBound (fixedRootQueries starkModel sysV TV) :=
    queryBound_keygenRootComp .v6Batch sysV TV
  have hS : (twoKeySetup sysA TA sysV TV).QueryBound
      (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) :=
    queryBound_pairSetup hSA hSV
  have hA : KnowledgeSoundAfter (twoKeySetup sysA TA sysV TV)
      (twoKeyVerifiers PA PV kA kV msgsOf hvA hvV true)
      (twoKeyGoods PA PV kA kV sysA sysV TA TV true) (twoKeyErr PA PV sysA sysV TA TV κV true) :=
    knowledgeSoundAfter_pairSetup hSV
      (knowledgeSoundAfter_fixedNode PA kA msgsOf hvA
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hSA (fun d => d)
        (fun _ _ hk => rootIs_keygenRoot hk) hKA)
  have hV : KnowledgeSoundAfter (twoKeySetup sysA TA sysV TV)
      (twoKeyVerifiers PA PV kA kV msgsOf hvA hvV false)
      (twoKeyGoods PA PV kA kV sysA sysV TA TV false) (twoKeyErr PA PV sysA sysV TA TV κV false) :=
    knowledgeSoundAfter_fixedNode PV kV msgsOf hvV
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hS Prod.snd
      (fun _ _ hk => rootIs_pairSetup hk) hKV
  exact knowledgeSoundAfter_dispatch hS (familyIdx kA kV)
    (twoKeyVerifiers PA PV kA kV msgsOf hvA hvV) (twoKeyGoods PA PV kA kV sysA sysV TA TV)
    (twoKeyErr PA PV sysA sysV TA TV κV) fun i => by cases i; exacts [hV, hA]

/-! ## Ix's verifier -/

/-- **The two-key verifier of `Ix.Cert.MultiStark.verifyBatchBytes`**: `twoKey_knowledgeSoundAfter`
at the Aiur profiles of the two keys (`Pinned.aiurProfile`) with the messages a proof carries
(`Pinned.proofMessagesBytes`), the arguments `verifyBatchBytes` passes to the pinned byte-level
verifier (`Pinned.verifyBatchBytes_pinnedOf`), with the IxVM key's bound from CertiFRI's two-key
theorem (`vmKeyedBound_v6_569`). -/
theorem ix_knowledgeSoundAfter {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks}
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hksA : (keyWith kA default).toPinnedSystem = some sysA) (hTA : fixedTraceOk sysA TA = true)
    (hmaA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).multiArity = false)
    (hblA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).fri.logBlowup = 2)
    (hqnA : 128 ≤ (Ix.Cert.MultiStark.Pinned.aiurProfile kA).fri.numQueries)
    (hqpowA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).fri.queryPowBits = 20)
    (hcpowA : (Ix.Cert.MultiStark.Pinned.aiurProfile kA).fri.commitPowBits ≤ 64)
    (hadmA : sysA.admissible = true)
    (hpinOkA : Admissible.pinningOk Goldilocks.order 3 5
      (Ix.Cert.MultiStark.Pinned.aiurProfile kA).bounds sysA = true)
    (hmainOkA : Admissible.mainWidthOk sysA = true)
    (hplainCA : Admissible.constraintsPlainOk sysA = true) (s₀ : Digest)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) (hTV : fixedTraceOk sysV TV = true)
    (hmaV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).multiArity = false)
    (hblV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).fri.logBlowup = 2)
    (hqnV : 128 ≤ (Ix.Cert.MultiStark.Pinned.aiurProfile kV).fri.numQueries)
    (hqpowV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).fri.queryPowBits = 20)
    (hcpowV : (Ix.Cert.MultiStark.Pinned.aiurProfile kV).fri.commitPowBits ≤ 64)
    (hadmV : sysV.admissible = true)
    (hpinOkV : Admissible.pinningOk Goldilocks.order 3 5
      (Ix.Cert.MultiStark.Pinned.aiurProfile kV).bounds sysV = true)
    (hmainOkV : Admissible.mainWidthOk sysV = true)
    (hplainCV : Admissible.constraintsPlainOk sysV = true) :
    TwoKeyKnowledgeBound (Ix.Cert.MultiStark.Pinned.aiurProfile kA)
      (Ix.Cert.MultiStark.Pinned.aiurProfile kV) kA kV Ix.Cert.MultiStark.Pinned.proofMessagesBytes
      sysA sysV TA TV
      (vmKeyedErr (Ix.Cert.MultiStark.Pinned.aiurProfile kV) sysA sysV TA TV) :=
  twoKey_knowledgeSoundAfter _ hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA
    hmainOkA hplainCA s₀ hwV hckV hksV (vmKeyedBound_v6_569 sysA TA hwV hckV hksV hTV hmaV hblV
      hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀)

/-! ## Three keys: mixed `IxVM-A` and `IxVM-C` aggregation trees

An aggregation tree that mixes handwritten `IxVM-A` leaves and compiled `IxVM-C` leaves under a
single aggregation circuit key `kA` dispatches over three verifying-key families: `aggr` (`kA`),
`ixvmA` (`kVA`), and `ixvmC` (`kVC`). The three-key setup generates all three fixed-trace roots
sequentially (`threeKeySetup`), and CertiFRI's simultaneous tight theorem bounds all three key
families at once (in `Ix.Cert.Aggr.MultiStarkAggrPcd`). -/

/-- The three verifying-key families of a mixed `IxVM-A`/`IxVM-C` aggregation tree. -/
inductive MixedKeyId : Type
  | aggr
  | ixvmA
  | ixvmC
  deriving DecidableEq, Repr

instance : Fintype MixedKeyId where
  elems := {.aggr, .ixvmA, .ixvmC}
  complete x := by cases x <;> simp

/-- Three-key setup: generate the fixed-trace root of the aggregation key `kA`, then `IxVM-A`
`kVA`, then `IxVM-C` `kVC`. -/
noncomputable def threeKeySetup
    (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
    (sysVA : System Goldilocks Digest) (TVA : FixedTrace Goldilocks)
    (sysVC : System Goldilocks Digest) (TVC : FixedTrace Goldilocks) :
    OracleComp ByteAns ((Digest × Digest) × Digest) :=
  pairSetup (twoKeySetup sysA TA sysVA TVA) (keygenRoot sysVC TVC)

/-- Key-family dispatcher for a mixed `IxVM-A`/`IxVM-C` tree: `aggr` (`kA`), `ixvmA` (`kVA`),
`ixvmC` (`kVC`), or `none`. -/
noncomputable def threeKeyFamilyIdx (kA kVA kVC : Key) (n : ByteNode) : Option MixedKeyId :=
  @ite _ (∃ d, n.1 = encodeKey (keyWith kA d)) (Classical.propDecidable _) (some .aggr)
    (@ite _ (∃ d, n.1 = encodeKey (keyWith kVA d)) (Classical.propDecidable _) (some .ixvmA)
      (@ite _ (∃ d, n.1 = encodeKey (keyWith kVC d)) (Classical.propDecidable _) (some .ixvmC)
        none))

/-- The node belongs to the aggregation key family in a mixed tree. -/
def IsThreeKeyAggrNode (kA kVA kVC : Key) (n : ByteNode) : Prop :=
  threeKeyFamilyIdx kA kVA kVC n = some .aggr

/-- The node belongs to the handwritten `IxVM-A` leaf family in a mixed tree. -/
def IsThreeKeyVmANode (kA kVA kVC : Key) (n : ByteNode) : Prop :=
  threeKeyFamilyIdx kA kVA kVC n = some .ixvmA

/-- The node belongs to the compiled `IxVM-C` leaf family in a mixed tree. -/
def IsThreeKeyVmCNode (kA kVA kVC : Key) (n : ByteNode) : Prop :=
  threeKeyFamilyIdx kA kVA kVC n = some .ixvmC

/-- The node is a leaf (either `IxVM-A` or `IxVM-C`) in a mixed tree. -/
def IsThreeKeyLeafNode (kA kVA kVC : Key) (n : ByteNode) : Prop :=
  IsThreeKeyVmANode kA kVA kVC n ∨ IsThreeKeyVmCNode kA kVA kVC n

/-- The per-family node verifiers for a mixed `IxVM-A`/`IxVM-C` tree. -/
noncomputable def threeKeyVerifiers (PA PVA PVC : Profile) (kA kVA kVC : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysVA sysVC : System Goldilocks Digest} {TA TVA TVC : FixedTrace Goldilocks}
    {NA NVA NVC : ℕ}
    {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA)
    (hvVA : ComputesByteVerifier (fixedCheckOf PVA kVA sysVA TVA) NVA vVA)
    (hvVC : ComputesByteVerifier (fixedCheckOf PVC kVC sysVC TVC) NVC vVC) :
    MixedKeyId → RomVerifier ByteAns ByteNode
  | .aggr => fixedNodeVerifier PA kA msgsOf hvA
  | .ixvmA => fixedNodeVerifier PVA kVA msgsOf hvVA
  | .ixvmC => fixedNodeVerifier PVC kVC msgsOf hvVC

/-- The per-family validity predicates for a mixed `IxVM-A`/`IxVM-C` tree. -/
def threeKeyGoods (PA PVA PVC : Profile) (kA kVA kVC : Key)
    (sysA sysVA sysVC : System Goldilocks Digest) (TA TVA TVC : FixedTrace Goldilocks) :
    MixedKeyId → Log ByteAns → ByteNode → Prop
  | .aggr => keyGood PA kA sysA TA
  | .ixvmA => keyGood PVA kVA sysVA TVA
  | .ixvmC => keyGood PVC kVC sysVC TVC

/-- **The three-key verifier** for mixed `IxVM-A`/`IxVM-C` aggregation trees. -/
noncomputable def threeKeyVerifier (PA PVA PVC : Profile) (kA kVA kVC : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysVA sysVC : System Goldilocks Digest} {TA TVA TVC : FixedTrace Goldilocks}
    {NA NVA NVC : ℕ}
    {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA)
    (hvVA : ComputesByteVerifier (fixedCheckOf PVA kVA sysVA TVA) NVA vVA)
    (hvVC : ComputesByteVerifier (fixedCheckOf PVC kVC sysVC TVC) NVC vVC) :
    RomVerifier ByteAns ByteNode :=
  RomVerifier.dispatch (threeKeyFamilyIdx kA kVA kVC)
    (threeKeyVerifiers PA PVA PVC kA kVA kVC msgsOf hvA hvVA hvVC)

/-- The validity predicate for a mixed `IxVM-A`/`IxVM-C` tree. -/
def threeKeyGood (PA PVA PVC : Profile) (kA kVA kVC : Key)
    (sysA sysVA sysVC : System Goldilocks Digest) (TA TVA TVC : FixedTrace Goldilocks) :
    Log ByteAns → ByteNode → Prop :=
  dispatchGood (threeKeyFamilyIdx kA kVA kVC)
    (threeKeyGoods PA PVA PVC kA kVA kVC sysA sysVA sysVC TA TVA TVC)

/-- **The three-key recursive system** for mixed `IxVM-A`/`IxVM-C` trees. -/
noncomputable def threeKeyRecSystem (PA PVA PVC : Profile) (kA kVA kVC : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysVA sysVC : System Goldilocks Digest} {TA TVA TVC : FixedTrace Goldilocks}
    {NA NVA NVC : ℕ}
    {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA)
    (hvVA : ComputesByteVerifier (fixedCheckOf PVA kVA sysVA TVA) NVA vVA)
    (hvVC : ComputesByteVerifier (fixedCheckOf PVC kVC sysVC TVC) NVC vVC)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    RecSystem ByteAns ByteNode where
  verifier := threeKeyVerifier PA PVA PVC kA kVA kVC msgsOf hvA hvVA hvVC
  Good := threeKeyGood PA PVA PVC kA kVA kVC sysA sysVA sysVC TA TVA TVC
  children := children
  calls := calls

/-- Every node accepted by `threeKeyVerifier` belongs to one of the three families; outside
`IsThreeKeyLeafNode` it is an aggregation node. -/
theorem isThreeKeyAggrNode_of_accepts_of_not_leaf {PA PVA PVC : Profile} {kA kVA kVC : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysVA sysVC : System Goldilocks Digest} {TA TVA TVC : FixedTrace Goldilocks}
    {NA NVA NVC : ℕ}
    {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvVA : ComputesByteVerifier (fixedCheckOf PVA kVA sysVA TVA) NVA vVA}
    {hvVC : ComputesByteVerifier (fixedCheckOf PVC kVC sysVC TVC) NVC vVC}
    {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (threeKeyVerifier PA PVA PVC kA kVA kVC msgsOf hvA hvVA hvVC) l n)
    (hNL : ¬ IsThreeKeyLeafNode kA kVA kVC n) :
    IsThreeKeyAggrNode kA kVA kVC n := by
  obtain ⟨G, -, hv⟩ := hAcc
  unfold IsThreeKeyAggrNode
  cases hi : threeKeyFamilyIdx kA kVA kVC n with
  | none => exact absurd hv (by simp [threeKeyVerifier, RomVerifier.dispatch, hi])
  | some id =>
    cases id with
    | aggr => rfl
    | ixvmA => exact absurd (Or.inl hi) hNL
    | ixvmC => exact absurd (Or.inr hi) hNL

/-- Every node accepted by `threeKeyVerifier` passes Ix's batch policy for its matched family. -/
theorem batchPolicyOk_of_threeKey_accepts {PA PVA PVC : Profile} {kA kVA kVC : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysVA sysVC : System Goldilocks Digest} {TA TVA TVC : FixedTrace Goldilocks}
    {NA NVA NVC : ℕ}
    {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvVA : ComputesByteVerifier (fixedCheckOf PVA kVA sysVA TVA) NVA vVA}
    {hvVC : ComputesByteVerifier (fixedCheckOf PVC kVC sysVC TVC) NVC vVC}
    {l : Log ByteAns} {n : ByteNode}
    (h : Accepts (threeKeyVerifier PA PVA PVC kA kVA kVC msgsOf hvA hvVA hvVC) l n) :
    (IsThreeKeyAggrNode kA kVA kVC n →
      Ix.Cert.MultiStark.Pinned.batchPolicyOk kA (msgsOf n.2.2) n.2.2 = true) ∧
    (IsThreeKeyVmANode kA kVA kVC n →
      Ix.Cert.MultiStark.Pinned.batchPolicyOk kVA (msgsOf n.2.2) n.2.2 = true) ∧
    (IsThreeKeyVmCNode kA kVA kVC n →
      Ix.Cert.MultiStark.Pinned.batchPolicyOk kVC (msgsOf n.2.2) n.2.2 = true) := by
  obtain ⟨G, -, hv⟩ := h
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · simp only [threeKeyVerifier, RomVerifier.dispatch, IsThreeKeyAggrNode] at hv hi
    rw [hi] at hv
    simp only [Option.elim, threeKeyVerifiers, fixedNodeVerifier, Bool.and_eq_true,
      familyGate, decide_eq_true_eq] at hv
    exact hv.2.2.2
  · simp only [threeKeyVerifier, RomVerifier.dispatch, IsThreeKeyVmANode] at hv hi
    rw [hi] at hv
    simp only [Option.elim, threeKeyVerifiers, fixedNodeVerifier, Bool.and_eq_true,
      familyGate, decide_eq_true_eq] at hv
    exact hv.2.2.2
  · simp only [threeKeyVerifier, RomVerifier.dispatch, IsThreeKeyVmCNode] at hv hi
    rw [hi] at hv
    simp only [Option.elim, threeKeyVerifiers, fixedNodeVerifier, Bool.and_eq_true,
      familyGate, decide_eq_true_eq] at hv
    exact hv.2.2.2

/-- **Negative control:** `threeKeyVerifier` rejects any `IxVM-C` node failing `batchPolicyOk`. -/
theorem not_accepts_threeKey_of_policy {PA PVA PVC : Profile} {kA kVA kVC : Key}
    {msgsOf : ByteArray → ByteArray}
    {sysA sysVA sysVC : System Goldilocks Digest} {TA TVA TVC : FixedTrace Goldilocks}
    {NA NVA NVC : ℕ}
    {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvVA : ComputesByteVerifier (fixedCheckOf PVA kVA sysVA TVA) NVA vVA}
    {hvVC : ComputesByteVerifier (fixedCheckOf PVC kVC sysVC TVC) NVC vVC}
    {l : Log ByteAns} {n : ByteNode} (hi : IsThreeKeyVmCNode kA kVA kVC n)
    (hpol : Ix.Cert.MultiStark.Pinned.batchPolicyOk kVC (msgsOf n.2.2) n.2.2 = false) :
    ¬ Accepts (threeKeyVerifier PA PVA PVC kA kVA kVC msgsOf hvA hvVA hvVC) l n := fun h => by
  rw [(batchPolicyOk_of_threeKey_accepts h).2.2 hi] at hpol
  cases hpol

end Ix.Cert.Aggr.RecursionPinned

/-! ## Mechanical `#guard_msgs` Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.RecursionPinned.isThreeKeyAggrNode_of_accepts_of_not_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPinned.isThreeKeyAggrNode_of_accepts_of_not_leaf

/-- info: 'Ix.Cert.Aggr.RecursionPinned.batchPolicyOk_of_threeKey_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPinned.batchPolicyOk_of_threeKey_accepts

/-- info: 'Ix.Cert.Aggr.RecursionPinned.not_accepts_threeKey_of_policy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.RecursionPinned.not_accepts_threeKey_of_policy
