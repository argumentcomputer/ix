import Ix.Cert.Aggr.RecursionPcdKinds
import Ix.Cert.Aggr.FixedIxvmKey
import Ix.Cert.Aggr.CompiledLeaf
import Ix.Cert.IxVMBridge.CompiledTwoRun
import CertiFriProofs.P3.BitsDischarge
import Ix.Cert.MultiStark.PinnedWeak
import CertiFriProofs.P3.VerifyBytesPinnedWeakExtract

set_option autoImplicit false
set_option exponentiation.threshold 300

/-! # Production Handwritten Aggregator (`MultiStark::ix_aggr` & `FixedIxvmKey`) Arbitrary-Depth Tight PCD Bridge

Bridges the production handwritten 19-shape recursive aggregator — BOTH the dynamic-VK program
`MultiStark.aggregateProgram` AND the fixed-leaf-VK specialization
`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV` — to arbitrary-depth `d` PCD
soundness with:

1. **Tight load-bounded root knowledge error** (`twoKey_rootKnowledge_tight`,
   `∑ i, twoKeyTightErr ... Q W i`) AND **explicit 123-bit root work discharge**
   (`twoKeyTightErr_sum_bits_123`: `work / 2^123 + ∑ k : Fin d, κ k Q`), replacing the loose
   `twoKeyErr` of `RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_depth_by_kind`.
2. **Parametric leaf semantics (`Holds`, `LeafValid`, `TreeFails`)** so BOTH handwritten IxVM
   leaves (`IxVMLink` / `ConsumerFails`) AND compiled `--ixvm-compiled` leaves (`ProgramLink` /
   `CompiledIxVMConsumerFails` / `IxCCAiur` downstream `TreeFails` predicates, including custom
   row caps `LeafFactsWithCap` / `VmChildStatementWithCap`) instantiate the exact same root PCD
   engine without duplicating the two-key CertiFRI setup or root extraction proof.
3. **Program-parametric aggregator execution & witness relations** (`AggregateExecutionRelFor`,
   `AggrWitnessedRelFor`) unifying `MultiStark.aggregateProgram` (with `AggregateProgramAstPinned`)
   and `FixedIxvmKey.aggregateProgramWithIxvmKeyPure` (with `FixedIxvmAggregateProgramAstPinned`,
   including the pinned `2^39` fail-closed `assert_row_budget_fixed` body).

## Main results
- `AggregateExecutionRelFor`, `AggrWitnessedRelFor` (+ exact equalities to `RecursionPcdKinds`).
- `LeafFactsWithCap`, `VmChildStatementWithCap`, `GenericNodeConsumerFails`,
  `CompiledIxVMConsumerFails`.
- `twoKeyTightErr_sum_bits_123`: root-level 123-bit discharge of `min 1 (∑ i, twoKeyTightErr ...)`.
- `parametric_aggr_pcd_depth_tight_core`, `parametric_aggr_pcd_depth_tight_core_capped`: core
  depth-`d` load-bounded parametric PCD engines.
- `handwritten_aggr_parametric_pcd_depth_tight`, `handwritten_aggr_parametric_pcd_depth_bits_123`:
  deployed headlines for `MultiStark.aggregateProgram`.
- `fixed_ixvm_aggr_parametric_pcd_depth_tight`, `fixed_ixvm_aggr_parametric_pcd_depth_bits_123`:
  deployed headlines for `FixedIxvmKey.aggregateProgramWithIxvmKeyPure`.
- Specializations:
  - `handwritten_aggr_compiledIxVM_pcd_depth_tight`, `_bits_123`;
  - `fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123`;
  - `handwritten_ix_aggr_ixvm_pcd_depth_tight`, `_bits_123`;
  - `parametric_childKnowledge_of_closed` (closed-tree non-vacuity control at error `0`). -/

namespace Ix.Cert.Aggr.MultiStarkAggrPcd

open Ix.Cert.Aggr
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdIxTight
open Ix.Cert.Aggr.RecursionPcdDepth Ix.Cert.Aggr.RecursionPcdKinds
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.Pinned Ix.Cert.MultiStarkRefinement
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest8 Consumer2 batchClaimsFp claimFp
  CompiledIxVMExecBounded CompiledIxVMConsumer2Bounded
  compiledExecBounded_of_vmChildStatement compiledConsumer2Bounded_of_vmChildStatements)
open Ix.Cert.ProgramBridge (ProgramLink)
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec.Stark
open CertiFri.P3 CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
  CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.Wire CertiFri.P3.GoldilocksExt3
open CertiFri.P3.TightBound
open CertiFri.Stark (Profile System)

/-! ## 1. Program-parametric execution & witness relations -/

/-- Program-parametric generalization of `RecursionPcdKinds.AggregateExecutionRel`, covering both
`MultiStark.aggregateProgram` and `MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure`. -/
structure AggregateExecutionRelFor {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    (isAggr : ByteNode → Prop) (R : RecSystem ByteAns ByteNode)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) : Prop where
  /-- A node not under the aggregation key has no children. -/
  leaf : ∀ l n, ¬ isAggr n → R.children l n = []
  /-- A valid aggregation witness on an accepted node is an accepting execution of
  `MultiStark::ix_aggr` whose recorded calls relate to the node's children by `execChildren`. -/
  execution : ∀ l n, isAggr n → Accepts R.verifier l n → R.Good l n →
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧ execChildren cs (R.children l n)

/-- Program-parametric generalization of `RecursionPcdKinds.AggrWitnessedRel`: either `n` is an
aggregation node witnessed by an accepting `MultiStark::ix_aggr` execution in `preparedA` whose
recorded calls relate to `cs` via `execChildren`, or `n` is not an aggregation node and `cs = []`. -/
def AggrWitnessedRelFor {prog : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared prog)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) (n : ByteNode) (cs : List ByteNode) : Prop :=
  (IsAggrNode kA kV n ∧ ∃ (value : Aiur.SourceValue Fp)
      (heap : Aiur.Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap calls ∧ execChildren calls cs) ∨
    (¬ IsAggrNode kA kV n ∧ cs = [])

/-- At `prog = MultiStark.aggregateProgram`, `AggregateExecutionRelFor` is equivalent to
`RecursionPcdKinds.AggregateExecutionRel`. -/
theorem aggregateExecutionRelFor_iff_aggregateExecutionRel
    {preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram}
    {isAggr : ByteNode → Prop} {R : RecSystem ByteAns ByteNode}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop} :
    AggregateExecutionRelFor preparedA isAggr R argsOf execChildren ↔
      AggregateExecutionRel preparedA isAggr R argsOf execChildren :=
  ⟨fun h => ⟨h.leaf, h.execution⟩, fun h => ⟨h.leaf, h.execution⟩⟩

/-- At `prog = MultiStark.aggregateProgram`, `AggrWitnessedRelFor` is definitionally equal to
`RecursionPcdKinds.AggrWitnessedRel`. -/
theorem aggrWitnessedRelFor_eq_aggrWitnessedRel
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) :
    AggrWitnessedRelFor preparedA argsOf execChildren kA kV =
      AggrWitnessedRel preparedA argsOf execChildren kA kV :=
  rfl

/-! ## 2. Row-cap leaf facts & generic / compiled-IxVM failure events -/

/-- `LeafFacts` parameterized by an explicit row cap `rowCap` (using `batchRowsOkWithCap rowCap`,
which enforces `rowCap ≤ MAX_BATCH_ROWS = 2^39` and total weighted rows `≤ rowCap`). -/
def LeafFactsWithCap (rowCap : ℕ) (kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (d : Digest8)
    (pre : CertiFri.Stark.BatchPreamble Goldilocks Digest) : Prop :=
  BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod (aiurProfile kV).bounds
      pre ∧
    messagesOk kV pre.headers.size pre.messages = true ∧
    batchRowsOkWithCap rowCap kV pre = true ∧
    (∀ q ∈ shardPairs pre, (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
    batchClaimsFp pre = [claimFp idx d]

/-- `LeafFactsWithCap rowCap` implies `LeafFacts` (since `batchRowsOkWithCap` enforces
`rowCap ≤ MAX_BATCH_ROWS`). -/
theorem leafFacts_of_withCap {rowCap : ℕ} {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} {d : Digest8}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    (h : LeafFactsWithCap rowCap kV sysV TV idx d pre) :
    LeafFacts kV sysV TV idx d pre :=
  ⟨h.1, h.2.1, batchRowsOk_of_withCap h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- At `rowCap = MAX_BATCH_ROWS` (`2^39`), `LeafFactsWithCap` agrees with `LeafFacts`. -/
theorem leafFactsWithCap_max_iff {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} {d : Digest8}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest} :
    LeafFactsWithCap MAX_BATCH_ROWS kV sysV TV idx d pre ↔ LeafFacts kV sysV TV idx d pre := by
  simp only [LeafFactsWithCap, LeafFacts, batchRowsOkWithCap_max]

/-- `VmChildStatement` parameterized by an explicit row cap `rowCap`. -/
def VmChildStatementWithCap (rowCap : ℕ) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (c : ByteNode) : Prop :=
  IsVmNode kA kV c → ∀ d : Digest8, ClaimsFor idx d c.2.1 →
    LeafFactsWithCap rowCap kV sysV TV idx d (pinnedBatchOf c.2.2).batch.preamble

/-- `VmChildStatementWithCap rowCap` implies `VmChildStatement`. -/
theorem vmChildStatement_of_withCap {rowCap : ℕ} {kA kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} {c : ByteNode}
    (h : VmChildStatementWithCap rowCap kA kV sysV TV idx c) :
    VmChildStatement kA kV sysV TV idx c :=
  fun hV d hcl => leafFacts_of_withCap (h hV d hcl)

/-- Generic single-leaf / pair-of-leaves failure event at depth `≤ d` over a tree `children`:
either some `Leaf` node below `n₀` at depth `1 ≤ p.length ≤ d` fails `LeafValid`, or some pair of
`Leaf` nodes below `n₀` at depth `1 ≤ p.length ≤ d` fails `LeafPairValid`. -/
def GenericNodeConsumerFails (Leaf : ByteNode → Prop)
    (LeafValid : ByteNode → Prop) (LeafPairValid : ByteNode → ByteNode → Prop)
    (children : Log ByteAns → ByteNode → List ByteNode) (n₀ : ByteNode) (d : ℕ)
    (l : Log ByteAns) : Prop :=
  (∃ (p : List ℕ) (n : ByteNode), p ≠ [] ∧ p.length ≤ d ∧
      nodeAt children l n₀ p = some n ∧ Leaf n ∧ ¬ LeafValid n) ∨
    (∃ (p₁ p₂ : List ℕ) (n₁ n₂ : ByteNode),
      p₁ ≠ [] ∧ p₁.length ≤ d ∧ nodeAt children l n₀ p₁ = some n₁ ∧ Leaf n₁ ∧
      p₂ ≠ [] ∧ p₂.length ≤ d ∧ nodeAt children l n₀ p₂ = some n₂ ∧ Leaf n₂ ∧
      ¬ LeafPairValid n₁ n₂)

/-- If every node at depth `≤ d` is valid, valid leaves satisfy `LeafValid`, and valid leaf pairs
satisfy `LeafPairValid`, then `GenericNodeConsumerFails` does not occur. -/
theorem not_genericNodeConsumerFails_of_valid {Leaf LeafValid : ByteNode → Prop}
    {LeafPairValid : ByteNode → ByteNode → Prop}
    (hPair : ∀ n₁ n₂, Leaf n₁ → LeafValid n₁ → Leaf n₂ → LeafValid n₂ → LeafPairValid n₁ n₂)
    {Valid : Log ByteAns → ByteNode → Prop} {ch : Log ByteAns → ByteNode → List ByteNode}
    {l : Log ByteAns} {n₀ : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n)
    (hleaf : ∀ l' n, Valid l' n → Leaf n → LeafValid n) :
    ¬ GenericNodeConsumerFails Leaf LeafValid LeafPairValid ch n₀ d l := by
  rintro (⟨p, n, _, hp, hn, hL, hnot⟩ |
    ⟨p₁, p₂, n₁, n₂, _, hp₁, hn₁, hL₁, _, hp₂, hn₂, hL₂, hnot⟩)
  · exact hnot (hleaf l n (hall p n hp hn) hL)
  · exact hnot (hPair n₁ n₂ hL₁ (hleaf l n₁ (hall p₁ n₁ hp₁ hn₁) hL₁)
      hL₂ (hleaf l n₂ (hall p₂ n₂ hp₂ hn₂) hL₂))

/-- Concrete failure event for compiled `--ixvm-compiled` leaves at depth `≤ d` under a
`ProgramLink` `L`: either some compiled leaf fails `CompiledIxVMExecBounded L`, or some binding /
typing pair fails `CompiledIxVMConsumer2Bounded L Qsem`. -/
def CompiledIxVMConsumerFails (kA kV : Key) {source : Aiur.Generic.Source Fp} {entry : String}
    {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {idx : ℕ}
    {argsOf : Digest8 → List (Aiur.SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    (Qsem : Digest8 → Digest8 → Prop)
    (children : Log ByteAns → ByteNode → List ByteNode) (n₀ : ByteNode) (d : ℕ)
    (l : Log ByteAns) : Prop :=
  GenericNodeConsumerFails (IsVmNode kA kV)
    (fun n => ∀ dd : Digest8, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
    (fun nB nA => ∀ dB dA : Digest8, ClaimsFor idx dB nB.2.1 → ClaimsFor idx dA nA.2.1 →
      CompiledIxVMConsumer2Bounded L Qsem dA dB)
    children n₀ d l

/-! ## 3. Core depth-`d` tight load-bounded PCD engine & 123-bit two-key discharge -/

private theorem aiurProfile_shards_le (k : Key) : (aiurProfile k).bounds.shards ≤ 2 ^ 16 := by
  unfold aiurProfile aiurBounds
  cases pinnedBuild k <;> simp [aiurBoundsOf, aiurSizeBounds, Ix.Cert.MultiStark.MAX_BATCH_SHARDS]

private theorem min_one_add_le_add_min_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by
  by_cases ha1 : a ≤ 1
  · by_cases hb1 : b ≤ 1
    · rw [min_eq_right ha1, min_eq_right hb1]
      exact min_le_right 1 (a + b)
    · rw [min_eq_right ha1, min_eq_left (le_of_not_ge hb1)]
      exact (min_le_left 1 (a + b)).trans (by linarith)
  · rw [min_eq_left (le_of_not_ge ha1)]
    have hminb : 0 ≤ min 1 b := le_min (by norm_num) hb
    exact (min_le_left 1 (a + b)).trans (by linarith)

private theorem simBound_nonneg (NT SQ Qc Wc : ℕ) :
    0 ≤ Ix.Cert.Aggr.RecursionPinnedTight.simBound NT SQ Qc Wc := by
  unfold Ix.Cert.Aggr.RecursionPinnedTight.simBound CertiFri.P3.ByteLinkHybrid.hybridLossCost
  have h1 : (0 : ℝ) ≤ ((5 * Qc + SQ : ℕ) : ℝ) / 2 ^ 128 := by positivity
  have h2 : (0 : ℝ) ≤ 3 * ((Wc + Qc * 9 + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 := by positivity
  have hq : (0 : ℝ) ≤ (Qc : ℝ) := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ((Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ)) / 2 ^ 256 := by
    have hsq : (Qc : ℝ) * ((Qc : ℝ) - 1) + (Qc : ℝ) = (Qc : ℝ) ^ 2 := by ring
    rw [hsq]
    positivity
  have h4 : (0 : ℝ) ≤
      1 / 2 ^ 256 * ((Wc + Qc * 9 : ℕ) : ℝ) * (((Wc + Qc * 9 : ℕ) : ℝ) + 1) / 2 := by
    positivity
  linarith

private theorem twoKeyTightErr_nonneg (PA PV : Profile) (sysA sysV : System Goldilocks Digest)
    (TA TV : FixedTrace Goldilocks) (NS ND Q : ℕ) (W : Bool → ℕ) (b : Bool) :
    0 ≤ twoKeyTightErr PA PV sysA sysV TA TV NS ND Q W b := by
  unfold twoKeyTightErr keyTightErr
  exact simBound_nonneg _ _ _ _

/-- **Root-level 123-bit discharge for `twoKeyTightErr`**: on any two deployed imported pinned
Aiur keys `(kA, sysA, TA)` and `(kV, sysV, TV)` with `R := twoKeyRecSystem ...` and
`NS := fixedRootQueries sysA' TA + fixedRootQueries sysV' TV`, the capped two-key root error is at
most `((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2^123`. -/
theorem twoKeyTightErr_sum_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (Q : ℕ) (W : Bool → ℕ) :
    let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV children calls
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    min 1 (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W i) ≤
      (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, -, hksA, hTA, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, -, hksV, hTV, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkV' htsV
  have hSA : (aiurProfile kA).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kA
  have hSV : (aiurProfile kV).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kV
  have hNTA : fixedRootQueries starkModel (sysA.withFixedCommit default) TA ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTA
  have hNTV : fixedRootQueries starkModel (sysV.withFixedCommit default) TV ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTV
  have hqA : (sysA.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwA hksA
  have hqV : (sysV.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwV hksV
  set R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    hvA hvV children calls
  set NTA := fixedRootQueries starkModel (sysA.withFixedCommit default) TA
  set NTV := fixedRootQueries starkModel (sysV.withFixedCommit default) TV
  set NA := ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
    (aiurProfile kA).bounds.shards
  set NV := ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
    (aiurProfile kV).bounds.shards
  set NS := NTA + NTV
  set ND := R.verifier.queries
  have hND_eq : ND = max (NTA + NA) (NTV + NV) := by
    change Finset.univ.sup (fun b : Bool =>
      (twoKeyVerifiers (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV b).queries) = _
    have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
    rw [huniv, Finset.sup_insert, Finset.sup_singleton]
    simp only [twoKeyVerifiers, fixedNodeVerifier, nodeQueries, NTA, NTV, NA, NV]
    rfl
  have hNA_le : NA ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NA = ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
      (aiurProfile kA).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSA (by omega)) 2304
  have hNV_le : NV ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NV = ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
      (aiurProfile kV).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSV (by omega)) 2304
  have hB : NS + ND ≤ 2 ^ 48 := by
    rw [hND_eq]
    omega
  have hSQA : (aiurProfile kA).bounds.shards *
      shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysA.withFixedCommit default) (aiurProfile kA).bounds NTA hSA
    have hle : NTA + (NTA + NA) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hSQV : (aiurProfile kV).bounds.shards *
      shardQueriesPinnedSponge (sysV.withFixedCommit default) (aiurProfile kV).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysV.withFixedCommit default) (aiurProfile kV).bounds NTV hSV
    have hle : NTV + (NTV + NV) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hA124 : min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W true) ≤
      (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kA).bounds.shards NTA
      ((aiurProfile kA).bounds.shards *
        shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32)
      NS ND Q (W true) hSA hB (by omega) hSQA
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W true ≤ (NS + Q) + ND + max (W true) (W false))
  have hV124 : min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W false) ≤
      (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kV).bounds.shards NTV
      ((aiurProfile kV).bounds.shards *
        shardQueriesPinnedSponge (sysV.withFixedCommit default) (aiurProfile kV).bounds.toBounds 32)
      NS ND Q (W false) hSV hB (by omega) hSQV
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W false ≤ (NS + Q) + ND + max (W true) (W false))
  have hsum : (∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W i) =
      twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W true +
      twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W false := by
    rw [Fintype.sum_bool]
  change min 1 (∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W i) ≤
    (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123
  rw [hsum]
  exact (min_one_add_le_add_min_one
      (twoKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ true)
      (twoKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ false)).trans
    (add_div_two_pow_124_le_123 hA124 hV124)

/-- **Core arbitrary-depth `d` tight load-bounded parametric PCD engine (capped root error)**:
combines `RootKnowledgeAfterLoad` (with `min 1 (κ₀ Q W)` via `prob_le_one`) and
`ChildKnowledgeAfter` for ANY aggregator program `prog` (`AggrWitnessedRelFor`), ANY leaf
predicate `Holds → LeafValid`, and ANY tree failure event `TreeFails` ruled out by all-valid trees
whose inner nodes satisfy `AggrWitnessedRelFor` and whose leaves have no children. -/
theorem parametric_aggr_pcd_depth_tight_core_capped {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K ι : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {wt : ι → DomainSep.KeyedInput → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} {κ : ℕ → ℕ → ℝ}
    {Holds LeafValid : ByteNode → Prop}
    (h₀ : RootKnowledgeAfterLoad setup
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR) wt κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) Holds
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ)
    (hLeaf : ∀ n, IsVmNode kA kV n → Holds n → LeafValid n)
    (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (Valid : Log ByteAns → ByteNode → Prop)
        (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
      (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
      (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
      (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
      (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
      ¬ TreeFails ch n₀ d l)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root)
    {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (ch : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
      (∀ l n, Accepts (twoKeyVerifier PA PV kA kV proofMessagesBytes hvA hvV) l n →
        (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR).Good l n →
        ¬ IsVmNode kA kV n → ch l n = childrenR l n) ∧
      (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
      prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
        (experiment (twoKeyVerifier PA PV kA kV proofMessagesBytes hvA hvV)
          (afterSetup setup adv) root) [] ≤
        min 1 (κ₀ Q W) + ∑ k : Fin d, κ k Q := by
  set R := twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  have hRootCap :
      prob (fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
        (experiment R.verifier (afterSetup setup adv) root) [] ≤ min 1 (κ₀ Q W) :=
    le_min (prob_le_one _ _ _) (h₀ A adv Q W hQ root hW)
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m)
    fun r l hr ⟨hacc, hF⟩ => ?_).trans
      (add_le_add hRootCap (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact hNotFails Valid (pruneLeaves (IsVmNode kA kV) ch) l (root r.1)
      (fun p n hp hm => hall p hp n (nodeAt_pruneLeaves hm))
      (fun l' n hv hV => hLeaf n hV (hleaf l' n hv hV))
      (fun l' n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l' n hv hL)
      (fun l' n hL => pruneLeaves_of_leaf hL)
      hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **Core arbitrary-depth `d` tight load-bounded parametric PCD engine (uncapped `κ₀ Q W` form)**. -/
theorem parametric_aggr_pcd_depth_tight_core {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K ι : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {wt : ι → DomainSep.KeyedInput → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} {κ : ℕ → ℕ → ℝ}
    {Holds LeafValid : ByteNode → Prop}
    (h₀ : RootKnowledgeAfterLoad setup
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR) wt κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) Holds
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ)
    (hLeaf : ∀ n, IsVmNode kA kV n → Holds n → LeafValid n)
    (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (Valid : Log ByteAns → ByteNode → Prop)
        (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
      (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
      (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
      (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
      (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
      ¬ TreeFails ch n₀ d l)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root)
    {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (ch : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
      (∀ l n, Accepts (twoKeyVerifier PA PV kA kV proofMessagesBytes hvA hvV) l n →
        (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR).Good l n →
        ¬ IsVmNode kA kV n → ch l n = childrenR l n) ∧
      (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
      prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
        (experiment (twoKeyVerifier PA PV kA kV proofMessagesBytes hvA hvV)
          (afterSetup setup adv) root) [] ≤
        κ₀ Q W + ∑ k : Fin d, κ k Q := by
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    parametric_aggr_pcd_depth_tight_core_capped h₀ hK hLeaf TreeFails d hNotFails adv hQ root hcl hW
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add (min_le_right 1 (κ₀ Q W)) le_rfl)⟩

/-! ## 4. Deployed Production Handwritten Aggregator Headlines -/

/-- **General deployed two-key arbitrary-depth tight PCD engine** for any aggregator program
`prog : Aiur.Modules.Program Fp`, with both tight (`∑ i, twoKeyTightErr ...`) and capped
(`min 1 (∑ i, twoKeyTightErr ...)`) root error available. -/
private theorem deployed_parametric_pcd_depth_tight_capped {prog : Aiur.Modules.Program Fp}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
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
      ∀ (preparedA : Aiur.Modules.Prepared prog)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              min 1 (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
                (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
                NS R.verifier.queries Q W i) + ∑ k : Fin d, κ k Q := by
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
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight proofMessagesBytes hwA hckA hksA hTA
    hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV
    hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW _
  exact parametric_aggr_pcd_depth_tight_core_capped (H children calls) hK hLeaf TreeFails d
    hNotFails adv hQ root hcl hW

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) arbitrary-depth tight PCD**:
pins BOTH `AggregateProgramAstPinned MultiStark.aggregateProgram = true` and
`RecursionVerifierAstPinned MultiStark.recursionProgram = true`, bridges `verifyBatchBytes vkA`,
and delivers arbitrary-depth `d` parametric-leaf PCD with CertiFRI's tight load-bounded two-key
root error `∑ i, twoKeyTightErr ... Q W i + ∑ k : Fin d, κ k Q`. -/
theorem handwritten_aggr_parametric_pcd_depth_tight
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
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
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
                (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
                NS R.verifier.queries Q W i) + ∑ k : Fin d, κ k Q := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    deployed_parametric_pcd_depth_tight_capped (prog := MultiStark.aggregateProgram)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgram_ast_pinned, recursionProgram_ast_pinned, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW NS
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    hmain preparedA argsOf execChildren children calls Class Holds LeafValid κ hK hLeaf TreeFails
      d hNotFails A adv Q hQ root hcl W hW
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add (min_le_right 1 _) le_rfl)⟩

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) arbitrary-depth 123-bit PCD**:
discharges the two-key root error to `((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2^123`
via `twoKeyTightErr_sum_bits_123`. -/
theorem handwritten_aggr_parametric_pcd_depth_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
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
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    deployed_parametric_pcd_depth_tight_capped (prog := MultiStark.aggregateProgram)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgram_ast_pinned, recursionProgram_ast_pinned, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW NS
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    hmain preparedA argsOf execChildren children calls Class Holds LeafValid κ hK hLeaf TreeFails
      d hNotFails A adv Q hQ root hcl W hW
  have h123 := twoKeyTightErr_sum_bits_123 hdecA hchkA hsA hdecV hchkV hsV hvA hvV children calls Q W
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add h123 le_rfl)⟩

/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure`)
arbitrary-depth tight PCD**: pins BOTH `FixedIxvmAggregateProgramAstPinned progA = true` (including
the `2^39` fail-closed `assert_row_budget_fixed` body) and
`RecursionVerifierAstPinned MultiStark.recursionProgram = true`. -/
theorem fixed_ixvm_aggr_parametric_pcd_depth_tight
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    FixedIxvmAggregateProgramAstPinned progA = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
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
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
                (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
                NS R.verifier.queries Q W i) + ∑ k : Fin d, κ k Q := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    deployed_parametric_pcd_depth_tight_capped (prog := progA)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgramWithIxvmKeyPure_ast_pinned hprog, recursionProgram_ast_pinned,
    hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW NS
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    hmain preparedA argsOf execChildren children calls Class Holds LeafValid κ hK hLeaf TreeFails
      d hNotFails A adv Q hQ root hcl W hW
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add (min_le_right 1 _) le_rfl)⟩

/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure`)
arbitrary-depth 123-bit PCD**. -/
theorem fixed_ixvm_aggr_parametric_pcd_depth_bits_123
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    FixedIxvmAggregateProgramAstPinned progA = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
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
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    deployed_parametric_pcd_depth_tight_capped (prog := progA)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgramWithIxvmKeyPure_ast_pinned hprog, recursionProgram_ast_pinned,
    hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW NS
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    hmain preparedA argsOf execChildren children calls Class Holds LeafValid κ hK hLeaf TreeFails
      d hNotFails A adv Q hQ root hcl W hW
  have h123 := twoKeyTightErr_sum_bits_123 hdecA hchkA hsA hdecV hchkV hsV hvA hvV children calls Q W
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add h123 le_rfl)⟩

/-! ## 5. Concrete Specializations: Compiled IxVM Leaves, Handwritten IxVM Leaves & Closed Control -/

/-- **Production Handwritten `MultiStark::ix_aggr` × Compiled `--ixvm-compiled` Leaves (123-bit,
arbitrary depth `d`, explicit `rowCap`):** composes `handwritten_aggr_parametric_pcd_depth_bits_123`
with `CompiledTwoRun` (`CompiledIxVMExecBounded` / `CompiledIxVMConsumer2Bounded`). -/
theorem handwritten_aggr_compiledIxVM_pcd_depth_bits_123
    {source : Aiur.Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {idx rowCap : ℕ} {argsOfV : Digest8 → List (Aiur.SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOfV (fun d => List.ofFn d))
    {Qsem : Digest8 → Digest8 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMExecBounded L dB → CompiledIxVMExecBounded L dA → Qsem dA dB)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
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
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idx)
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                CompiledIxVMConsumerFails kA kV L Qsem ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, hmain⟩ :=
    handwritten_aggr_parametric_pcd_depth_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idx)
    (fun n => ∀ dd : Digest8, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
    κ hK
    (fun n hV hvm dd hcl => compiledExecBounded_of_vmChildStatement L
      (vmChildStatement_of_withCap hvm) hV hcl)
    (CompiledIxVMConsumerFails kA kV L Qsem) d
    (fun Valid ch l n₀ hall hleaf _ _ =>
      not_genericNodeConsumerFails_of_valid
        (fun nB nA _ hB _ hA dB dA hclB hclA =>
          ⟨hB dB hclB, hA dA hclA, hQsem dA dB (hB dB hclB) (hA dA hclA)⟩)
        hall hleaf)
    A adv Q hQ root hcl W hW

/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure`)
× Compiled `--ixvm-compiled` Leaves (123-bit, arbitrary depth `d`, explicit `rowCap`)**. -/
theorem fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123
    {source : Aiur.Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {idx rowCap : ℕ} {argsOfV : Digest8 → List (Aiur.SourceValue Fp)}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (L : ProgramLink source entry kV sysV TV idx argsOfV (fun d => List.ofFn d))
    {Qsem : Digest8 → Digest8 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMExecBounded L dB → CompiledIxVMExecBounded L dA → Qsem dA dB)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    FixedIxvmAggregateProgramAstPinned progA = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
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
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idx)
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                CompiledIxVMConsumerFails kA kV L Qsem ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, hmain⟩ :=
    fixed_ixvm_aggr_parametric_pcd_depth_bits_123 hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idx)
    (fun n => ∀ dd : Digest8, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
    κ hK
    (fun n hV hvm dd hcl => compiledExecBounded_of_vmChildStatement L
      (vmChildStatement_of_withCap hvm) hV hcl)
    (CompiledIxVMConsumerFails kA kV L Qsem) d
    (fun Valid ch l n₀ hall hleaf _ _ =>
      not_genericNodeConsumerFails_of_valid
        (fun nB nA _ hB _ hA dB dA hclB hclA =>
          ⟨hB dB hclB, hA dA hclA, hQsem dA dB (hB dB hclB) (hA dA hclA)⟩)
        hall hleaf)
    A adv Q hQ root hcl W hW

/-- **Handwritten `MultiStark::ix_aggr` × Handwritten IxVM Leaves (123-bit, arbitrary depth `d`)**:
upgrades `RecursionPcdKinds.ix_aggregation_consumer_sound_pcd_depth_by_kind` from the loose
`twoKeyErr` root bound to the tight 123-bit load-bounded root error. -/
theorem handwritten_ix_aggr_ixvm_pcd_depth_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idx) (s₀ : Digest) :
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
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
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, hmain⟩ :=
    handwritten_aggr_parametric_pcd_depth_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatement kA kV sysV TV idx) (VmChildStatement kA kV sysV TV idx) κ hK
    (fun _ _ h => h) (ConsumerFails kA kV idx) d
    (fun Valid ch l n₀ hall hleaf _ _ => by
      rintro (⟨p, n, dd, _, hp, hn, hV, hcl, hnot⟩ |
        ⟨pB, pA, nB, nA, dB, dA, _, hpB, hnB, hVB, hclB, _, hpA, hnA, hVA, hclA, hnot⟩)
      · exact hnot (consumerHolds_of_leafFacts L (hleaf l n (hall p n hp hn) hV hV dd hcl))
      · exact hnot (consumer2_of_leafFacts L
          (hleaf l nB (hall pB nB hpB hnB) hVB hVB dB hclB)
          (hleaf l nA (hall pA nA hpA hnA) hVA hVA dA hclA)))
    A adv Q hQ root hcl W hW

/-- **Non-vacuity control (closed tree at error `0`)**: under `AggregateExecutionRelFor`, if every
valid leaf satisfies `Holds` and every child of a valid witness is valid, then `ChildKnowledgeAfter`
for `AggrWitnessedRelFor` holds with error `0`. -/
theorem parametric_childKnowledge_of_closed {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    {Holds : ByteNode → Prop}
    (hAgg : AggregateExecutionRelFor preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV children calls) argsOf execChildren)
    (hstmt : ∀ l n,
      Accepts (twoKeyVerifier PA PV kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l n →
        IsVmNode kA kV n → Holds n)
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifier PA PV kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l n →
        ∀ c ∈ children l n,
          Accepts (twoKeyVerifier PA PV kA kV proofMessagesBytes hvA hvV) l c ∧
          (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV children calls)
      Class (IsVmNode kA kV) Holds
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall setup _ Class (IsVmNode kA kV) Holds
    (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) hstmt ?_ hclosed
  intro l n hAcc hG _
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨value, heap, cs, hobs, hch⟩ := hAgg.execution l n hA hAcc hG
    exact Or.inl ⟨hA, value, heap, cs, hobs, hch⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

/-! ### The deterministic part of the hypothesis `ChildKnowledgeAfter` (IX-2)

The headlines of this file assume `ChildKnowledgeAfter` for the two-key tree. By
`Recursion.childKnowledge_iff_extraction` that hypothesis is `ChildExtractionAfter` (the
assumption proper, which says nothing of accepted nodes) together with `AcceptedSound` (a
statement about the tree's verifier with no probability in it). The results below prove the leaf
half of `AcceptedSound` at the shipped row cap `MAX_BATCH_ROWS` and reduce its inner-node half to
`AggregateExecutionRelFor`, so each headline can be read with `ChildExtractionAfter` and
`AggregateExecutionRelFor` in place of `ChildKnowledgeAfter`
(`parametric_childKnowledge_of_extraction_max`). At a row cap below `MAX_BATCH_ROWS` the leaf half
asks more than the verifier checks and is not proved. -/

/-- The inner-node half of the deterministic part, from `AggregateExecutionRelFor`: an accepted
node outside the IxVM family with a valid extracted witness is `AggrWitnessedRelFor` with the
system's children. -/
theorem aggrWitnessedRelFor_of_execution {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    (hAgg : AggregateExecutionRelFor preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV children calls) argsOf execChildren)
    (l : Log ByteAns) (n : ByteNode)
    (hAcc : Accepts (twoKeyVerifier PA PV kA kV proofMessagesBytes hvA hvV) l n)
    (hG : (twoKeyRecSystem PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l n)
    (_ : ¬ IsVmNode kA kV n) :
    AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (children l n) := by
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨value, heap, cs, hobs, hch⟩ := hAgg.execution l n hA hAcc hG
    exact Or.inl ⟨hA, value, heap, cs, hobs, hch⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

/-- **The deterministic part of the hypothesis at the shipped row cap.** On a deployed IxVM key
(`hdecV`, `hchkV`, `hsV`), under `AggregateExecutionRelFor`, `AcceptedSound` holds of the two-key
tree for `VmChildStatementWithCap MAX_BATCH_ROWS` and `AggrWitnessedRelFor`. The leaf half is
proved (`vmChildStatement_of_accepted_good`, through the batch policy the verifier's gate checks);
the inner-node half is `AggregateExecutionRelFor`. -/
theorem parametric_acceptedSound_max {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAgg : AggregateExecutionRelFor preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      argsOf execChildren) :
    AcceptedSound
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) :=
  ⟨fun _ _ hAcc hG _ hV d hcl => leafFactsWithCap_max_iff.mpr
      (vmChildStatement_of_accepted_good hdecV hchkV hsV hAcc hG hV d hcl),
    aggrWitnessedRelFor_of_execution hAgg⟩

/-- **The hypothesis of the headlines from the assumption proper, at the shipped row cap.** On a
deployed IxVM key, `ChildKnowledgeAfter` for `VmChildStatementWithCap MAX_BATCH_ROWS` and
`AggrWitnessedRelFor` follows, at the same errors, from `ChildExtractionAfter` and
`AggregateExecutionRelFor`. Composing this with a headline that assumes `ChildKnowledgeAfter`
gives the headline under the two narrower hypotheses. -/
theorem parametric_childKnowledge_of_extraction_max {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {K : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {κ : ℕ → ℕ → ℝ}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAgg : AggregateExecutionRelFor preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      argsOf execChildren)
    (hE : ChildExtractionAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      Class (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      Class (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ :=
  childKnowledge_of_extraction hE (parametric_acceptedSound_max hdecV hchkV hsV hAgg)

/-- **The hypothesis of the headlines is consistent at the shipped row cap (IX-2).** On a
deployed IxVM key, under `AggregateExecutionRelFor`, `ChildKnowledgeAfter` for
`VmChildStatementWithCap MAX_BATCH_ROWS` and `AggrWitnessedRelFor` holds at error `1` for every
class of adversaries, with no hypothesis on the children of a valid witness and none on the batch
policy. -/
theorem parametric_childKnowledge_one_max {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx : ℕ}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAgg : AggregateExecutionRelFor preparedA (IsAggrNode kA kV)
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      argsOf execChildren) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls)
      Class (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) fun _ _ => 1 :=
  childKnowledge_one_of_acceptedSound setup _ Class
    (parametric_acceptedSound_max hdecV hchkV hsV hAgg)

/-! ### The entry-gated tree (`RecursionPcdDepth.twoKeyEntryRecSystem`)

The engine of the headlines for any recursive system on byte nodes, and the deterministic part of
the entry-gated tree for the program-parametric relation. With these, a headline for the
entry-gated tree is the headline's own derivation run on `parametric_aggr_pcd_depth_tight_core_capped_of`
with the root error transferred by `RootKnowledgeAfterLoad.gate`. -/

/-- **The core engine for any recursive system on byte nodes.**
`parametric_aggr_pcd_depth_tight_core_capped` with the system as a parameter: its proof reads the
verifier only through acceptance of the root, so it holds of every system, in particular of the
entry-gated tree. -/
theorem parametric_aggr_pcd_depth_tight_core_capped_of {R : RecSystem ByteAns ByteNode}
    {kA kV : Key}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {K ι : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {wt : ι → DomainSep.KeyedInput → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} {κ : ℕ → ℕ → ℝ}
    {Holds LeafValid : ByteNode → Prop}
    (h₀ : RootKnowledgeAfterLoad setup R wt κ₀)
    (hK : ChildKnowledgeAfter setup R
      Class (IsVmNode kA kV) Holds
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ)
    (hLeaf : ∀ n, IsVmNode kA kV n → Holds n → LeafValid n)
    (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (Valid : Log ByteAns → ByteNode → Prop)
        (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
      (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
      (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
      (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
      (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
      ¬ TreeFails ch n₀ d l)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root)
    {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (ch : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
      (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n →
        ch l n = R.children l n) ∧
      (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
      prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
        (experiment R.verifier (afterSetup setup adv) root) [] ≤
        min 1 (κ₀ Q W) + ∑ k : Fin d, κ k Q := by
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  have hRootCap :
      prob (fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
        (experiment R.verifier (afterSetup setup adv) root) [] ≤ min 1 (κ₀ Q W) :=
    le_min (prob_le_one _ _ _) (h₀ A adv Q W hQ root hW)
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m)
    fun r l hr ⟨hacc, hF⟩ => ?_).trans
      (add_le_add hRootCap (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact hNotFails Valid (pruneLeaves (IsVmNode kA kV) ch) l (root r.1)
      (fun p n hp hm => hall p hp n (nodeAt_pruneLeaves hm))
      (fun l' n hv hV => hLeaf n hV (hleaf l' n hv hV))
      (fun l' n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l' n hv hL)
      (fun l' n hL => pruneLeaves_of_leaf hL)
      hF
  · exact Or.inl ⟨hacc, hG⟩

/-- **The deterministic part of the entry-gated tree at the shipped row cap.** On a deployed IxVM
key, `AcceptedSound` holds of `twoKeyEntryRecSystem` for `VmChildStatementWithCap MAX_BATCH_ROWS`
and `AggrWitnessedRelFor`, given the execution of the accepted aggregation nodes *that carry the
entry claim* (`hexec`). The leaf half is proved; an accepted node is in one of the two key
families. Compare `parametric_acceptedSound_max`, whose premise `AggregateExecutionRelFor` asks an
execution of every accepted aggregation node, with or without an entry claim. -/
theorem parametric_entry_acceptedSound_max {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns} {idx idxA : ℕ}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hexec : ∀ l n,
      Accepts (twoKeyVerifier PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV children calls).Good
        l n → IsAggrNode kA kV n → entryClaimOk idxA n = true →
      ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
        (cs : List (Aiur.Generic.SourceSemantics.Call Fp)),
        preparedA.ObsFn ixAggrEntry (argsOf n.2.1) value heap cs ∧
          execChildren cs (children l n)) :
    AcceptedSound
      (twoKeyEntryRecSystem PA (aiurProfile kV) kA kV proofMessagesBytes idxA hvA hvV children
        calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) := by
  unfold twoKeyEntryRecSystem
  exact acceptedSound_gate_iff.mpr
    ⟨fun _ _ hAcc _ hG _ hV d hcl => leafFactsWithCap_max_iff.mpr
        (vmChildStatement_of_accepted_good hdecV hchkV hsV hAcc hG hV d hcl),
      fun l n hAcc hg hG hL => by
        have hA := isAggrNode_of_accepts_of_not_isVmNode hAcc hL
        obtain ⟨value, heap, cs, hobs, hch⟩ :=
          hexec l n hAcc hG hA (aggrEntryGate_eq_true_iff.mp hg hA)
        exact Or.inl ⟨hA, value, heap, cs, hobs, hch⟩⟩

/-! ## 6. Axiom Audit Fences -/

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_aggr_pcd_depth_tight_core_capped_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_aggr_pcd_depth_tight_core_capped_of

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_entry_acceptedSound_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_entry_acceptedSound_max

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_acceptedSound_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_acceptedSound_max

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_childKnowledge_of_extraction_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_childKnowledge_of_extraction_max

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_childKnowledge_one_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_childKnowledge_one_max

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyTightErr_sum_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyTightErr_sum_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_aggr_pcd_depth_tight_core_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_aggr_pcd_depth_tight_core_capped

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_aggr_pcd_depth_tight_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_aggr_pcd_depth_tight_core

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_parametric_pcd_depth_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_parametric_pcd_depth_tight

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_parametric_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_parametric_pcd_depth_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_parametric_pcd_depth_tight

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_parametric_pcd_depth_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_compiledIxVM_pcd_depth_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_compiledIxVM_pcd_depth_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_ix_aggr_ixvm_pcd_depth_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_ix_aggr_ixvm_pcd_depth_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_childKnowledge_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_childKnowledge_of_closed

/-! ## 7. Weak-Verifier (`Pinned.verifyBatchBytesPinnedWeak`) PCD Bridge (Gap P1-3b)

The deployed in-circuit STARK verifier (`MultiStark/MultiStark/Modules/StarkVerifier.lean`,
`Pcs.lean`) checks `k + logBlowup ≤ 32` without the completeness-only quotient-domain conjunct
`k + log₂ quotientDegree ≤ maxLogDegree`, so its byte-level acceptance lifts to
`Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak` (`Profile.verifyBytesPinnedWeak`,
`qlog = fun _ => 0`; see `docs/deployed-verifier-gaps.md`, Row 4).

This section mirrors the two-key tight PCD bridge (`twoKeyRecSystem`, `twoKey_rootKnowledge_tight`,
`twoKeyTightErr_sum_bits_123`, `handwritten_aggr_*_pcd_depth_bits_123`,
`fixed_ixvm_aggr_*_pcd_depth_bits_123`) over CertiFRI's weak pinned verifier
(`CertiFri.P3.VerifyBytesPinnedWeak.fixedCheckWeakOf` / `Profile.verifyBytesPinnedWeakOf`),
closing the weak-vs-strong verifier mismatch with the exact same 123-bit load-bounded root error
and `ExtractedFieldPlainBaseValidBytes` witness validity. -/

section WeakVerifier

open CertiFri.P3.VerifyBytesPinnedWeak
open CertiFri.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open CertiFri.P3.VerifyBytesPinnedExtractSim (LogInvalidAcceptedWith)

/-- Weak-verifier analogue of `Recursion.familyGate`: the node's key is in the family of `k₀`,
the weak pinned byte-level verifier (`Profile.verifyBytesPinnedWeakOf`) accepts the node against
some oracle, and the node passes Ix's batch policy (`Pinned.batchPolicyOk`, at the row bound
`MAX_BATCH_ROWS`) for the template key, as the aggregation circuit's child check and
`Pinned.verifyBatchBytesPinnedWeak` require. -/
noncomputable def familyGateWeak (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    (n : ByteNode) : Bool :=
  @decide ((∃ d, n.1 = encodeKey (keyWith k₀ d)) ∧
    (∃ G : DomainSep.KeyedInput → Digest,
      P.verifyBytesPinnedWeakOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true) ∧
    Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true)
    (Classical.propDecidable _)

/-- What `familyGateWeak` checks. -/
theorem familyGateWeak_eq_true_iff {P : Profile} {k₀ : Key} {msgsOf : ByteArray → ByteArray}
    {n : ByteNode} :
    familyGateWeak P k₀ msgsOf n = true ↔
      (∃ d, n.1 = encodeKey (keyWith k₀ d)) ∧
      (∃ G : DomainSep.KeyedInput → Digest,
        P.verifyBytesPinnedWeakOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true) ∧
      Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true := by
  unfold familyGateWeak
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
    @decide_eq_true _ (Classical.propDecidable _)⟩

/-- **A node that passes the weak gate passes Ix's batch policy.** -/
theorem batchPolicyOk_of_familyGateWeak {P : Profile} {k₀ : Key}
    {msgsOf : ByteArray → ByteArray} {n : ByteNode}
    (h : familyGateWeak P k₀ msgsOf n = true) :
    Ix.Cert.MultiStark.Pinned.batchPolicyOk k₀ (msgsOf n.2.2) n.2.2 = true :=
  (familyGateWeak_eq_true_iff.mp h).2.2

/-- Weak-verifier analogue of `Recursion.fixedNodeVerifier`: runs CertiFRI's computation `verifyM`
of `fixedCheckWeakOf` (`qlog = fun _ => 0`) on the node's attempt and checks `familyGateWeak`. -/
noncomputable def fixedNodeVerifierWeak (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) N verifyM) :
    RomVerifier ByteAns ByteNode where
  verdict G n := fixedCheckWeakOf P k₀ sys T G (familyAttempt k₀ n) && familyGateWeak P k₀ msgsOf n
  verifyM n := (verifyM (familyAttempt k₀ n)).bind fun b => .pure (b && familyGateWeak P k₀ msgsOf n)
  queries := N
  run_eq n G := by rw [run_bind, hv.run_eq]; rfl
  queryBound n := queryBound_bind_pure (hv.queryBound (familyAttempt k₀ n)) _

/-- Weak-verifier node verifiers of the two families (`true` = aggregation, `false` = IxVM). -/
noncomputable def twoKeyVerifiersWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV) :
    Bool → RomVerifier ByteAns ByteNode := fun b =>
  bif b then fixedNodeVerifierWeak PA kA msgsOf hvA else fixedNodeVerifierWeak PV kV msgsOf hvV

/-- **Weak-verifier tree verifier**: dispatches on the node's key family and runs the family's
weak pinned verifier (`fixedNodeVerifierWeak`). -/
noncomputable def twoKeyVerifierWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV) :
    RomVerifier ByteAns ByteNode :=
  RomVerifier.dispatch (familyIdx kA kV) (twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV)

/-- **Weak-verifier recursive system of the two-key tree**: same `Good` (`twoKeyGood`), `children`,
and `calls` as `twoKeyRecSystem`, with `twoKeyVerifierWeak` (`fixedCheckWeakOf` /
`Profile.verifyBytesPinnedWeakOf`) as the node verifier. -/
noncomputable def twoKeyRecSystemWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode where
  verifier := twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV
  Good := twoKeyGood PA PV kA kV sysA sysV TA TV
  children := children
  calls := calls

/-- Swapping the oracle of an acceptance for `Profile.verifyBytesPinnedWeakOf`: every check outside
`pinnedBatchCheckWeakOf` reads no oracle. -/
theorem verifyBytesPinnedWeakOf_of_pinnedBatchCheckWeakOf {P : Profile}
    {G G' : DomainSep.KeyedInput → Digest} {vk claims msgs proof : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vk = some key)
    (hs : key.toPinnedSystem = some sys)
    (h' : P.verifyBytesPinnedWeakOf G' vk claims msgs proof = true)
    (hG : P.pinnedBatchCheckWeakOf key sys G (pinnedBatchOf proof) = true) :
    P.verifyBytesPinnedWeakOf G vk claims msgs proof = true := by
  obtain ⟨hzk, hpin, key', sys', expected, ms, pb, hk', hs', hf, hc, hm, hb, -, -, hcl, hml,
    hadm⟩ := Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) h'
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have hpb : pinnedBatchOf proof = pb := by simp [pinnedBatchOf, hb]
  rw [hpb] at hG
  simp only [Profile.pinnedBatchCheckWeakOf, Profile.pinnedBatchCheckOfWith,
    Bool.and_eq_true] at hG
  simp [Profile.verifyBytesPinnedWeakOf, Profile.verifyBytesPinnedOfWith, hzk, hpin, hk, hs, hf,
    hc, hm, hb, carriesStatement, hcl, hml, hadm, hG.1, hG.2]

/-- **`Pinned.verifyBatchBytesPinnedWeak` → CertiFRI `Profile.verifyBytesPinnedWeakOf`** on
`encodeKey k` against keyed BLAKE3. -/
theorem verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak {vk : ByteArray} {k : Key}
    (hdec : decodeKey vk = some k) (hdec' : decodeKey (encodeKey k) = some k)
    {claimsBytes proofBytes : ByteArray}
    (h : Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vk claimsBytes proofBytes = true) :
    (aiurProfile k).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey k)
      claimsBytes (proofMessagesBytes proofBytes) proofBytes = true := by
  unfold Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ at h
  rw [hdec] at h
  simp only [Bool.and_eq_true] at h
  have h1 : (aiurProfile k).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest vk
      claimsBytes (proofMessagesBytes proofBytes) proofBytes = true := by
    rw [Profile.verifyBytesPinnedWeakOf_keyedDigest]
    exact h.2
  exact (verifyBytesPinnedOf_congr_key_weak (hdec.trans hdec'.symm)
    claimsBytes (proofMessagesBytes proofBytes) proofBytes).symm.trans h1

/-- **Strong-to-weak lift from `Ix.Cert.MultiStark.verifyBatchBytes`**: every batch accepted by
the shipped strong verifier is accepted by `Profile.verifyBytesPinnedWeakOf` on `encodeKey k`. -/
theorem verifyBytesPinnedWeakOf_of_verifyBatchBytes {vk : ByteArray} {k : Key}
    (hdec : decodeKey vk = some k) (hdec' : decodeKey (encodeKey k) = some k)
    (hpin : k.params.stage1Pinning = true)
    {claimsBytes proofBytes : ByteArray} {maxLogDeg? : Option Nat}
    (h : Ix.Cert.MultiStark.verifyBatchBytes vk claimsBytes proofBytes maxLogDeg? = true) :
    (aiurProfile k).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey k)
      claimsBytes (proofMessagesBytes proofBytes) proofBytes = true := by
  have hstrong : (aiurProfile k).verifyBytesPinned vk claimsBytes (proofMessagesBytes proofBytes)
      proofBytes = true := by
    rw [← Profile.verifyBytesPinnedOf_keyedDigest]
    exact verifyBatchBytes_pinnedOf hdec hpin h
  have hweak : (aiurProfile k).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest vk
      claimsBytes (proofMessagesBytes proofBytes) proofBytes = true := by
    rw [Profile.verifyBytesPinnedWeakOf_keyedDigest]
    exact Profile.verifyBytesPinnedWeak_of_verifyBytesPinned hstrong
  exact (verifyBytesPinnedOf_congr_key_weak (hdec.trans hdec'.symm)
    claimsBytes (proofMessagesBytes proofBytes) proofBytes).symm.trans hweak

/-- Weak-verifier analogue of `RecursionPinnedTight.logInvalidAccepted_of_fixedNode`. -/
theorem logInvalidAcceptedWeak_of_fixedNodeWeak {P : Profile} {k₀ : Key}
    {msgsOf : ByteArray → ByteArray} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {N : ℕ} {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckWeakOf P k₀ sys T) N verifyM)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {l : Log ByteAns} {n : ByteNode}
    (hacc : Outcome ((fixedNodeVerifierWeak P k₀ msgsOf hv).verifyM n) l true l)
    (hbad : ¬ keyGood P k₀ sys T l n) :
    LogInvalidAcceptedWith (fun _ => 0) P k₀ verifyM
      (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds (569 / 1024) l d pb) l := by
  obtain ⟨b, l₁, hb, hpure⟩ := outcome_bind.mp hacc
  obtain ⟨hbt, hl⟩ := hpure
  subst hl
  obtain ⟨rfl, hgate⟩ := Bool.and_eq_true_iff.mp hbt.symm
  obtain ⟨⟨d, hd⟩, ⟨G', hG'⟩, -⟩ := familyGateWeak_eq_true_iff.mp hgate
  have hvk := familyDigest_spec ⟨d, hd⟩
  let G₀ : DomainSep.KeyedInput → Digest := Log.toFun l fun _ => default
  have hG₀ : ∀ x y, l.dlookup x = some y → G₀ x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
  refine ⟨familyDigest k₀ n.1, byteStmt msgsOf n, hb, ⟨G₀, hG₀, ?_⟩, hbad⟩
  have h := (hv.run_eq _ G₀).symm.trans (hb.run_eq hG₀)
  simp only [fixedCheckWeakOf, fixedCheckOfWith, familyAttempt, Bool.and_eq_true] at h
  show P.verifyBytesPinnedWeakOf G₀ (encodeKey (keyWith k₀ (familyDigest k₀ n.1))) n.2.1
    (msgsOf n.2.2) n.2.2 = true
  rw [← hvk]
  exact verifyBytesPinnedWeakOf_of_pinnedBatchCheckWeakOf ((congrArg decodeKey hvk).trans (hdec _))
    (hsys _) hG' h.2

/-- **Weak-verifier root knowledge error of the two-key tree at CertiFRI's tight bound**: exact
weak analogue of `RecursionPinnedTight.twoKey_rootKnowledge_tight`, backed by
`verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight`. -/
theorem twoKey_rootKnowledge_tight_weak {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    (msgsOf : ByteArray → ByteArray)
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hksA : (keyWith kA default).toPinnedSystem = some sysA) (hTA : fixedTraceOk sysA TA = true)
    (hmaA : PA.multiArity = false) (hblA : PA.fri.logBlowup = 2)
    (hqnA : 128 ≤ PA.fri.numQueries) (hqpowA : PA.fri.queryPowBits = 20)
    (hcpowA : PA.fri.commitPowBits ≤ 64) (hadmA : sysA.admissible = true)
    (hpinOkA : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 5 PA.bounds sysA = true)
    (hmainOkA : CertiFri.Stark.Admissible.mainWidthOk sysA = true)
    (hplainCA : CertiFri.Stark.Admissible.constraintsPlainOk sysA = true) (s₀ : Digest)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2)
    (hqnV : 128 ≤ PV.fri.numQueries) (hqpowV : PV.fri.queryPowBits = 20)
    (hcpowV : PV.fri.commitPowBits ≤ 64) (hadmV : sysV.admissible = true)
    (hpinOkV : CertiFri.Stark.Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainOkV : CertiFri.Stark.Admissible.mainWidthOk sysV = true)
    (hplainCV : CertiFri.Stark.Admissible.constraintsPlainOk sysV = true) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) (nodeQueries PA sysA TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) (nodeQueries PV sysV TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        RootKnowledgeAfterLoad (twoKeySetup sysA TA sysV TV)
          (twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls) (twoKeyLoad PA PV)
          fun Q W => ∑ i, twoKeyTightErr PA PV sysA sysV TA TV
            (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)
            (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV).queries Q W i := by
  obtain ⟨vA, hvA, hA⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hV⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀
  refine ⟨vA, hvA, vV, hvV, fun children calls A adv Q W hQ root hW => ?_⟩
  set R := twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls
  set NS := fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV
  have hS : (twoKeySetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch sysA TA)
      (queryBound_keygenRootComp .v6Batch sysV TV)
  have hE := queryBound_experiment R.verifier (queryBound_afterSetup hS hQ) root
  have hL : ∀ i, (experiment R.verifier (afterSetup (twoKeySetup sysA TA sysV TV) adv) root).QueryCost
      (twoKeyLoad PA PV i)
      (NS * ((bif i then PA else PV).bounds.shards + 1) + W i +
        R.verifier.queries * ((bif i then PA else PV).bounds.shards + 1)) := fun i =>
    queryCost_experiment_afterSetup R.verifier hS
      (fun x => CertiFri.P3.TranscriptSim.transcriptLoad_le _ _ x) (hW i) root
  let bad : Bool → Log ByteAns → Prop := fun i l =>
    if i then LogInvalidAcceptedWith (fun _ => 0) PA kA vA
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kA sysA TA PA.bounds (569 / 1024) l d pb) l
    else LogInvalidAcceptedWith (fun _ => 0) PV kV vV
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024) l d pb) l
  refine (prob_mono_of_outcome (E' := fun _ l => ∃ i, bad i l)
    fun r l hr ⟨hacc, hbad⟩ => ?_).trans (prob_exists_key_le (fun i _ l => bad i l) _ _ fun i => ?_)
  · cases i
    · exact hV _ _ _ _ hE (hL false)
    · exact hA _ _ _ _ hE (hL true)
  · have hst := root_stays_after hr hacc
    obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
      (Good := twoKeyGoods PA PV kA kV sysA sysV TA TV) hbad
    have hst' := RomVerifier.dispatch_verifyM
      (V := twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV) (Y := ByteAns) hi
    change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
      (twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV)).verifyM (root r.1)) l true l at hst
    rw [hst'] at hst
    refine ⟨i, ?_⟩
    cases i
    · exact logInvalidAcceptedWeak_of_fixedNodeWeak hvV
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hst hg
    · exact logInvalidAcceptedWeak_of_fixedNodeWeak hvA
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hst hg

/-- **Root-level 123-bit discharge for `twoKeyRecSystemWeak`**: exact weak analogue of
`twoKeyTightErr_sum_bits_123`. -/
theorem twoKeyTightErr_sum_bits_123_weak
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {vA : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    {vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (Q : ℕ) (W : Bool → ℕ) :
    let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      hvA hvV children calls
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    min 1 (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W i) ≤
      (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, -, hksA, hTA, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, -, hksV, hTV, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkV' htsV
  have hSA : (aiurProfile kA).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kA
  have hSV : (aiurProfile kV).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kV
  have hNTA : fixedRootQueries starkModel (sysA.withFixedCommit default) TA ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTA
  have hNTV : fixedRootQueries starkModel (sysV.withFixedCommit default) TV ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTV
  have hqA : (sysA.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwA hksA
  have hqV : (sysV.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwV hksV
  set R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    hvA hvV children calls
  set NTA := fixedRootQueries starkModel (sysA.withFixedCommit default) TA
  set NTV := fixedRootQueries starkModel (sysV.withFixedCommit default) TV
  set NA := ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
    (aiurProfile kA).bounds.shards
  set NV := ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
    (aiurProfile kV).bounds.shards
  set NS := NTA + NTV
  set ND := R.verifier.queries
  have hND_eq : ND = max (NTA + NA) (NTV + NV) := by
    change Finset.univ.sup (fun b : Bool =>
      (twoKeyVerifiersWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV b).queries) = _
    have huniv : (Finset.univ : Finset Bool) = {true, false} := rfl
    rw [huniv, Finset.sup_insert, Finset.sup_singleton]
    simp only [twoKeyVerifiersWeak, fixedNodeVerifierWeak, nodeQueries, NTA, NTV, NA, NV]
    rfl
  have hNA_le : NA ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NA = ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
      (aiurProfile kA).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSA (by omega)) 2304
  have hNV_le : NV ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NV = ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
      (aiurProfile kV).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSV (by omega)) 2304
  have hB : NS + ND ≤ 2 ^ 48 := by
    rw [hND_eq]
    omega
  have hSQA : (aiurProfile kA).bounds.shards *
      shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysA.withFixedCommit default) (aiurProfile kA).bounds NTA hSA
    have hle : NTA + (NTA + NA) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hSQV : (aiurProfile kV).bounds.shards *
      shardQueriesPinnedSponge (sysV.withFixedCommit default) (aiurProfile kV).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysV.withFixedCommit default) (aiurProfile kV).bounds NTV hSV
    have hle : NTV + (NTV + NV) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hA124 : min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W true) ≤
      (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kA).bounds.shards NTA
      ((aiurProfile kA).bounds.shards *
        shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32)
      NS ND Q (W true) hSA hB (by omega) hSQA
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W true ≤ (NS + Q) + ND + max (W true) (W false))
  have hV124 : min 1 (twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W false) ≤
      (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kV).bounds.shards NTV
      ((aiurProfile kV).bounds.shards *
        shardQueriesPinnedSponge (sysV.withFixedCommit default) (aiurProfile kV).bounds.toBounds 32)
      NS ND Q (W false) hSV hB (by omega) hSQV
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W false ≤ (NS + Q) + ND + max (W true) (W false))
  have hsum : (∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W i) =
      twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W true +
      twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W false := by
    rw [Fintype.sum_bool]
  change min 1 (∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV NS ND Q W i) ≤
    (((NS + Q) + ND + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123
  rw [hsum]
  exact (min_one_add_le_add_min_one
      (twoKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ true)
      (twoKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ false)).trans
    (add_div_two_pow_124_le_123 hA124 hV124)

/-- **Core arbitrary-depth `d` tight load-bounded parametric PCD engine (capped, weak verifier)**. -/
theorem parametric_aggr_pcd_depth_tight_core_capped_weak {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {childrenR : Log ByteAns → ByteNode → List ByteNode}
    {callsR : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {K ι : Type} {setup : OracleComp ByteAns K} {Class : AdversaryClass ByteAns K ByteNode}
    {wt : ι → DomainSep.KeyedInput → ℕ} {κ₀ : ℕ → (ι → ℕ) → ℝ} {κ : ℕ → ℕ → ℝ}
    {Holds LeafValid : ByteNode → Prop}
    (h₀ : RootKnowledgeAfterLoad setup
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR) wt κ₀)
    (hK : ChildKnowledgeAfter setup
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR)
      Class (IsVmNode kA kV) Holds
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ)
    (hLeaf : ∀ n, IsVmNode kA kV n → Holds n → LeafValid n)
    (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (Valid : Log ByteAns → ByteNode → Prop)
        (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
      (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
      (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
      (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
      (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
      ¬ TreeFails ch n₀ d l)
    {A : Type} (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (root : K × A → ByteNode) (hcl : Class A adv root)
    {W : ι → ℕ} (hW : LoadBounded wt W A adv root) :
    ∃ (Valid : Log ByteAns → ByteNode → Prop) (ch : Log ByteAns → ByteNode → List ByteNode),
      (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
      (∀ l n, Accepts (twoKeyVerifierWeak PA PV kA kV proofMessagesBytes hvA hvV) l n →
        (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR).Good l n →
        ¬ IsVmNode kA kV n → ch l n = childrenR l n) ∧
      (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
      prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
        (experiment (twoKeyVerifierWeak PA PV kA kV proofMessagesBytes hvA hvV)
          (afterSetup setup adv) root) [] ≤
        min 1 (κ₀ Q W) + ∑ k : Fin d, κ k Q := by
  set R := twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV childrenR callsR
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hK A adv Q hQ root hcl
  refine ⟨Valid, pruneLeaves (IsVmNode kA kV) ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hA hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hA hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  have hRootCap :
      prob (fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
        (experiment R.verifier (afterSetup setup adv) root) [] ≤ min 1 (κ₀ Q W) :=
    le_min (prob_le_one _ _ _) (h₀ A adv Q W hQ root hW)
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => r.2 = true ∧ ¬ R.Good l (root r.1))
    (E₂ := fun r l => ∃ k : Fin d, r.2 = true ∧ R.Good l (root r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (root r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (root r.1) p = some m ∧
        ¬ Valid l m)
    fun r l hr ⟨hacc, hF⟩ => ?_).trans
      (add_le_add hRootCap (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (root r.1)
  · refine Or.inr ?_
    have hAcc : Accepts R.verifier l (root r.1) := accepts_of_outcome (root_stays_after hr hacc)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAcc hG).1
      (d := d) fun k hk hk' => hno ⟨⟨k, hk⟩, hacc, hG, hk'⟩
    exact hNotFails Valid (pruneLeaves (IsVmNode kA kV) ch) l (root r.1)
      (fun p n hp hm => hall p hp n (nodeAt_pruneLeaves hm))
      (fun l' n hv hV => hLeaf n hV (hleaf l' n hv hV))
      (fun l' n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l' n hv hL)
      (fun l' n hL => pruneLeaves_of_leaf hL)
      hF
  · exact Or.inl ⟨hacc, hG⟩

/-- General deployed two-key arbitrary-depth tight PCD engine over the weak verifier
(`Pinned.verifyBatchBytesPinnedWeak` / `fixedCheckWeakOf`). -/
private theorem deployed_parametric_pcd_depth_tight_capped_weak {prog : Aiur.Modules.Program Fp}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared prog)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              min 1 (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
                (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
                NS R.verifier.queries Q W i) + ∑ k : Fin d, κ k Q := by
  obtain ⟨sysA', hsA', -, -, -, hdecA', -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  refine ⟨fun c p h => verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hdecA hdecA' h, ?_⟩
  obtain ⟨vA, hvA, vV, hvV, H⟩ := twoKey_rootKnowledge_tight_weak proofMessagesBytes hwA hckA hksA hTA
    hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀ hwV hckV hksV hTV hmaV hblV
    hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW _
  exact parametric_aggr_pcd_depth_tight_core_capped_weak (H children calls) hK hLeaf TreeFails d
    hNotFails adv hQ root hcl hW

/-- **Production Handwritten Aggregator (`MultiStark.aggregateProgram`) arbitrary-depth 123-bit PCD
over `Pinned.verifyBatchBytesPinnedWeak`** (Row 4 weak-verifier bridge). -/
theorem handwritten_aggr_parametric_pcd_depth_weak_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    deployed_parametric_pcd_depth_tight_capped_weak (prog := MultiStark.aggregateProgram)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgram_ast_pinned, recursionProgram_ast_pinned, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW NS
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    hmain preparedA argsOf execChildren children calls Class Holds LeafValid κ hK hLeaf TreeFails
      d hNotFails A adv Q hQ root hcl W hW
  have h123 := twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add h123 le_rfl)⟩

/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure`)
arbitrary-depth 123-bit PCD over `Pinned.verifyBatchBytesPinnedWeak`** (Row 4 weak-verifier bridge). -/
theorem fixed_ixvm_aggr_parametric_pcd_depth_weak_bits_123
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    FixedIxvmAggregateProgramAstPinned progA = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode)
          (Holds LeafValid : ByteNode → Prop) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) Holds
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        (∀ n, IsVmNode kA kV n → Holds n → LeafValid n) →
        ∀ (TreeFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode) (l : Log ByteAns) (n₀ : ByteNode),
          (∀ p n, p.length ≤ d → nodeAt ch l n₀ p = some n → Valid l n) →
          (∀ l' n, Valid l' n → IsVmNode kA kV n → LeafValid n) →
          (∀ l' n, Valid l' n → ¬ IsVmNode kA kV n →
            AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l' n)) →
          (∀ l' n, IsVmNode kA kV n → ch l' n = []) →
          ¬ TreeFails ch n₀ d l) →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ TreeFails ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hmain⟩ :=
    deployed_parametric_pcd_depth_tight_capped_weak (prog := progA)
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgramWithIxvmKeyPure_ast_pinned hprog, recursionProgram_ast_pinned,
    hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class Holds LeafValid κ hK hLeaf TreeFails
    d hNotFails A adv Q hQ root hcl W hW NS
  obtain ⟨Valid, ch, h1, h2, h3, hprob⟩ :=
    hmain preparedA argsOf execChildren children calls Class Holds LeafValid κ hK hLeaf TreeFails
      d hNotFails A adv Q hQ root hcl W hW
  have h123 := twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV hvA hvV
    children calls Q W
  exact ⟨Valid, ch, h1, h2, h3, hprob.trans (add_le_add h123 le_rfl)⟩

/-- **Production Handwritten `MultiStark::ix_aggr` × Compiled `--ixvm-compiled` Leaves (123-bit,
arbitrary depth `d`, explicit `rowCap`, weak verifier `Pinned.verifyBatchBytesPinnedWeak`)**:
closes Gap P1-3b (Row 4 weak-vs-strong verifier mismatch) for dynamic-VK handwritten aggregation. -/
theorem handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123
    {source : Aiur.Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {idx rowCap : ℕ} {argsOfV : Digest8 → List (Aiur.SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOfV (fun d => List.ofFn d))
    {Qsem : Digest8 → Digest8 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMExecBounded L dB → CompiledIxVMExecBounded L dA → Qsem dA dB)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idx)
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                CompiledIxVMConsumerFails kA kV L Qsem ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, hmain⟩ :=
    handwritten_aggr_parametric_pcd_depth_weak_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idx)
    (fun n => ∀ dd : Digest8, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
    κ hK
    (fun n hV hvm dd hcl => compiledExecBounded_of_vmChildStatement L
      (vmChildStatement_of_withCap hvm) hV hcl)
    (CompiledIxVMConsumerFails kA kV L Qsem) d
    (fun Valid ch l n₀ hall hleaf _ _ =>
      not_genericNodeConsumerFails_of_valid
        (fun nB nA _ hB _ hA dB dA hclB hclA =>
          ⟨hB dB hclB, hA dA hclA, hQsem dA dB (hB dB hclB) (hA dA hclA)⟩)
        hall hleaf)
    A adv Q hQ root hcl W hW

/-- **Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey.aggregateProgramWithIxvmKeyPure`)
× Compiled `--ixvm-compiled` Leaves (123-bit, arbitrary depth `d`, explicit `rowCap`, weak verifier
`Pinned.verifyBatchBytesPinnedWeak`)**: closes Gap P1-3b (Row 4 weak-vs-strong verifier mismatch)
for fixed-VK handwritten aggregation. -/
theorem fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123
    {source : Aiur.Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {idx rowCap : ℕ} {argsOfV : Digest8 → List (Aiur.SourceValue Fp)}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (L : ProgramLink source entry kV sysV TV idx argsOfV (fun d => List.ofFn d))
    {Qsem : Digest8 → Digest8 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMExecBounded L dB → CompiledIxVMExecBounded L dA → Qsem dA dB)
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    FixedIxvmAggregateProgramAstPinned progA = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idx)
          (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧
                CompiledIxVMConsumerFails kA kV L Qsem ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, hmain⟩ :=
    fixed_ixvm_aggr_parametric_pcd_depth_weak_bits_123 hprog hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatementWithCap rowCap kA kV sysV TV idx)
    (fun n => ∀ dd : Digest8, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
    κ hK
    (fun n hV hvm dd hcl => compiledExecBounded_of_vmChildStatement L
      (vmChildStatement_of_withCap hvm) hV hcl)
    (CompiledIxVMConsumerFails kA kV L Qsem) d
    (fun Valid ch l n₀ hall hleaf _ _ =>
      not_genericNodeConsumerFails_of_valid
        (fun nB nA _ hB _ hA dB dA hclB hclA =>
          ⟨hB dB hclB, hA dA hclA, hQsem dA dB (hB dB hclB) (hA dA hclA)⟩)
        hall hleaf)
    A adv Q hQ root hcl W hW

/-- **Handwritten `MultiStark::ix_aggr` × Handwritten IxVM Leaves (123-bit, arbitrary depth `d`,
weak verifier `Pinned.verifyBatchBytesPinnedWeak`)**. -/
theorem handwritten_ix_aggr_ixvm_pcd_depth_weak_bits_123
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (L : IxVMLink kV sysV TV idx) (s₀ : Digest) :
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf CertiFri.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV children calls
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idx)
          (AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
          Class A adv root →
          ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            prob (fun r l => r.2 = true ∧ ConsumerFails kA kV idx ch (root r.1) d l)
              (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                (sysV.withFixedCommit default) TV) adv) root) [] ≤
              (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                ∑ k : Fin d, κ k Q := by
  obtain ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, hmain⟩ :=
    handwritten_aggr_parametric_pcd_depth_weak_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hpinA, hpinR, hvb, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q hQ root hcl W hW d NS
  exact hmain preparedA argsOf execChildren children calls Class
    (VmChildStatement kA kV sysV TV idx) (VmChildStatement kA kV sysV TV idx) κ hK
    (fun _ _ h => h) (ConsumerFails kA kV idx) d
    (fun Valid ch l n₀ hall hleaf _ _ => by
      rintro (⟨p, n, dd, _, hp, hn, hV, hcl, hnot⟩ |
        ⟨pB, pA, nB, nA, dB, dA, _, hpB, hnB, hVB, hclB, _, hpA, hnA, hVA, hclA, hnot⟩)
      · exact hnot (consumerHolds_of_leafFacts L (hleaf l n (hall p n hp hn) hV hV dd hcl))
      · exact hnot (consumer2_of_leafFacts L
          (hleaf l nB (hall pB nB hpB hnB) hVB hVB dB hclB)
          (hleaf l nA (hall pA nA hpA hnA) hVA hVA dA hclA)))
    A adv Q hQ root hcl W hW

/-- **Non-vacuity control (closed tree at error `0`, weak verifier)**: under
`AggregateExecutionRelFor` on `twoKeyRecSystemWeak`, if every valid leaf satisfies `Holds` and
every child of a valid witness is valid, then `ChildKnowledgeAfter` holds with error `0`. -/
theorem parametric_childKnowledge_of_closed_weak {PA PV : Profile} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {prog : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared prog}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {K : Type} (setup : OracleComp ByteAns K) (Class : AdversaryClass ByteAns K ByteNode)
    {Holds : ByteNode → Prop}
    (hAgg : AggregateExecutionRelFor preparedA (IsAggrNode kA kV)
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls) argsOf execChildren)
    (hstmt : ∀ l n,
      Accepts (twoKeyVerifierWeak PA PV kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l n →
        IsVmNode kA kV n → Holds n)
    (hclosed : ∀ l n,
      Accepts (twoKeyVerifierWeak PA PV kA kV proofMessagesBytes hvA hvV) l n →
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l n →
        ∀ c ∈ children l n,
          Accepts (twoKeyVerifierWeak PA PV kA kV proofMessagesBytes hvA hvV) l c ∧
          (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls).Good l c) :
    ChildKnowledgeAfter setup
      (twoKeyRecSystemWeak PA PV kA kV proofMessagesBytes hvA hvV children calls)
      Class (IsVmNode kA kV) Holds
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) fun _ _ => 0 := by
  refine childKnowledge_of_forall setup _ Class (IsVmNode kA kV) Holds
    (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) hstmt ?_ hclosed
  intro l n hAcc hG _
  by_cases hA : IsAggrNode kA kV n
  · obtain ⟨value, heap, cs, hobs, hch⟩ := hAgg.execution l n hA hAcc hG
    exact Or.inl ⟨hA, value, heap, cs, hobs, hch⟩
  · exact Or.inr ⟨hA, hAgg.leaf l n hA⟩

end WeakVerifier

/-! ## 8. Weak-Verifier Axiom Audit Fences -/

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.verifyBytesPinnedWeakOf_of_verifyBatchBytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyBytesPinnedWeakOf_of_verifyBatchBytes

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.twoKey_rootKnowledge_tight_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKey_rootKnowledge_tight_weak

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyTightErr_sum_bits_123_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyTightErr_sum_bits_123_weak

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_aggr_pcd_depth_tight_core_capped_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_aggr_pcd_depth_tight_core_capped_weak

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_parametric_pcd_depth_weak_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_parametric_pcd_depth_weak_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_weak_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_parametric_pcd_depth_weak_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_compiledIxVM_pcd_depth_weak_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_compiledIxVM_pcd_depth_weak_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_ix_aggr_ixvm_pcd_depth_weak_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_ix_aggr_ixvm_pcd_depth_weak_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_childKnowledge_of_closed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_childKnowledge_of_closed_weak

end Ix.Cert.Aggr.MultiStarkAggrPcd
