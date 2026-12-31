import Ix.Cert.Aggr.RecursionPcdKinds
import Ix.Cert.Aggr.FixedIxvmKey
import Ix.Cert.Aggr.CompiledLeaf
import Ix.Cert.IxVMBridge.CompiledTwoRun
import Ix.Cert.ProgramBridge.MultiStarkPrograms
import Ix.Cert.ProgramBridge.OuterSourceSound
import CryptixProofs.CertiFRI.P3.BitsDischarge
import Ix.Cert.MultiStark.PinnedWeak
import CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeakExtract

set_option autoImplicit false
set_option maxRecDepth 4000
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
- `parametric_aggr_pcd_depth_tight_core_capped`, `parametric_aggr_pcd_depth_tight_core_capped_of`:
  core depth-`d` load-bounded parametric PCD engines.
- Proved inner-node `AcceptedSound` (`aggrInnerExecution_of_accepted_good`,
  `twoKeyEntry_acceptedSound_proved`, `fixed_ixvm_aggr_acceptedSound`,
  `handwritten_aggr_acceptedSound`) with zero `AggregateExecutionRelFor` assumption.
- Relativized 123-bit all-depth PCD (`twoKeyEntry_relativized_all_nodes_valid_tight`,
  `fixed_ixvm_aggr_relativized_pcd_bits_123`, `handwritten_aggr_relativized_pcd_bits_123` + weak
  counterparts) for `allAdversaries` with explicit log-reading extraction (`R.children`).
- Outer shrink nodes (`outerCompact_acceptedSound`, `outerCompact_knowledgeSoundAfter`,
  `outerShrink_acceptedSound`, `outerShrink_relativized_pcd`, `multiHopShrink_acceptedSound`,
  `multiHopShrink_relativized_pcd`).
- Three-key mixed `IxVM-A`/`IxVM-C` 122-bit relativized PCD (`threeKeyTightErr_sum_bits_122`,
  `threeKeyEntry_acceptedSound_proved`, `mixedIxvmAC_relativized_pcd_bits_122`).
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
open Ix.Cert.IxVMBridge (IxVMLink ClaimsFor Digest16 Consumer2 batchClaimsFp claimFp
  CompiledIxVMExecBounded CompiledIxVMConsumer2Bounded
  compiledExecBounded_of_vmChildStatement compiledConsumer2Bounded_of_vmChildStatements)
open Ix.Cert.ProgramBridge (ProgramLink)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.GoldilocksExt3
open Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (Profile System)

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
    (TV : FixedTrace Goldilocks) (idx : ℕ) (d : Digest16)
    (pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest) : Prop :=
  BatchStatementHoldsFieldPlainBase starkModel sysV TV Goldilocks.toZMod (aiurProfile kV).bounds
      pre ∧
    messagesOk kV pre.headers.size pre.messages = true ∧
    batchRowsOkWithCap rowCap kV pre = true ∧
    (∀ q ∈ shardPairs pre, (sysV.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (sysV.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sysV pre + 1 < 2 ^ 63 ∧
    batchClaimsFp pre = [claimFp idx d]

/-- `LeafFactsWithCap rowCap` implies `LeafFacts` (since `batchRowsOkWithCap` enforces
`rowCap ≤ MAX_BATCH_ROWS`). -/
theorem leafFacts_of_withCap {rowCap : ℕ} {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} {d : Digest16}
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest}
    (h : LeafFactsWithCap rowCap kV sysV TV idx d pre) :
    LeafFacts kV sysV TV idx d pre :=
  ⟨h.1, h.2.1, batchRowsOk_of_withCap h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- At `rowCap = MAX_BATCH_ROWS` (`2^39`), `LeafFactsWithCap` agrees with `LeafFacts`. -/
theorem leafFactsWithCap_max_iff {kV : Key} {sysV : System Goldilocks Digest}
    {TV : FixedTrace Goldilocks} {idx : ℕ} {d : Digest16}
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} :
    LeafFactsWithCap MAX_BATCH_ROWS kV sysV TV idx d pre ↔ LeafFacts kV sysV TV idx d pre := by
  simp only [LeafFactsWithCap, LeafFacts, batchRowsOkWithCap_max]

/-- `VmChildStatement` parameterized by an explicit row cap `rowCap`. -/
def VmChildStatementWithCap (rowCap : ℕ) (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idx : ℕ) (c : ByteNode) : Prop :=
  IsVmNode kA kV c → ∀ d : Digest16, ClaimsFor idx d c.2.1 →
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
    {argsOf : Digest16 → List (Aiur.SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOf (fun d => List.ofFn d))
    (Qsem : Digest16 → Digest16 → Prop)
    (children : Log ByteAns → ByteNode → List ByteNode) (n₀ : ByteNode) (d : ℕ)
    (l : Log ByteAns) : Prop :=
  GenericNodeConsumerFails (IsVmNode kA kV)
    (fun n => ∀ dd : Digest16, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
    (fun nB nA => ∀ dB dA : Digest16, ClaimsFor idx dB nB.2.1 → ClaimsFor idx dA nA.2.1 →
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
  unfold Ix.Cert.Aggr.RecursionPinnedTight.simBound Cryptix.CertiFRI.P3.ByteLinkHybrid.hybridLossCost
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
    {idx rowCap : ℕ} {argsOfV : Digest16 → List (Aiur.SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOfV (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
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
    (fun n => ∀ dd : Digest16, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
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
    {idx rowCap : ℕ} {argsOfV : Digest16 → List (Aiur.SourceValue Fp)}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (L : ProgramLink source entry kV sysV TV idx argsOfV (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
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
    (fun n => ∀ dd : Digest16, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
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

/-! ### The entry-gated tree (`RecursionPcdDepth.twoKeyEntryRecSystem`)

The engine of the headlines for any recursive system on byte nodes (`parametric_aggr_pcd_depth_tight_core_capped_of`).
The proved inner-node and leaf `AcceptedSound` theorems (replacing the superseded `AggregateExecutionRelFor`
wrappers) live in Section 9 below. -/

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

/-! ## 6. Axiom Audit Fences -/

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_aggr_pcd_depth_tight_core_capped_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_aggr_pcd_depth_tight_core_capped_of

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyTightErr_sum_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyTightErr_sum_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_aggr_pcd_depth_tight_core_capped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_aggr_pcd_depth_tight_core_capped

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
(`Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak.fixedCheckWeakOf` / `Profile.verifyBytesPinnedWeakOf`),
closing the weak-vs-strong verifier mismatch with the exact same 123-bit load-bounded root error
and `ExtractedFieldPlainBaseValidBytes` witness validity. -/

section WeakVerifier

open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAcceptedWith)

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
    (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey k)
      claimsBytes (proofMessagesBytes proofBytes) proofBytes = true := by
  unfold Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ at h
  rw [hdec] at h
  simp only [Bool.and_eq_true] at h
  have h1 : (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest vk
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
    (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey k)
      claimsBytes (proofMessagesBytes proofBytes) proofBytes = true := by
  have hstrong : (aiurProfile k).verifyBytesPinned vk claimsBytes (proofMessagesBytes proofBytes)
      proofBytes = true := by
    rw [← Profile.verifyBytesPinnedOf_keyedDigest]
    exact verifyBatchBytes_pinnedOf hdec hpin h
  have hweak : (aiurProfile k).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest vk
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
    (hpinOkA : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 5 PA.bounds sysA = true)
    (hmainOkA : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysA = true)
    (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true) (s₀ : Digest)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV) (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2)
    (hqnV : 128 ≤ PV.fri.numQueries) (hqpowV : PV.fri.queryPowBits = 20)
    (hcpowV : PV.fri.commitPowBits ≤ 64) (hadmV : sysV.admissible = true)
    (hpinOkV : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainOkV : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysV = true)
    (hplainCV : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysV = true) :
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
      (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) (hW i) root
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
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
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
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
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
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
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
    {idx rowCap : ℕ} {argsOfV : Digest16 → List (Aiur.SourceValue Fp)}
    (L : ProgramLink source entry kV sysV TV idx argsOfV (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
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
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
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
    (fun n => ∀ dd : Digest16, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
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
    {idx rowCap : ℕ} {argsOfV : Digest16 → List (Aiur.SourceValue Fp)}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (L : ProgramLink source entry kV sysV TV idx argsOfV (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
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
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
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
    (fun n => ∀ dd : Digest16, ClaimsFor idx dd n.2.1 → CompiledIxVMExecBounded L dd)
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

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.parametric_childKnowledge_of_closed_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms parametric_childKnowledge_of_closed_weak

/-! ## 9. Proved Inner-Node `AcceptedSound` (`fixed_ixvm_aggr` & `handwritten_aggr`)

Previously, `AcceptedSound` for two-key recursive trees proved only the IxVM leaf half and reduced
the inner-node half to an assumed `AggregateExecutionRelFor`. On the entry-gated tree
(`twoKeyEntryRecSystem` and its weak-verifier counterpart `twoKeyEntryRecSystemWeak`), an accepted
valid aggregation node carries a single 18-word pair claim (`entryClaimOk idxA n = true`) and
satisfies `BatchStatementHoldsFieldPlainBase` + `batchPolicyOk` + height/two-adicity/lookup-budget
facts, so `Ix.Cert.ProgramBridge.pair_consumer` derives an observed derivation
`preparedA.ObsFn ixAggrEntry (aggrArgsOfPreamble idxA n) value heap calls` together with a valid
bounded ROM (`rom.entries.length ≤ 2^39`) directly — closing BOTH halves of `AcceptedSound` with
zero `AggregateExecutionRelFor` assumption. -/

section ProvedInnerAcceptedSound

open Ix.Cert.ProgramBridge (digestPair pair_consumer circuitSoundOf_true tupleArgs tupleWords)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak

/-- Weak-verifier counterpart of `Ix.Cert.IxVMBridge.facts_of_accepted`: extracts message policy,
row bound, trace heights, two-adicity, lookup-row budget, and decoded claims from acceptance by
`Profile.verifyBytesPinnedWeakOf` and `batchPolicyOk`. -/
private theorem facts_of_accepted_weak {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (aiurProfile key).verifyBytesPinnedWeakOf G (encodeKey (keyWith key d)) o.1 o.2.1 o.2.2
      = true)
    (hpol : batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    messagesOk key pre.headers.size pre.messages = true ∧ batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre, (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ e, (keyWith key e).toPinnedSystem = some (sys.withFixedCommit e) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := heights_of_verifyBytesPinnedOf_weak hdecK hsys hacc
  have htwo := twoAdic_of_verifyBytesPinnedOf_weak hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOfWith, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Ix.Cert.MultiStark.Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [aiurProfile_bounds hbs] at hlk
    have hlt := Ix.Cert.IxVMBridge.lookupRowsBudget_lt sys (aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) hlt
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, Ix.Cert.IxVMBridge.batchClaimsFp_eq, hcl]
    simp [hcc]

/-- **Proved inner-node witness predicate (zero `AggregateExecutionRelFor` assumption):**
`n` is an aggregation node witnessed by an observed derivation of `MultiStark::ix_aggr` in
`preparedA` on the two digests decoded from `n`'s entry claim (`aggrArgsOfPreamble idxA n`),
whose recorded calls are carried by a valid ROM of at most `2 ^ 39` entries. -/
def AggrExecWitnessed {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (kV : Key) (n : ByteNode) (_cs : List ByteNode) : Prop :=
  IsAggrNode kA kV n ∧
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (aggrArgsOfPreamble idxA n) value heap calls ∧
      ∃ rom : Aiur.WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        Aiur.Generic.SourceSemantics.CallsInROM (LA.cert.compiled.traceROM rom) calls

/-- **Proved inner-node execution for an accepted valid aggregation node (strong verifier).**
Derives an observed `MultiStark::ix_aggr` execution and bounded ROM directly from verifier
acceptance, extracted witness validity (`twoKeyGood`), `entryClaimOk`, and `ProgramLink LA`. -/
theorem aggrInnerExecution_of_accepted_good {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA : ByteArray} {kA kV : Key} {TA : FixedTrace Goldilocks}
    {sysA : System Goldilocks Digest} {idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {PV : Profile} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (twoKeyVerifier (aiurProfile kA) PV kA kV proofMessagesBytes hvA hvV) l n)
    (hG : twoKeyGood (aiurProfile kA) PV kA kV (sysA.withFixedCommit default) sysV TA TV l n)
    (hA : IsAggrNode kA kV n) (hEntry : entryClaimOk idxA n = true) :
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (aggrArgsOfPreamble idxA n) value heap calls ∧
      ∃ rom : Aiur.WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        Aiur.Generic.SourceSemantics.CallsInROM (LA.cert.compiled.traceROM rom) calls := by
  obtain ⟨hrootA, hdecKA, hfixedA⟩ := vm_key_facts hdecA hchkA hsA
  obtain ⟨G, -, hv⟩ := hAcc
  have hA' : familyIdx kA kV n = some true := hA
  simp only [twoKeyVerifier, RomVerifier.dispatch, hA', Option.elim, twoKeyVerifiers,
    Bool.cond_true, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
  obtain ⟨e, he⟩ := hv.2.1
  obtain ⟨G', hG'⟩ := hv.2.2.1
  rw [he] at hG'
  obtain ⟨hm, hr, hh, ht, hl, -⟩ := Ix.Cert.IxVMBridge.facts_of_accepted
    (o := (n.2.1, proofMessagesBytes n.2.2, n.2.2)) hsA hrootA hdecKA hfixedA hG' hv.2.2.2
  have hbase : BatchStatementHoldsFieldPlainBase starkModel sysA TA Goldilocks.toZMod
      (aiurProfile kA).bounds (pinnedBatchOf n.2.2).batch.preamble :=
    Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds (hG true hA')
  obtain ⟨a, b, -, hclaims, hargs⟩ := aggrClaimPairOf_of_entryClaimOk hEntry
  obtain ⟨value, heap, calls, hobs, hrom, -⟩ :=
    pair_consumer LA hbase hm hr hh ht hl hclaims (fun _ _ => True)
      (circuitSoundOf_true preparedA.environment.source sel.resolved.name
        (tupleArgs (widths := [8, 8])))
  refine ⟨value, heap, calls, ⟨sel, hsel, ?_⟩, hrom⟩
  rw [hargs]
  exact hobs

/-- **Proved inner-node execution for an accepted valid aggregation node (weak verifier).** -/
theorem aggrInnerExecution_of_accepted_good_weak {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA : ByteArray} {kA kV : Key} {TA : FixedTrace Goldilocks}
    {sysA : System Goldilocks Digest} {idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {PV : Profile} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (twoKeyVerifierWeak (aiurProfile kA) PV kA kV proofMessagesBytes hvA hvV) l n)
    (hG : twoKeyGood (aiurProfile kA) PV kA kV (sysA.withFixedCommit default) sysV TA TV l n)
    (hA : IsAggrNode kA kV n) (hEntry : entryClaimOk idxA n = true) :
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (aggrArgsOfPreamble idxA n) value heap calls ∧
      ∃ rom : Aiur.WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        Aiur.Generic.SourceSemantics.CallsInROM (LA.cert.compiled.traceROM rom) calls := by
  obtain ⟨hrootA, hdecKA, hfixedA⟩ := vm_key_facts hdecA hchkA hsA
  obtain ⟨G, -, hv⟩ := hAcc
  have hA' : familyIdx kA kV n = some true := hA
  simp only [twoKeyVerifierWeak, RomVerifier.dispatch, hA', Option.elim, twoKeyVerifiersWeak,
    Bool.cond_true, fixedNodeVerifierWeak, Bool.and_eq_true, familyGateWeak, decide_eq_true_eq]
    at hv
  obtain ⟨e, he⟩ := hv.2.1
  obtain ⟨G', hG'⟩ := hv.2.2.1
  rw [he] at hG'
  obtain ⟨hm, hr, hh, ht, hl, -⟩ := facts_of_accepted_weak
    (o := (n.2.1, proofMessagesBytes n.2.2, n.2.2)) hsA hrootA hdecKA hfixedA hG' hv.2.2.2
  have hbase : BatchStatementHoldsFieldPlainBase starkModel sysA TA Goldilocks.toZMod
      (aiurProfile kA).bounds (pinnedBatchOf n.2.2).batch.preamble :=
    Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds (hG true hA')
  obtain ⟨a, b, -, hclaims, hargs⟩ := aggrClaimPairOf_of_entryClaimOk hEntry
  obtain ⟨value, heap, calls, hobs, hrom, -⟩ :=
    pair_consumer LA hbase hm hr hh ht hl hclaims (fun _ _ => True)
      (circuitSoundOf_true preparedA.environment.source sel.resolved.name
        (tupleArgs (widths := [8, 8])))
  refine ⟨value, heap, calls, ⟨sel, hsel, ?_⟩, hrom⟩
  rw [hargs]
  exact hobs

/-- Weak-verifier counterpart of `vmChildStatement_of_accepted_good`. -/
theorem vmChildStatement_of_accepted_good_weak {PA : Profile} {vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idx : ℕ} (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) {l : Log ByteAns} {c : ByteNode}
    (hacc : Accepts (twoKeyVerifierWeak PA (aiurProfile kV) kA kV proofMessagesBytes hvA hvV) l c)
    (hG : twoKeyGood PA (aiurProfile kV) kA kV sysA (sysV.withFixedCommit default) TA TV l c) :
    VmChildStatement kA kV sysV TV idx c := by
  obtain ⟨hrootV, hdecK, hfixed⟩ := vm_key_facts hdecV hchkV hsV
  intro hV d hcl
  obtain ⟨G, -, hv⟩ := hacc
  have hV' : familyIdx kA kV c = some false := hV
  simp only [twoKeyVerifierWeak, RomVerifier.dispatch, hV', Option.elim, twoKeyVerifiersWeak,
    Bool.cond_false, fixedNodeVerifierWeak, Bool.and_eq_true, familyGateWeak, decide_eq_true_eq]
    at hv
  obtain ⟨e, he⟩ := hv.2.1
  obtain ⟨G', hG'⟩ := hv.2.2.1
  rw [he] at hG'
  obtain ⟨hm, hr, hh, ht, hl, hc⟩ := facts_of_accepted_weak
    (o := (c.2.1, proofMessagesBytes c.2.2, c.2.2)) hsV hrootV hdecK hfixed hG' hv.2.2.2
  exact ⟨leafHolds_of_good hV hG, hm, hr, hh, ht, hl, hc idx d hcl⟩

/-- Entry-gated weak-verifier recursive system. -/
noncomputable def twoKeyEntryRecSystemWeak (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode :=
  (twoKeyRecSystemWeak PA PV kA kV msgsOf hvA hvV children calls).gate (aggrEntryGate kA kV idxA)

private theorem isAggrNode_of_accepts_weak_of_not_isVmNode {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA}
    {hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV}
    {l : Log ByteAns} {n : ByteNode}
    (hAcc : Accepts (twoKeyVerifierWeak PA PV kA kV msgsOf hvA hvV) l n)
    (hNL : ¬ IsVmNode kA kV n) : IsAggrNode kA kV n := by
  obtain ⟨G, -, hv⟩ := hAcc
  unfold IsAggrNode
  cases hi : familyIdx kA kV n with
  | none => exact absurd hv (by simp [twoKeyVerifierWeak, RomVerifier.dispatch, hi])
  | some b =>
    cases b with
    | true => rfl
    | false => exact absurd hi hNL

/-- **BOTH halves of `AcceptedSound` proved for `twoKeyEntryRecSystem` (zero `AggregateExecutionRelFor`).**
Every accepted valid IxVM leaf satisfies `VmChildStatementWithCap MAX_BATCH_ROWS`, and every
accepted valid inner aggregation node satisfies `AggrExecWitnessed` (an observed execution of
`MultiStark::ix_aggr` with a valid bounded ROM). -/
theorem twoKeyEntry_acceptedSound_proved {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    AcceptedSound
      (twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA
        hvA hvV children calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrExecWitnessed preparedA LA kV) := by
  unfold twoKeyEntryRecSystem
  exact acceptedSound_gate_iff.mpr
    ⟨fun _ _ hAcc _ hG _ hV d hcl => leafFactsWithCap_max_iff.mpr
        (vmChildStatement_of_accepted_good hdecV hchkV hsV hAcc hG hV d hcl),
      fun _ n hAcc hg hG hNL => by
        have hA := isAggrNode_of_accepts_of_not_isVmNode hAcc hNL
        exact ⟨hA, aggrInnerExecution_of_accepted_good preparedA hsel LA hdecA hchkA hsA
          hAcc hG hA (aggrEntryGate_eq_true_iff.mp hg hA)⟩⟩

/-- **BOTH halves of `AcceptedSound` proved for `twoKeyEntryRecSystemWeak`.** -/
theorem twoKeyEntryWeak_acceptedSound_proved {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    AcceptedSound
      (twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA
        hvA hvV children calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrExecWitnessed preparedA LA kV) := by
  unfold twoKeyEntryRecSystemWeak
  exact acceptedSound_gate_iff.mpr
    ⟨fun _ _ hAcc _ hG _ hV d hcl => leafFactsWithCap_max_iff.mpr
        (vmChildStatement_of_accepted_good_weak hdecV hchkV hsV hAcc hG hV d hcl),
      fun _ n hAcc hg hG hNL => by
        have hA := isAggrNode_of_accepts_weak_of_not_isVmNode hAcc hNL
        exact ⟨hA, aggrInnerExecution_of_accepted_good_weak preparedA hsel LA hdecA hchkA hsA
          hAcc hG hA (aggrEntryGate_eq_true_iff.mp hg hA)⟩⟩

/-- **Deployed `fixed_ixvm_aggr` inner-node + leaf `AcceptedSound` (strong verifier):**
pins `FixedIxvmAggregateProgramAstPinned progA = true` and `RecursionVerifierAstPinned`, and
proves both halves of `AcceptedSound` with zero `AggregateExecutionRelFor`. -/
theorem fixed_ixvm_aggr_acceptedSound
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    FixedIxvmAggregateProgramAstPinned progA = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AcceptedSound
      (twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA
        hvA hvV children calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrExecWitnessed preparedA LA kV) :=
  ⟨aggregateProgramWithIxvmKeyPure_ast_pinned hprog, recursionProgram_ast_pinned,
    twoKeyEntry_acceptedSound_proved preparedA hsel LA hdecA hchkA hsA hdecV hchkV hsV
      hvA hvV children calls⟩

/-- **Deployed dynamic-VK `handwritten_aggr` inner-node + leaf `AcceptedSound` (strong verifier).** -/
theorem handwritten_aggr_acceptedSound
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    {sel : Aiur.Modules.Selection MultiStark.aggregateProgram
      preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idx idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AcceptedSound
      (twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes idxA
        hvA hvV children calls)
      (IsVmNode kA kV) (VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idx)
      (AggrExecWitnessed preparedA LA kV) :=
  ⟨aggregateProgram_ast_pinned, recursionProgram_ast_pinned,
    twoKeyEntry_acceptedSound_proved preparedA hsel LA hdecA hchkA hsA hdecV hchkV hsV
      hvA hvV children calls⟩

end ProvedInnerAcceptedSound

/-! ## 10. Relativized 123-Bit All-Depth PCD (R24: Zero `ChildKnowledgeAfter`, `allAdversaries`)

Using `Recursion.prob_all_nodes_valid_relativized_of_logBad_le` together with CertiFRI's
simultaneous tight knowledge theorem (`verifyBytesPinned_knowledgeField_v6_569_sim_..._tight` and
its weak-verifier counterpart), in any relativized two-key entry-gated tree (`Relativized R`),
**every** node at **any** depth in the explicit log-reading tree `R.children` satisfies
`Accepts ∧ Good` — hence every IxVM leaf satisfies `CompiledIxVMExecBounded` / `ConsumerHolds` and
every inner aggregation node satisfies `AggrExecWitnessed` — except with probability at most
`((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2^123` (for `allAdversaries`, with no
`ChildKnowledgeAfter` assumption, no `AggregateExecutionRelFor` assumption, and no existential
extractor). -/

section RelativizedTightPcd

open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAccepted LogInvalidAcceptedWith
  verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak
open Ix.Cert.ProgramBridge (tupleArgs tupleWords)

private theorem outcome_of_outcome_gate {V : RomVerifier ByteAns ByteNode} {g : ByteNode → Bool}
    {l : Log ByteAns} {n : ByteNode} (h : Outcome ((V.gate g).verifyM n) l true l) :
    Outcome (V.verifyM n) l true l := by
  obtain ⟨b, l₁, hb, hpure⟩ := outcome_bind.mp h
  obtain ⟨hbt, hl⟩ := hpure
  subst hl
  obtain ⟨rfl, -⟩ := Bool.and_eq_true_iff.mp hbt.symm
  exact hb

/-- **Simultaneous-log relativized all-depth validity for `twoKeyEntryRecSystem` (123-bit, strong
verifier):** for `allAdversaries` with `Q` queries and transcript load `W`, if `R` is `Relativized`,
the probability that the root is accepted while ANY node at ANY depth in `R.children` fails
`Accepts ∧ Good` is at most `((NS + Q) + R.verifier.queries + max (W true) (W false)) / 2^123`. -/
theorem twoKeyEntry_relativized_all_nodes_valid_tight
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        Relativized R →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode)
          (W : Bool → ℕ), LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (m : ByteNode),
              nodeAt R.children l (root r.1) p = some m ∧ ¬ (Accepts R.verifier l m ∧ R.Good l m))
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  obtain ⟨vA, hvA, hA⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hV⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro idxA children calls R hRel A adv Q hQ root W hW NS
  let bad : Bool → Log ByteAns → Prop := fun i l =>
    if i then LogInvalidAccepted (aiurProfile kA) kA vA
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
        (aiurProfile kA).bounds (569 / 1024) l d pb) l
    else LogInvalidAccepted (aiurProfile kV) kV vV
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
        (aiurProfile kV).bounds (569 / 1024) l d pb) l
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hE := queryBound_experiment R.verifier (queryBound_afterSetup hS hQ) root
  have hL : ∀ i, (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
      (sysV.withFixedCommit default) TV) adv) root).QueryCost
      (twoKeyLoad (aiurProfile kA) (aiurProfile kV) i)
      (NS * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W i +
        R.verifier.queries * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) :=
    fun i => queryCost_experiment_afterSetup R.verifier hS
      (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) (hW i) root
  have hStep1 :
      prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (m : ByteNode),
          nodeAt R.children l (root r.1) p = some m ∧ ¬ (Accepts R.verifier l m ∧ R.Good l m))
        (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root) [] ≤
      prob (fun _ l => ∃ i, bad i l)
        (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root) [] :=
    prob_all_nodes_valid_relativized_of_logBad_le hRel (fun l m hst hng => by
      have hstBase := outcome_of_outcome_gate hst
      obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
        (Good := twoKeyGoods (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) hng
      have hst' := RomVerifier.dispatch_verifyM
        (V := twoKeyVerifiers (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
        (Y := ByteAns) hi
      change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
        (twoKeyVerifiers (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)).verifyM
          m) l true l at hstBase
      rw [hst'] at hstBase
      refine ⟨i, ?_⟩
      cases i
      · exact logInvalidAccepted_of_fixedNode hvV
          (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
          (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hstBase hg
      · exact logInvalidAccepted_of_fixedNode hvA
          (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
          (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hstBase hg) adv root
  have hStep2 :
      prob (fun _ l => ∃ i, bad i l)
        (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root) [] ≤
      min 1 (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W i) :=
    le_min (prob_le_one _ _ _)
      (prob_exists_key_le (fun i _ l => bad i l) _ _ fun i => by
        cases i
        · exact hV _ _ _ _ hE (hL false)
        · exact hA _ _ _ _ hE (hL true))
  have h123 := twoKeyTightErr_sum_bits_123 hdecA hchkA hsA hdecV hchkV hsV hvA hvV children calls Q W
  exact (hStep1.trans hStep2).trans h123

/-- **Simultaneous-log relativized all-depth validity for `twoKeyEntryRecSystemWeak` (123-bit, weak
verifier).** -/
theorem twoKeyEntryWeak_relativized_all_nodes_valid_tight
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        Relativized R →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode)
          (W : Bool → ℕ), LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (m : ByteNode),
              nodeAt R.children l (root r.1) p = some m ∧ ¬ (Accepts R.verifier l m ∧ R.Good l m))
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  obtain ⟨vA, hvA, hA⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hV⟩ :=
    verifyBytesPinnedWeak_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro idxA children calls R hRel A adv Q hQ root W hW NS
  let bad : Bool → Log ByteAns → Prop := fun i l =>
    if i then LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kA) kA vA
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
        (aiurProfile kA).bounds (569 / 1024) l d pb) l
    else LogInvalidAcceptedWith (fun _ => 0) (aiurProfile kV) kV vV
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
        (aiurProfile kV).bounds (569 / 1024) l d pb) l
  have hS : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hE := queryBound_experiment R.verifier (queryBound_afterSetup hS hQ) root
  have hL : ∀ i, (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
      (sysV.withFixedCommit default) TV) adv) root).QueryCost
      (twoKeyLoad (aiurProfile kA) (aiurProfile kV) i)
      (NS * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W i +
        R.verifier.queries * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) :=
    fun i => queryCost_experiment_afterSetup R.verifier hS
      (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) (hW i) root
  have hStep1 :
      prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (m : ByteNode),
          nodeAt R.children l (root r.1) p = some m ∧ ¬ (Accepts R.verifier l m ∧ R.Good l m))
        (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root) [] ≤
      prob (fun _ l => ∃ i, bad i l)
        (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root) [] :=
    prob_all_nodes_valid_relativized_of_logBad_le hRel (fun l m hst hng => by
      have hstBase := outcome_of_outcome_gate hst
      obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
        (Good := twoKeyGoods (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) hng
      have hst' := RomVerifier.dispatch_verifyM
        (V := twoKeyVerifiersWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV)
        (Y := ByteAns) hi
      change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
        (twoKeyVerifiersWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV)).verifyM m) l true l at hstBase
      rw [hst'] at hstBase
      refine ⟨i, ?_⟩
      cases i
      · exact logInvalidAcceptedWeak_of_fixedNodeWeak hvV
          (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
          (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hstBase hg
      · exact logInvalidAcceptedWeak_of_fixedNodeWeak hvA
          (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
          (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hstBase hg) adv root
  have hStep2 :
      prob (fun _ l => ∃ i, bad i l)
        (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root) [] ≤
      min 1 (∑ i, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS R.verifier.queries Q W i) :=
    le_min (prob_le_one _ _ _)
      (prob_exists_key_le (fun i _ l => bad i l) _ _ fun i => by
        cases i
        · exact hV _ _ _ _ hE (hL false)
        · exact hA _ _ _ _ hE (hL true))
  have h123 := twoKeyTightErr_sum_bits_123_weak hdecA hchkA hsA hdecV hchkV hsV
    hvA hvV children calls Q W
  exact (hStep1.trans hStep2).trans h123

/-- **Deployed `fixed_ixvm_aggr` × Compiled `--ixvm-compiled` Relativized 123-Bit All-Depth PCD
(R24, zero `ChildKnowledgeAfter`, zero `AggregateExecutionRelFor`, `allAdversaries`).**
Every IxVM leaf in `R.children` at any depth satisfies `CompiledIxVMExecBounded LV`, every inner
aggregation node satisfies `AggrExecWitnessed preparedA LA kV`, and `CompiledIxVMConsumerFails`
is ruled out at every depth `d`, except with probability `≤ work / 2^123`. -/
theorem fixed_ixvm_aggr_relativized_pcd_bits_123
    {sourceV : Aiur.Generic.Source Fp} {entryV : String}
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {idxV idxA : ℕ} {argsOfV : Digest16 → List (Aiur.SourceValue Fp)}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (LV : ProgramLink sourceV entryV kV sysV TV idxV argsOfV (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMExecBounded LV dB → CompiledIxVMExecBounded LV dA → Qsem dA dB)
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
        let R := twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        Relativized R →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode)
          (W : Bool → ℕ), LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧
              ((∃ (p : List ℕ) (m : ByteNode),
                  nodeAt R.children l (root r.1) p = some m ∧
                  ((IsVmNode kA kV m ∧
                    ¬ ∀ dd : Digest16, ClaimsFor idxV dd m.2.1 → CompiledIxVMExecBounded LV dd) ∨
                   (¬ IsVmNode kA kV m ∧ ¬ AggrExecWitnessed preparedA LA kV m (R.children l m)))) ∨
               CompiledIxVMConsumerFails kA kV LV Qsem R.children (root r.1) d l))
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, -, -⟩ := deployed_family hdecA hchkA
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  subst sysA'
  obtain ⟨vA, hvA, vV, hvV, hrelAll⟩ :=
    twoKeyEntry_relativized_all_nodes_valid_tight hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgramWithIxvmKeyPure_ast_pinned hprog, recursionProgram_ast_pinned,
    fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    vA, hvA, vV, hvV, ?_⟩
  intro children calls R hRel A adv Q hQ root W hW d NS
  have hSound := twoKeyEntry_acceptedSound_proved preparedA hsel LA hdecA hchkA hsA
    hdecV hchkV hsV hvA hvV children calls (idx := idxV)
  refine (prob_mono (fun r l ⟨hacc, hbad⟩ => ⟨hacc, ?_⟩) _ _).trans
    (hrelAll idxA children calls hRel A adv Q hQ root W hW)
  by_contra hAll
  push Not at hAll
  have hLeafValid : ∀ (p : List ℕ) (m : ByteNode),
      nodeAt R.children l (root r.1) p = some m → IsVmNode kA kV m →
      ∀ dd : Digest16, ClaimsFor idxV dd m.2.1 → CompiledIxVMExecBounded LV dd := by
    intro p m hm hV dd hcl
    have ⟨hAm, hGm⟩ := hAll p m hm
    exact compiledExecBounded_of_vmChildStatement LV
      (vmChildStatement_of_withCap (hSound.leaf l m hAm hGm hV)) hV hcl
  rcases hbad with ⟨p, m, hm, (⟨hV, hnot⟩ | ⟨hNV, hnot⟩)⟩ | hcf
  · exact hnot (hLeafValid p m hm hV)
  · have ⟨hAm, hGm⟩ := hAll p m hm
    exact hnot (hSound.inner l m hAm hGm hNV)
  · rcases hcf with ⟨p, m, _, _, hm, hV, hnot⟩ |
      ⟨pB, pA, nB, nA, _, _, hmB, hVB, _, _, hmA, hVA, hnot⟩
    · exact hnot (hLeafValid p m hm hV)
    · exact hnot fun dB dA hclB hclA =>
        ⟨hLeafValid pB nB hmB hVB dB hclB, hLeafValid pA nA hmA hVA dA hclA,
          hQsem dA dB (hLeafValid pB nB hmB hVB dB hclB) (hLeafValid pA nA hmA hVA dA hclA)⟩

/-- **Weak-verifier counterpart of `fixed_ixvm_aggr_relativized_pcd_bits_123` (123-bit, R24).** -/
theorem fixed_ixvm_aggr_relativized_pcd_weak_bits_123
    {sourceV : Aiur.Generic.Source Fp} {entryV : String}
    {vkA vkV : ByteArray} {kA kV : Key} {progA : Aiur.Modules.Program Fp}
    (hprog : MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {idxV idxA : ℕ} {argsOfV : Digest16 → List (Aiur.SourceValue Fp)}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (LV : ProgramLink sourceV entryV kV sysV TV idxV argsOfV (fun d => List.ofFn d))
    {Qsem : Digest16 → Digest16 → Prop}
    (hQsem : ∀ dA dB, CompiledIxVMExecBounded LV dB → CompiledIxVMExecBounded LV dA → Qsem dA dB)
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
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        Relativized R →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode)
          (W : Bool → ℕ), LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧
              ((∃ (p : List ℕ) (m : ByteNode),
                  nodeAt R.children l (root r.1) p = some m ∧
                  ((IsVmNode kA kV m ∧
                    ¬ ∀ dd : Digest16, ClaimsFor idxV dd m.2.1 → CompiledIxVMExecBounded LV dd) ∨
                   (¬ IsVmNode kA kV m ∧ ¬ AggrExecWitnessed preparedA LA kV m (R.children l m)))) ∨
               CompiledIxVMConsumerFails kA kV LV Qsem R.children (root r.1) d l))
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', -, -, -, hdecA', -, -, -⟩ := deployed_family hdecA hchkA
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  subst sysA'
  obtain ⟨vA, hvA, vV, hvV, hrelAll⟩ :=
    twoKeyEntryWeak_relativized_all_nodes_valid_tight hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgramWithIxvmKeyPure_ast_pinned hprog, recursionProgram_ast_pinned,
    fun c p h => verifyBytesPinnedWeakOf_of_verifyBatchBytesPinnedWeak hdecA hdecA' h,
    vA, hvA, vV, hvV, ?_⟩
  intro children calls R hRel A adv Q hQ root W hW d NS
  have hSound := twoKeyEntryWeak_acceptedSound_proved preparedA hsel LA hdecA hchkA hsA
    hdecV hchkV hsV hvA hvV children calls (idx := idxV)
  refine (prob_mono (fun r l ⟨hacc, hbad⟩ => ⟨hacc, ?_⟩) _ _).trans
    (hrelAll idxA children calls hRel A adv Q hQ root W hW)
  by_contra hAll
  push Not at hAll
  have hLeafValid : ∀ (p : List ℕ) (m : ByteNode),
      nodeAt R.children l (root r.1) p = some m → IsVmNode kA kV m →
      ∀ dd : Digest16, ClaimsFor idxV dd m.2.1 → CompiledIxVMExecBounded LV dd := by
    intro p m hm hV dd hcl
    have ⟨hAm, hGm⟩ := hAll p m hm
    exact compiledExecBounded_of_vmChildStatement LV
      (vmChildStatement_of_withCap (hSound.leaf l m hAm hGm hV)) hV hcl
  rcases hbad with ⟨p, m, hm, (⟨hV, hnot⟩ | ⟨hNV, hnot⟩)⟩ | hcf
  · exact hnot (hLeafValid p m hm hV)
  · have ⟨hAm, hGm⟩ := hAll p m hm
    exact hnot (hSound.inner l m hAm hGm hNV)
  · rcases hcf with ⟨p, m, _, _, hm, hV, hnot⟩ |
      ⟨pB, pA, nB, nA, _, _, hmB, hVB, _, _, hmA, hVA, hnot⟩
    · exact hnot (hLeafValid p m hm hV)
    · exact hnot fun dB dA hclB hclA =>
        ⟨hLeafValid pB nB hmB hVB dB hclB, hLeafValid pA nA hmA hVA dA hclA,
          hQsem dA dB (hLeafValid pB nB hmB hVB dB hclB) (hLeafValid pA nA hmA hVA dA hclA)⟩

/-- **Deployed `handwritten_aggr` × Handwritten `IxVM-A` Relativized 123-Bit All-Depth PCD (R24).** -/
theorem handwritten_aggr_relativized_pcd_bits_123
    (preparedA : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    {sel : Aiur.Modules.Selection MultiStark.aggregateProgram
      preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    {idxV idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (LV : IxVMLink kV sysV TV idxV)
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
        let R := twoKeyEntryRecSystem (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          idxA hvA hvV children calls
        Relativized R →
        ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode)
          (W : Bool → ℕ), LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
          ∀ d : ℕ,
          let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysV.withFixedCommit default) TV
          prob (fun r l => r.2 = true ∧
              ((∃ (p : List ℕ) (m : ByteNode),
                  nodeAt R.children l (root r.1) p = some m ∧
                  ¬ IsVmNode kA kV m ∧ ¬ AggrExecWitnessed preparedA LA kV m (R.children l m)) ∨
               ConsumerFails kA kV idxV R.children (root r.1) d l))
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨sysA', hsA', hpinA, -, -, -, hcongA, -, -⟩ := deployed_family hdecA hchkA
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  subst sysA'
  obtain ⟨vA, hvA, vV, hvV, hrelAll⟩ :=
    twoKeyEntry_relativized_all_nodes_valid_tight hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨aggregateProgram_ast_pinned, recursionProgram_ast_pinned,
    fun c p m h => (hcongA _ _ c _ p).symm.trans (verifyBatchBytes_pinnedOf hdecA hpinA h),
    vA, hvA, vV, hvV, ?_⟩
  intro children calls R hRel A adv Q hQ root W hW d NS
  have hSound := twoKeyEntry_acceptedSound_proved preparedA hsel LA hdecA hchkA hsA
    hdecV hchkV hsV hvA hvV children calls (idx := idxV)
  refine (prob_mono (fun r l ⟨hacc, hbad⟩ => ⟨hacc, ?_⟩) _ _).trans
    (hrelAll idxA children calls hRel A adv Q hQ root W hW)
  by_contra hAll
  push Not at hAll
  have hFacts : ∀ (p : List ℕ) (m : ByteNode) (dd : Digest16),
      nodeAt R.children l (root r.1) p = some m → IsVmNode kA kV m →
      ClaimsFor idxV dd m.2.1 → LeafFacts kV sysV TV idxV dd (pinnedBatchOf m.2.2).batch.preamble := by
    intro p m dd hm hV hcl
    have ⟨hAm, hGm⟩ := hAll p m hm
    exact leafFacts_of_withCap (hSound.leaf l m hAm hGm hV hV dd hcl)
  rcases hbad with ⟨p, m, hm, hNV, hnot⟩ | hcf
  · have ⟨hAm, hGm⟩ := hAll p m hm
    exact hnot (hSound.inner l m hAm hGm hNV)
  · rcases hcf with ⟨p, n, dd, _, _, hm, hV, hcl, hnot⟩ |
      ⟨pB, pA, nB, nA, dB, dA, _, _, hmB, hVB, hclB, _, _, hmA, hVA, hclA, hnot⟩
    · exact hnot (consumerHolds_of_leafFacts LV (hFacts p n dd hm hV hcl))
    · exact hnot (consumer2_of_leafFacts LV (hFacts pB nB dB hmB hVB hclB)
        (hFacts pA nA dA hmA hVA hclA))

end RelativizedTightPcd

/-! ## 11. Outer Shrink Nodes: 1-Hop EP1 & `(m + 1)`-Hop Chain `AcceptedSound` + Relativized PCD

Unifies outer compact-single shrink proofs (`OuterCompact.outerAccepts` / `fixedSingleCheckOf`)
with inner entry-gated aggregation + IxVM trees (`twoKeyEntryRecSystem`) inside a single
dispatching `RomVerifier` and `RecSystem`. Unlike an outer-only verifier that leaves inner nodes
unchecked, EVERY node type — outer shrink hop(s), inner `ix_aggr` nodes, and IxVM leaves — is
genuinely verified, has a proved `AcceptedSound` (`OuterSourceHolds`, `AggrExecWitnessed`,
`VmChildStatementWithCap`), and satisfies relativized PCD for `allAdversaries` with explicit
log-reading extraction (`R.children`). -/

section OuterShrinkNodes

open Cryptix.CertiFRI.P3.VerifyBytesCompactSingle (fixedSingleCheckOf compactShape_keyWith)
open Cryptix.CertiFRI.P3.VerifyBytesUnpinnedBase (toSystem_keyWith keyWith_eq_self)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedKeyed (keyWith_wireOk keyWith_check)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAccepted
  verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight)
open Cryptix.CertiFRI.Exec.Stark (SAttemptPruned OneShardStatementHoldsFieldPlainBase)
open Cryptix.CertiFRI.Stark (verifyCompactSingleBytesOf_singleCheck)
open Ix.Cert.MultiStark.OuterCompact (OuterSoundImported outerSoundImported_of_check outerPreset_cases)
open Ix.Cert.ProgramBridge (OuterLink OuterSourceHolds outerSourceHolds_of_statement
  outerAccept_facts tupleArgs tupleWords)

/-- Swapping the oracle of an acceptance for `Profile.verifyCompactSingleBytesOf`: every check
outside `singleCheckOf` reads no oracle. -/
theorem verifyCompactSingleBytesOf_of_singleCheckOf {P : Profile}
    {G G' : DomainSep.KeyedInput → Digest} {vk claims compact : ByteArray} {key : Key}
    {sys : System Goldilocks Digest} (hk : decodeKey vk = some key) (hs : key.toSystem = some sys)
    (h' : P.verifyCompactSingleBytesOf G' vk claims compact = true)
    (hG : P.singleCheckOf G key sys (compactSingleOf key.compactShape claims compact).claims
      (compactSingleOf key.compactShape claims compact).proof = true) :
    P.verifyCompactSingleBytesOf G vk claims compact = true := by
  obtain ⟨hzk, hpin, key', sys', cl, p, hk', hs', hf, hc, hp, -, hst⟩ :=
    (Profile.verifyCompactSingleBytesOf_eq_trueWith (qlog := Cryptix.CertiFRI.Stark.quotientLog)) h'
  rw [hk] at hk'
  cases hk'
  rw [hs] at hs'
  cases hs'
  have ho : compactSingleOf key.compactShape claims compact = ⟨cl, p⟩ := by
    simp only [compactSingleOf, hc, hp]
  rw [ho] at hG
  unfold Profile.verifyCompactSingleBytesOf
  simp [hzk, hpin, hk, hs, hf, hc, hp, hG, hst]

/-- Oracle-free gate for an outer compact single proof under template key `kO`: the key belongs to
`kO`'s family and `Pf.verifyCompactSingleBytesOf` accepts against some oracle. -/
noncomputable def outerCompactGate (Pf : Profile) (kO : Key) (o : ByteNode) : Bool :=
  @decide ((∃ d, o.1 = encodeKey (keyWith kO d)) ∧
    ∃ G : DomainSep.KeyedInput → Digest,
      Pf.verifyCompactSingleBytesOf G o.1 o.2.1 o.2.2 = true)
    (Classical.propDecidable _)

theorem outerCompactGate_eq_true_iff {Pf : Profile} {kO : Key} {o : ByteNode} :
    outerCompactGate Pf kO o = true ↔
      (∃ d, o.1 = encodeKey (keyWith kO d)) ∧
      ∃ G : DomainSep.KeyedInput → Digest,
        Pf.verifyCompactSingleBytesOf G o.1 o.2.1 o.2.2 = true := by
  unfold outerCompactGate
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
    @decide_eq_true _ (Classical.propDecidable _)⟩

/-- The attempt of `fixedSingleCheckOf` for an outer node: its key commitment and decoded single
proof. -/
noncomputable def outerAttempt (kO : Key) (o : ByteNode) :
    Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest :=
  (familyDigest kO o.1, compactSingleOf (keyWith kO default).compactShape o.2.1 o.2.2)

/-- **The ROM verifier for outer compact-single shrink nodes** under `(Pf, kO, sysO, TO)`. -/
noncomputable def outerCompactNodeVerifier (Pf : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO) :
    RomVerifier ByteAns ByteNode where
  verdict G o := fixedSingleCheckOf Pf kO sysO TO G (outerAttempt kO o) && outerCompactGate Pf kO o
  verifyM o := (vO (outerAttempt kO o)).bind fun b => .pure (b && outerCompactGate Pf kO o)
  queries := NO
  run_eq o G := by rw [run_bind, hvO.run_eq]; rfl
  queryBound o := queryBound_bind_pure (hvO.queryBound (outerAttempt kO o)) _

/-- Validity of an outer compact-single node: its decoded preamble satisfies CertiFRI's one-shard
base-field statement `OneShardStatementHoldsFieldPlainBase`. -/
def outerGood (Pf : Profile) (kO : Key) (sysO : System Goldilocks Digest)
    (TO : FixedTrace Goldilocks) (_l : Log ByteAns) (o : ByteNode) : Prop :=
  OneShardStatementHoldsFieldPlainBase starkModel sysO TO Goldilocks.toZMod Pf.bounds
    (compactSingleOf (keyWith kO default).compactShape o.2.1 o.2.2).preamble

/-- **Proved outer-node `AcceptedSound`**: any outer compact-single node accepted by
`outerCompactNodeVerifier` that satisfies `outerGood` satisfies `OuterSourceHolds LO` (an observed
derivation of the outer recursive-verifier entry with valid bounded ROM and field-argument bound). -/
theorem outerCompact_acceptedSound {sourceO : Aiur.Generic.Source Fp} {entryO : String}
    {Pf : Profile} (hma : Pf.multiArity = true) {kO : Key}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {idxO : ℕ}
    (LO : OuterLink sourceO entryO kO sysO TO idxO
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsysO : kO.toSystem = some sysO) (hckO : kO.check = true) (hwO : kO.wireOk = true)
    (hrootO : kO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    {l : Log ByteAns} {o : ByteNode}
    (hAcc : Accepts (outerCompactNodeVerifier Pf kO sysO TO hvO) l o)
    (hG : outerGood Pf kO sysO TO l o) :
    OuterSourceHolds LO
      (compactSingleOf (keyWith kO default).compactShape o.2.1 o.2.2).preamble := by
  obtain ⟨G, -, hv⟩ := hAcc
  simp only [outerCompactNodeVerifier, Bool.and_eq_true, outerCompactGate_eq_true_iff] at hv
  obtain ⟨⟨d, hd⟩, ⟨G', hG'⟩⟩ := hv.2
  rw [hd] at hG'
  have hwk : (keyWith kO d).WireOk := keyWith_wireOk (Key.wireOk_spec hwO) d
  have hckk : (keyWith kO d).check = true := by
    rw [keyWith_check kO d (FixedKeygen.fixedRoot sysO TO), keyWith_eq_self hrootO]
    exact hckO
  obtain ⟨hdr, hpre, hmsgs, hact, hheights, hdeg⟩ :=
    outerAccept_facts hma (decodeKey_encodeKey _ hwk hckk) (toSystem_keyWith hsysO hrootO d) hG'
  exact outerSourceHolds_of_statement LO hG hpre hmsgs hact hheights hdeg

private theorem outerCompact_link (Pf : Profile) (kO : Key)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith kO d)) = some (keyWith kO d))
    (hsys : ∀ d, (keyWith kO d).toSystem = some (sysO.withFixedCommit d))
    {k : Digest} {s l : Log ByteAns} {o : ByteNode}
    (hk : RootIs sysO TO s k) (hsl : s <+: l)
    (hacc : Outcome ((outerCompactNodeVerifier Pf kO sysO TO hvO).verifyM o) l true l) :
    familyDigest kO o.1 = k ∧
    Outcome (vO (k, compactSingleOf (keyWith kO default).compactShape o.2.1 o.2.2)) l true l ∧
    ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith kO k)) o.2.1 o.2.2 = true := by
  obtain ⟨b, l₁, hb, hpure⟩ := outcome_bind.mp hacc
  obtain ⟨hbt, hl⟩ := hpure
  subst hl
  obtain ⟨rfl, hgate⟩ := Bool.and_eq_true_iff.mp hbt.symm
  obtain ⟨⟨d, hd⟩, ⟨G', hG'⟩⟩ := outerCompactGate_eq_true_iff.mp hgate
  have hvk := familyDigest_spec ⟨d, hd⟩
  have hcheck : ∀ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) →
      fixedSingleCheckOf Pf kO sysO TO G (outerAttempt kO o) = true :=
    fun G hG => (hvO.run_eq _ G).symm.trans (hb.run_eq hG)
  let G₀ : DomainSep.KeyedInput → Digest := Log.toFun l fun _ => default
  have hG₀ : ∀ x y, l.dlookup x = some y → G₀ x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
  have hfd : familyDigest kO o.1 = k := by
    have h := hcheck G₀ hG₀
    simp only [fixedSingleCheckOf, outerAttempt, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.symm.trans (hk G₀ fun x y hxy => hG₀ x y (dlookup_of_prefix hxy hsl))
  refine ⟨hfd, ?_, fun G hG => ?_⟩
  · unfold outerAttempt at hb
    rw [hfd] at hb
    exact hb
  · have h := hcheck G hG
    simp only [fixedSingleCheckOf, outerAttempt, Bool.and_eq_true] at h
    rw [← hfd, ← hvk]
    have hsc : Pf.singleCheckOf G (keyWith kO (familyDigest kO o.1))
        (sysO.withFixedCommit (familyDigest kO o.1))
        (compactSingleOf (keyWith kO (familyDigest kO o.1)).compactShape o.2.1 o.2.2).claims
        (compactSingleOf (keyWith kO (familyDigest kO o.1)).compactShape o.2.1 o.2.2).proof = true := by
      rw [compactShape_keyWith]
      exact h.2
    exact verifyCompactSingleBytesOf_of_singleCheckOf ((congrArg decodeKey hvk).trans (hdec _))
      (hsys _) hG' hsc

/-- **Knowledge soundness of `outerCompactNodeVerifier` after `keygenRoot sysO TO`**, derived from
CertiFRI's checked compact-single soundness theorem (`OuterSoundImported`). -/
theorem outerCompact_knowledgeSoundAfter {Pf : Profile} {vkO : ByteArray} {kO : Key}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hsysO : kO.toSystem = some sysO) (hckO : kO.check = true) (hwO : kO.wireOk = true)
    (hrootO : kO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hsound : OuterSoundImported Pf vkO kO sysO TO) :
    let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sysO TO
    let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sysO Pf.bounds.toBounds 32
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) (NT + N) vO),
      KnowledgeSoundAfter (keygenRoot sysO TO) (outerCompactNodeVerifier Pf kO sysO TO hvO)
        (outerGood Pf kO sysO TO)
        (fun Q => tightBound 1 NT N SQ (NT + (Q + (NT + N))) ((NT + (Q + (NT + N))) * 2)) := by
  intro N NT SQ
  obtain ⟨-, -, -, -, vO, hvO, hbound⟩ := hsound
  refine ⟨vO, hvO, ?_⟩
  have hS : (keygenRoot sysO TO).QueryBound NT := queryBound_keygenRootComp .v6Batch sysO TO
  have hK : KeyedKnowledgeBound (keygenRoot sysO TO) (fun d => encodeKey (keyWith kO d))
      (RomVerifier.ofComputes hvO)
      (fun d (st : ByteArray × ByteArray) =>
        (d, compactSingleOf (keyWith kO default).compactShape st.1 st.2))
      (fun G d (st : ByteArray × ByteArray) =>
        Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith kO d)) st.1 st.2 = true)
      (fun _ _ (st : ByteArray × ByteArray) =>
        OneShardStatementHoldsFieldPlainBase starkModel sysO TO Goldilocks.toZMod Pf.bounds
          (compactSingleOf (keyWith kO default).compactShape st.1 st.2).preamble)
      (fun Q => tightBound 1 NT N SQ Q (Q * 2)) := by
    intro A adv Q hQ output
    have hW : ∀ vk, (adv vk).QueryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad .v6Single 2)
        (Q * 2) :=
      fun vk => (hQ vk).queryCost (Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le .v6Single 2)
    exact hbound A adv Q (Q * 2) hQ hW output
  have hdec : ∀ d, decodeKey (encodeKey (keyWith kO d)) = some (keyWith kO d) := fun d =>
    decodeKey_encodeKey _ (keyWith_wireOk (Key.wireOk_spec hwO) d)
      (by rw [keyWith_check kO d (FixedKeygen.fixedRoot sysO TO), keyWith_eq_self hrootO]; exact hckO)
  have hsys : ∀ d, (keyWith kO d).toSystem = some (sysO.withFixedCommit d) :=
    toSystem_keyWith hsysO hrootO
  exact knowledgeSoundAfter_of_keyed hS hK (outerCompactNodeVerifier Pf kO sysO TO hvO)
    (fun o => (o.2.1, o.2.2)) (outerGood Pf kO sysO TO) fun k s l o hk hsl hacc hbad => by
      obtain ⟨-, hst, hall⟩ := outerCompact_link Pf kO hvO hdec hsys (rootIs_keygenRoot hk) hsl hacc
      let G₀ : DomainSep.KeyedInput → Digest := Log.toFun l fun _ => default
      have hG₀ : ∀ x y, l.dlookup x = some y → G₀ x = y :=
        fun _ _ hxy => Log.toFun_of_dlookup _ hxy
      exact ⟨hst, ⟨G₀, hG₀, hall G₀ hG₀⟩, hbad⟩

/-- **Knowledge soundness of `twoKeyEntryRecSystem` after ANY setup `setup`**, via CertiFRI's
simultaneous tight knowledge theorem (the setup need only be query-bounded by `NS`). -/
theorem twoKeyEntry_knowledgeSoundAfter_anySetup
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ {K : Type} {setup : OracleComp ByteAns K} {NS : ℕ} (_hS : setup.QueryBound NS) (idxA : ℕ),
        let V := (twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          hvA hvV).gate (aggrEntryGate kA kV idxA)
        KnowledgeSoundAfter setup V
          (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
            (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV)
          (fun Q => ∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
            (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
            NS V.queries Q
            (fun b => Q * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) i) := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eV : sysV' = sysV := Option.some.inj (hsV'.symm.trans hsV)
  subst sysA'
  subst sysV'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  obtain ⟨vA, hvA, hA⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vV, hvV, hV⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV s₀
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro K setup NS hS idxA V A adv Q hQ root
  let W : Bool → ℕ :=
    fun b => Q * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
  have hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A (fun _ => adv) root :=
    loadBounded_twoKeyLoad (aiurProfile kA) (aiurProfile kV) (fun _ => hQ) root
  have hE := queryBound_experiment V (queryBound_afterSetup hS fun _ => hQ) root
  have hL : ∀ i, (experiment V (afterSetup _ fun _ => adv) root).QueryCost
      (twoKeyLoad (aiurProfile kA) (aiurProfile kV) i)
      (NS * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W i +
        V.queries * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) :=
    fun i => queryCost_experiment_afterSetup V hS
      (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x) (hW i) root
  let bad : Bool → Log ByteAns → Prop := fun i l =>
    if i then LogInvalidAccepted (aiurProfile kA) kA vA
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
        (aiurProfile kA).bounds (569 / 1024) l d pb) l
    else LogInvalidAccepted (aiurProfile kV) kV vV
      (fun l d pb => ExtractedFieldPlainBaseValidBytes kV (sysV.withFixedCommit default) TV
        (aiurProfile kV).bounds (569 / 1024) l d pb) l
  refine (prob_mono_of_outcome (E' := fun _ l => ∃ i, bad i l) fun r l hr ⟨hacc, hbad⟩ => ?_).trans
    (prob_exists_key_le (fun i _ l => bad i l) _ _ fun i => ?_)
  · cases i
    · exact hV _ _ _ _ hE (hL false)
    · exact hA _ _ _ _ hE (hL true)
  · have hst := outcome_of_outcome_gate (stays_of_accepts hr hacc)
    obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
      (Good := twoKeyGoods (aiurProfile kA) (aiurProfile kV) kA kV
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) hbad
    have hst' := RomVerifier.dispatch_verifyM
      (V := twoKeyVerifiers (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)
      (Y := ByteAns) hi
    change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
      (twoKeyVerifiers (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes hvA hvV)).verifyM
        (root r.1)) l true l at hst
    rw [hst'] at hst
    refine ⟨i, ?_⟩
    cases i
    · exact logInvalidAccepted_of_fixedNode hvV
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hst hg
    · exact logInvalidAccepted_of_fixedNode hvA
        (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
        (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hst hg

/-- Pull back a `RomVerifier` along an optional projection `proj : Node' → Option Node`: returns
`false` when `proj n = none`, and runs `V` on `x` when `proj n = some x`. -/
def liftOptionVerifier {Node Node' : Type} (proj : Node' → Option Node)
    (V : RomVerifier ByteAns Node) : RomVerifier ByteAns Node' where
  verdict G n := (proj n).elim false (V.verdict G)
  verifyM n := (proj n).elim (.pure false) V.verifyM
  queries := V.queries
  run_eq n G := by cases proj n <;> simp [V.run_eq]
  queryBound n := by
    cases proj n with
    | none => exact (queryBound_pure false 0).mono (Nat.zero_le _)
    | some x => exact V.queryBound x

theorem knowledgeSoundAfter_liftOption {K Node Node' : Type} {setup : OracleComp ByteAns K}
    {NS : ℕ} (hS : setup.QueryBound NS) (x₀ : Node) (proj : Node' → Option Node)
    {V : RomVerifier ByteAns Node} {Good : Log ByteAns → Node → Prop} {κ : ℕ → ℝ}
    (hK : KnowledgeSoundAfter setup V Good κ) :
    KnowledgeSoundAfter setup (liftOptionVerifier proj V)
      (fun l n => (proj n).elim True (Good l))
      (fun Q => κ (NS + (Q + V.queries))) := by
  intro A adv Q hQ out
  let E₁ : K → OracleComp ByteAns ((K × A) × Bool) := fun k =>
    experiment (liftOptionVerifier proj V) (adv.bind fun a => .pure (k, a)) out
  have hL : (rerun setup E₁).QueryBound (NS + (Q + V.queries)) :=
    queryBound_rerun hS fun k =>
      queryBound_experiment (liftOptionVerifier proj V) (queryBound_bind_pure hQ _) out
  have hE : experiment (liftOptionVerifier proj V) (afterSetup setup fun _ => adv) out =
      setup.bind E₁ :=
    experiment_afterSetup _ _ _ _
  rw [hE]
  have hred := prob_le_experiment_after V setup E₁
    (fun _ bt => (proj (out bt.1.1)).getD x₀)
    (fun _ bt l => ¬ Good l ((proj (out bt.1.1)).getD x₀))
    (fun r l => Accepts (liftOptionVerifier proj V) l (out r.1) ∧
      ¬ (proj (out r.1)).elim True (Good l))
    fun _ _ r l _ hr ⟨hacc, hbad⟩ => by
      cases hp : proj (out r.1) with
      | none => simp [hp] at hbad
      | some x =>
        have hst := stays_of_accepts hr hacc
        simp only [liftOptionVerifier, hp, Option.elim] at hst
        refine ⟨?_, ?_⟩
        · simpa [hp] using hst
        · simpa [hp] using hbad
  exact hred.trans (hK _ (rerun setup E₁) _ hL fun p => (proj (out p.2.1.1)).getD x₀)

/-- Unified node type for 1-hop outer-shrink (`EP1` compact single) + inner aggregation + IxVM
trees. Both `.outer` and `.inner` nodes are genuinely verified by their respective verifiers. -/
inductive OuterAggrNode : Type
  | outer (o : ByteNode)
  | inner (n : ByteNode)

/-- Key-family dispatcher for `OuterAggrNode`: `true` for outer compact-single shrink proofs,
`false` for inner entry-gated two-key (aggregation + IxVM) nodes. -/
def outerAggrIdx : OuterAggrNode → Option Bool
  | .outer _ => some true
  | .inner _ => some false

/-- Combined setup for 1-hop outer shrink + inner aggregation + IxVM: generates the outer fixed
trace root first, followed by the two inner fixed trace roots. -/
noncomputable def outerAggrSetup (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) :
    OracleComp ByteAns (Digest × (Digest × Digest)) :=
  pairSetup (keygenRoot sysO TO) (twoKeySetup sysA TA sysV TV)

/-- Per-family verifiers for `OuterAggrNode`. -/
noncomputable def outerAggrVerifiers (Pf : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    (kA kV : Key) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV) :
    Bool → RomVerifier ByteAns OuterAggrNode
  | true => liftOptionVerifier
      (fun (x : OuterAggrNode) => match x with | .outer o => some o | .inner _ => none)
      (outerCompactNodeVerifier Pf kO sysO TO hvO)
  | false => liftOptionVerifier
      (fun (x : OuterAggrNode) => match x with | .inner n => some n | .outer _ => none)
      ((twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV).gate (aggrEntryGate kA kV idxA))

/-- Unified dispatching verifier over `OuterAggrNode` (verifies BOTH outer and inner nodes). -/
noncomputable def outerAggrVerifier (Pf : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    (kA kV : Key) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV) :
    RomVerifier ByteAns OuterAggrNode :=
  RomVerifier.dispatch outerAggrIdx (outerAggrVerifiers Pf kO sysO TO hvO kA kV idxA hvA hvV)

/-- Per-family validity predicates for `OuterAggrNode`. -/
def outerAggrGoods (Pf : Profile) (kO : Key) (sysO : System Goldilocks Digest)
    (TO : FixedTrace Goldilocks) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) :
    Bool → Log ByteAns → OuterAggrNode → Prop
  | true => fun l n =>
      (match n with | .outer o => some o | .inner _ => none).elim True (outerGood Pf kO sysO TO l)
  | false => fun l n =>
      (match n with | .inner m => some m | .outer _ => none).elim True
        (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l)

/-- Unified validity predicate over `OuterAggrNode`. -/
def outerAggrGood (Pf : Profile) (kO : Key) (sysO : System Goldilocks Digest)
    (TO : FixedTrace Goldilocks) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) :
    Log ByteAns → OuterAggrNode → Prop :=
  dispatchGood outerAggrIdx (outerAggrGoods Pf kO sysO TO kA kV sysA sysV TA TV)

/-- Unified recursive system over `OuterAggrNode`. -/
noncomputable def outerAggrRecSystem (Pf : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    (kA kV : Key) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → OuterAggrNode → List OuterAggrNode)
    (calls : Log ByteAns → OuterAggrNode → OuterAggrNode → Log ByteAns) :
    RecSystem ByteAns OuterAggrNode where
  verifier := outerAggrVerifier Pf kO sysO TO hvO kA kV idxA hvA hvV
  Good := outerAggrGood Pf kO sysO TO kA kV sysA sysV TA TV
  children := children
  calls := calls

/-- Leaves of `OuterAggrNode` are inner IxVM nodes. -/
def IsOuterAggrLeaf (kA kV : Key) : OuterAggrNode → Prop
  | .outer _ => False
  | .inner n => IsVmNode kA kV n

/-- Leaf statement for `OuterAggrNode`: `VmChildStatementWithCap MAX_BATCH_ROWS`. -/
def OuterAggrLeafHolds (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idxV : ℕ) : OuterAggrNode → Prop
  | .outer _ => True
  | .inner n => VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV n

/-- Inner-node witness predicate for `OuterAggrNode`: `.outer` nodes witness `OuterSourceHolds LO`
(an observed derivation of the recursive verifier) and `.inner` aggregation nodes witness
`AggrExecWitnessed preparedA LA kV`. -/
def OuterAggrInnerWitnessed {sourceO : Aiur.Generic.Source Fp} {entryO : String}
    {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {idxO : ℕ}
    (LO : OuterLink sourceO entryO kO sysO TO idxO
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (kV : Key) : OuterAggrNode → List OuterAggrNode → Prop
  | .outer o, _ =>
      OuterSourceHolds LO
        (compactSingleOf (keyWith kO default).compactShape o.2.1 o.2.2).preamble
  | .inner n, _ => AggrExecWitnessed preparedA LA kV n []

/-- **Proved `AcceptedSound` for 1-hop outer-shrink + inner-aggr + IxVM trees**: every outer
shrink node gives `OuterSourceHolds LO`, every inner aggregation node gives `AggrExecWitnessed`,
and every IxVM leaf gives `VmChildStatementWithCap MAX_BATCH_ROWS`. Zero assumptions! -/
theorem outerShrink_acceptedSound
    {sourceO : Aiur.Generic.Source Fp} {entryO : String}
    {Pf : Profile} (hmaO : Pf.multiArity = true) {kO : Key}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {idxO : ℕ}
    (LO : OuterLink sourceO entryO kO sysO TO idxO
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsysO : kO.toSystem = some sysO) (hckO : kO.check = true) (hwO : kO.wireOk = true)
    (hrootO : kO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → OuterAggrNode → List OuterAggrNode)
    (calls : Log ByteAns → OuterAggrNode → OuterAggrNode → Log ByteAns) :
    AcceptedSound
      (outerAggrRecSystem Pf kO sysO TO hvO kA kV idxA hvA hvV children calls)
      (IsOuterAggrLeaf kA kV) (OuterAggrLeafHolds kA kV sysV TV idxV)
      (OuterAggrInnerWitnessed LO preparedA LA kV) := by
  have hInner := twoKeyEntry_acceptedSound_proved preparedA hsel LA hdecA hchkA hsA
    hdecV hchkV hsV hvA hvV (fun _ _ => []) (fun _ _ _ => []) (idx := idxV)
  refine ⟨fun l node hAcc hG hL => ?_, fun l node hAcc hG hNL => ?_⟩
  · cases node with
    | outer o => cases hL
    | inner n =>
      obtain ⟨G, hGlo, hv⟩ := hAcc
      have hAccIn : Accepts ((twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes hvA hvV).gate (aggrEntryGate kA kV idxA)) l n :=
        ⟨G, hGlo, by simpa [outerAggrRecSystem, outerAggrVerifier, RomVerifier.dispatch,
          outerAggrIdx, outerAggrVerifiers, liftOptionVerifier] using hv⟩
      have hGIn : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n := hG false rfl
      exact hInner.leaf l n hAccIn hGIn hL
  · cases node with
    | outer o =>
      obtain ⟨G, hGlo, hv⟩ := hAcc
      have hAccO : Accepts (outerCompactNodeVerifier Pf kO sysO TO hvO) l o :=
        ⟨G, hGlo, by simpa [outerAggrRecSystem, outerAggrVerifier, RomVerifier.dispatch,
          outerAggrIdx, outerAggrVerifiers, liftOptionVerifier] using hv⟩
      have hGO : outerGood Pf kO sysO TO l o := hG true rfl
      exact outerCompact_acceptedSound hmaO LO hsysO hckO hwO hrootO hvO hAccO hGO
    | inner n =>
      obtain ⟨G, hGlo, hv⟩ := hAcc
      have hAccIn : Accepts ((twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes hvA hvV).gate (aggrEntryGate kA kV idxA)) l n :=
        ⟨G, hGlo, by simpa [outerAggrRecSystem, outerAggrVerifier, RomVerifier.dispatch,
          outerAggrIdx, outerAggrVerifiers, liftOptionVerifier] using hv⟩
      have hGIn : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n := hG false rfl
      exact hInner.inner l n hAccIn hGIn hNL

/-- **1-hop outer shrink + inner aggregation + IxVM relativized PCD (R24, zero
`ChildKnowledgeAfter`, `allAdversaries`, explicit extractor `R.children`).**
Combines `outerCompact_knowledgeSoundAfter` (`OuterSoundImported`) and
`twoKeyEntry_knowledgeSoundAfter_anySetup` via `knowledgeSoundAfter_dispatch`, and applies
`prob_leaves_not_holds_relativized_le` + `outerShrink_acceptedSound`. -/
theorem outerShrink_relativized_pcd
    {sourceO : Aiur.Generic.Source Fp} {entryO : String}
    {Pf : Profile} (hmaO : Pf.multiArity = true) {vkO : ByteArray} {kO : Key}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {idxO : ℕ}
    (LO : OuterLink sourceO entryO kO sysO TO idxO
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsysO : kO.toSystem = some sysO) (hckO : kO.check = true) (hwO : kO.wireOk = true)
    (hrootO : kO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hsoundO : OuterSoundImported Pf vkO kO sysO TO)
    {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    let NO_b := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let NTO := fixedRootQueries starkModel sysO TO
    let SQO := Pf.bounds.shards * shardQueriesPrunedSponge sysO Pf.bounds.toBounds 32
    let NS_in := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let NS := NTO + NS_in
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) (NTO + NO_b) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      let V := outerAggrVerifier Pf kO sysO TO hvO kA kV idxA hvA hvV
      let V_in := (twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV).gate (aggrEntryGate kA kV idxA)
      let κ₁ : ℕ → ℝ := fun q =>
        let qD := NS + (q + V.queries)
        let qO := NS_in + (NS + (qD + (NTO + NO_b)))
        tightBound 1 NTO NO_b SQO (NTO + (qO + (NTO + NO_b))) ((NTO + (qO + (NTO + NO_b))) * 2) +
        ∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
          NS V_in.queries (NS + (qD + V_in.queries))
          (fun b => (NS + (qD + V_in.queries)) *
            ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) i
      ∀ (children : Log ByteAns → OuterAggrNode → List OuterAggrNode)
        (calls : Log ByteAns → OuterAggrNode → OuterAggrNode → Log ByteAns),
        let R := outerAggrRecSystem Pf kO sysO TO hvO kA kV idxA hvA hvV children calls
        Relativized R →
        ∀ {P : List (List ℕ)} {N : ℕ},
          (∀ p' p, p' <+: p → p ∈ P → p' = [] ∨ p' ∈ P) → P.length ≤ N →
          ∀ (A : Type) (adv : Digest × (Digest × Digest) → OracleComp ByteAns A) (Q : ℕ),
            (∀ k, (adv k).QueryBound Q) →
            ∀ (root : (Digest × (Digest × Digest)) × A → OuterAggrNode),
            prob (fun r l => r.2 = true ∧ ∃ p ∈ [] :: P, ∃ m,
                nodeAt R.children l (root r.1) p = some m ∧
                ((IsOuterAggrLeaf kA kV m ∧ ¬ OuterAggrLeafHolds kA kV sysV TV idxV m) ∨
                 (¬ IsOuterAggrLeaf kA kV m ∧
                   ¬ OuterAggrInnerWitnessed LO preparedA LA kV m (R.children l m))))
              (experiment R.verifier (afterSetup
                (outerAggrSetup sysO TO (sysA.withFixedCommit default) TA
                  (sysV.withFixedCommit default) TV) adv) root) [] ≤
              ((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) := by
  intro NO_b NTO SQO NS_in NS
  obtain ⟨vO, hvO, hKSO⟩ := outerCompact_knowledgeSoundAfter hsysO hckO hwO hrootO hsoundO
  obtain ⟨vA, hvA, vV, hvV, hKSIn⟩ :=
    twoKeyEntry_knowledgeSoundAfter_anySetup hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro V V_in κ₁ children calls R hRel P N hPpre hPlen A adv Q hQ root
  have hSO : (keygenRoot sysO TO).QueryBound NTO := queryBound_keygenRootComp .v6Batch sysO TO
  have hSIn : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS_in :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hSAll : (outerAggrSetup sysO TO (sysA.withFixedCommit default) TA
      (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup hSO hSIn
  let emptyNode : ByteNode := (ByteArray.empty, ByteArray.empty, ByteArray.empty)
  have hKSO_all := knowledgeSoundAfter_liftOption hSAll emptyNode
    (fun (x : OuterAggrNode) => match x with | .outer o => some o | .inner _ => none)
    (knowledgeSoundAfter_pairSetup hSIn hKSO)
  have hKSIn_all := knowledgeSoundAfter_liftOption hSAll emptyNode
    (fun (x : OuterAggrNode) => match x with | .inner n => some n | .outer _ => none)
    (hKSIn hSAll idxA)
  let κPer : Bool → ℕ → ℝ := fun b q =>
    if b then
      let qO := NS_in + (NS + (q + (NTO + NO_b)))
      tightBound 1 NTO NO_b SQO (NTO + (qO + (NTO + NO_b))) ((NTO + (qO + (NTO + NO_b))) * 2)
    else
      ∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS V_in.queries (NS + (q + V_in.queries))
        (fun b => (NS + (q + V_in.queries)) *
          ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) i
  have hKSAll : KnowledgeSoundAfter
      (outerAggrSetup sysO TO (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) V
      (outerAggrGood Pf kO sysO TO kA kV sysA sysV TA TV) κ₁ := by
    have hD := knowledgeSoundAfter_dispatch hSAll outerAggrIdx
      (outerAggrVerifiers Pf kO sysO TO hvO kA kV idxA hvA hvV)
      (outerAggrGoods Pf kO sysO TO kA kV sysA sysV TA TV) κPer
      (fun b => by
        cases b with
        | true => exact hKSO_all
        | false => exact hKSIn_all)
    have heq : (fun q => ∑ i : Bool, κPer i (NS + (q + V.queries))) = κ₁ := by
      funext q
      rw [Fintype.sum_bool]
      rfl
    change KnowledgeSoundAfter _ V (outerAggrGood Pf kO sysO TO kA kV sysA sysV TA TV)
      (fun q => ∑ i : Bool, κPer i (NS + (q + V.queries))) at hD
    rwa [heq] at hD
  have hSound := outerShrink_acceptedSound hmaO LO hsysO hckO hwO hrootO hvO
    preparedA hsel LA hdecA hchkA hsA hdecV hchkV hsV hvA hvV children calls (idxV := idxV)
  exact prob_leaves_not_holds_relativized_le hSAll hKSAll hRel hSound hPpre hPlen adv hQ root

/-- Unified node type for an `(m + 1)`-hop outer shrink chain (`hop 0, ..., hop m`) atop an
entry-gated inner aggregation + IxVM tree. -/
inductive MultiHopAggrNode (m : ℕ) : Type
  | hop (i : Fin (m + 1)) (o : ByteNode)
  | inner (n : ByteNode)

/-- Key-family dispatcher for `MultiHopAggrNode m`: `true` for any outer shrink hop `i : Fin (m+1)`,
`false` for inner aggregation + IxVM nodes. -/
def multiHopAggrIdx {m : ℕ} : MultiHopAggrNode m → Option Bool
  | .hop _ _ => some true
  | .inner _ => some false

/-- Per-family verifiers for `MultiHopAggrNode m` over a universal outer shrinker key `(Pf, kO)`. -/
noncomputable def multiHopAggrVerifiers (m : ℕ) (Pf : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    (kA kV : Key) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV) :
    Bool → RomVerifier ByteAns (MultiHopAggrNode m)
  | true => liftOptionVerifier
      (fun (x : MultiHopAggrNode m) => match x with | .hop _ o => some o | .inner _ => none)
      (outerCompactNodeVerifier Pf kO sysO TO hvO)
  | false => liftOptionVerifier
      (fun (x : MultiHopAggrNode m) => match x with | .inner n => some n | .hop _ _ => none)
      ((twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV).gate (aggrEntryGate kA kV idxA))

/-- Unified dispatching verifier over `MultiHopAggrNode m`. -/
noncomputable def multiHopAggrVerifier (m : ℕ) (Pf : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    (kA kV : Key) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV) :
    RomVerifier ByteAns (MultiHopAggrNode m) :=
  RomVerifier.dispatch multiHopAggrIdx (multiHopAggrVerifiers m Pf kO sysO TO hvO kA kV idxA hvA hvV)

/-- Per-family validity predicates for `MultiHopAggrNode m`. -/
def multiHopAggrGoods (m : ℕ) (Pf : Profile) (kO : Key) (sysO : System Goldilocks Digest)
    (TO : FixedTrace Goldilocks) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) :
    Bool → Log ByteAns → MultiHopAggrNode m → Prop
  | true => fun l n =>
      (match n with | .hop _ o => some o | .inner _ => none).elim True (outerGood Pf kO sysO TO l)
  | false => fun l n =>
      (match n with | .inner x => some x | .hop _ _ => none).elim True
        (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l)

/-- Unified validity predicate over `MultiHopAggrNode m`. -/
def multiHopAggrGood (m : ℕ) (Pf : Profile) (kO : Key) (sysO : System Goldilocks Digest)
    (TO : FixedTrace Goldilocks) (kA kV : Key)
    (sysA sysV : System Goldilocks Digest) (TA TV : FixedTrace Goldilocks) :
    Log ByteAns → MultiHopAggrNode m → Prop :=
  dispatchGood multiHopAggrIdx (multiHopAggrGoods m Pf kO sysO TO kA kV sysA sysV TA TV)

/-- Unified recursive system over `MultiHopAggrNode m`. -/
noncomputable def multiHopAggrRecSystem (m : ℕ) (Pf : Profile) (kO : Key)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    (kA kV : Key) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → MultiHopAggrNode m → List (MultiHopAggrNode m))
    (calls : Log ByteAns → MultiHopAggrNode m → MultiHopAggrNode m → Log ByteAns) :
    RecSystem ByteAns (MultiHopAggrNode m) where
  verifier := multiHopAggrVerifier m Pf kO sysO TO hvO kA kV idxA hvA hvV
  Good := multiHopAggrGood m Pf kO sysO TO kA kV sysA sysV TA TV
  children := children
  calls := calls

def IsMultiHopLeaf {m : ℕ} (kA kV : Key) : MultiHopAggrNode m → Prop
  | .hop _ _ => False
  | .inner n => IsVmNode kA kV n

def MultiHopLeafHolds {m : ℕ} (kA kV : Key) (sysV : System Goldilocks Digest)
    (TV : FixedTrace Goldilocks) (idxV : ℕ) : MultiHopAggrNode m → Prop
  | .hop _ _ => True
  | .inner n => VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV n

def MultiHopInnerWitnessed {m : ℕ} {sourceO : Aiur.Generic.Source Fp} {entryO : String}
    {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {idxO : ℕ}
    (LO : OuterLink sourceO entryO kO sysO TO idxO
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (kV : Key) : MultiHopAggrNode m → List (MultiHopAggrNode m) → Prop
  | .hop _ o, _ =>
      OuterSourceHolds LO
        (compactSingleOf (keyWith kO default).compactShape o.2.1 o.2.2).preamble
  | .inner n, _ => AggrExecWitnessed preparedA LA kV n []

/-- **Proved `AcceptedSound` for `(m + 1)`-hop outer shrink chains + inner aggregation + IxVM
trees**: every hop `i : Fin (m + 1)` satisfies `OuterSourceHolds LO`, every inner aggregation node
satisfies `AggrExecWitnessed`, and every IxVM leaf satisfies `VmChildStatementWithCap`. -/
theorem multiHopShrink_acceptedSound (m : ℕ)
    {sourceO : Aiur.Generic.Source Fp} {entryO : String}
    {Pf : Profile} (hmaO : Pf.multiArity = true) {kO : Key}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {idxO : ℕ}
    (LO : OuterLink sourceO entryO kO sysO TO idxO
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsysO : kO.toSystem = some sysO) (hckO : kO.check = true) (hwO : kO.wireOk = true)
    (hrootO : kO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    {NO : ℕ}
    {vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) NO vO)
    {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    {NA NV : ℕ} {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    (children : Log ByteAns → MultiHopAggrNode m → List (MultiHopAggrNode m))
    (calls : Log ByteAns → MultiHopAggrNode m → MultiHopAggrNode m → Log ByteAns) :
    AcceptedSound
      (multiHopAggrRecSystem m Pf kO sysO TO hvO kA kV idxA hvA hvV children calls)
      (IsMultiHopLeaf kA kV) (MultiHopLeafHolds kA kV sysV TV idxV)
      (MultiHopInnerWitnessed LO preparedA LA kV) := by
  have hInner := twoKeyEntry_acceptedSound_proved preparedA hsel LA hdecA hchkA hsA
    hdecV hchkV hsV hvA hvV (fun _ _ => []) (fun _ _ _ => []) (idx := idxV)
  refine ⟨fun l node hAcc hG hL => ?_, fun l node hAcc hG hNL => ?_⟩
  · cases node with
    | hop _ _ => cases hL
    | inner n =>
      obtain ⟨G, hGlo, hv⟩ := hAcc
      have hAccIn : Accepts ((twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes hvA hvV).gate (aggrEntryGate kA kV idxA)) l n :=
        ⟨G, hGlo, by simpa [multiHopAggrRecSystem, multiHopAggrVerifier, RomVerifier.dispatch,
          multiHopAggrIdx, multiHopAggrVerifiers, liftOptionVerifier] using hv⟩
      have hGIn : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n := hG false rfl
      exact hInner.leaf l n hAccIn hGIn hL
  · cases node with
    | hop _ o =>
      obtain ⟨G, hGlo, hv⟩ := hAcc
      have hAccO : Accepts (outerCompactNodeVerifier Pf kO sysO TO hvO) l o :=
        ⟨G, hGlo, by simpa [multiHopAggrRecSystem, multiHopAggrVerifier, RomVerifier.dispatch,
          multiHopAggrIdx, multiHopAggrVerifiers, liftOptionVerifier] using hv⟩
      have hGO : outerGood Pf kO sysO TO l o := hG true rfl
      exact outerCompact_acceptedSound hmaO LO hsysO hckO hwO hrootO hvO hAccO hGO
    | inner n =>
      obtain ⟨G, hGlo, hv⟩ := hAcc
      have hAccIn : Accepts ((twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes hvA hvV).gate (aggrEntryGate kA kV idxA)) l n :=
        ⟨G, hGlo, by simpa [multiHopAggrRecSystem, multiHopAggrVerifier, RomVerifier.dispatch,
          multiHopAggrIdx, multiHopAggrVerifiers, liftOptionVerifier] using hv⟩
      have hGIn : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n := hG false rfl
      exact hInner.inner l n hAccIn hGIn hNL

/-- **`(m + 1)`-hop outer shrink chain + inner aggregation + IxVM relativized PCD (R24).** -/
theorem multiHopShrink_relativized_pcd (m : ℕ)
    {sourceO : Aiur.Generic.Source Fp} {entryO : String}
    {Pf : Profile} (hmaO : Pf.multiArity = true) {vkO : ByteArray} {kO : Key}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {idxO : ℕ}
    (LO : OuterLink sourceO entryO kO sysO TO idxO
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hsysO : kO.toSystem = some sysO) (hckO : kO.check = true) (hwO : kO.wireOk = true)
    (hrootO : kO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hsoundO : OuterSoundImported Pf vkO kO sysO TO)
    {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest} {idxV idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    let NO_b := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let NTO := fixedRootQueries starkModel sysO TO
    let SQO := Pf.bounds.shards * shardQueriesPrunedSponge sysO Pf.bounds.toBounds 32
    let NS_in := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let NS := NTO + NS_in
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO) (NTO + NO_b) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      let V := multiHopAggrVerifier m Pf kO sysO TO hvO kA kV idxA hvA hvV
      let V_in := (twoKeyVerifier (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        hvA hvV).gate (aggrEntryGate kA kV idxA)
      let κ₁ : ℕ → ℝ := fun q =>
        let qD := NS + (q + V.queries)
        let qO := NS_in + (NS + (qD + (NTO + NO_b)))
        tightBound 1 NTO NO_b SQO (NTO + (qO + (NTO + NO_b))) ((NTO + (qO + (NTO + NO_b))) * 2) +
        ∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
          NS V_in.queries (NS + (qD + V_in.queries))
          (fun b => (NS + (qD + V_in.queries)) *
            ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) i
      ∀ (children : Log ByteAns → MultiHopAggrNode m → List (MultiHopAggrNode m))
        (calls : Log ByteAns → MultiHopAggrNode m → MultiHopAggrNode m → Log ByteAns),
        let R := multiHopAggrRecSystem m Pf kO sysO TO hvO kA kV idxA hvA hvV children calls
        Relativized R →
        ∀ {P : List (List ℕ)} {N : ℕ},
          (∀ p' p, p' <+: p → p ∈ P → p' = [] ∨ p' ∈ P) → P.length ≤ N →
          ∀ (A : Type) (adv : Digest × (Digest × Digest) → OracleComp ByteAns A) (Q : ℕ),
            (∀ k, (adv k).QueryBound Q) →
            ∀ (root : (Digest × (Digest × Digest)) × A → MultiHopAggrNode m),
            prob (fun r l => r.2 = true ∧ ∃ p ∈ [] :: P, ∃ x,
                nodeAt R.children l (root r.1) p = some x ∧
                ((IsMultiHopLeaf kA kV x ∧ ¬ MultiHopLeafHolds kA kV sysV TV idxV x) ∨
                 (¬ IsMultiHopLeaf kA kV x ∧
                   ¬ MultiHopInnerWitnessed LO preparedA LA kV x (R.children l x))))
              (experiment R.verifier (afterSetup
                (outerAggrSetup sysO TO (sysA.withFixedCommit default) TA
                  (sysV.withFixedCommit default) TV) adv) root) [] ≤
              ((N + 1 : ℕ) : ℝ) * κ₁ (NS + (Q + R.verifier.queries)) := by
  intro NO_b NTO SQO NS_in NS
  obtain ⟨vO, hvO, hKSO⟩ := outerCompact_knowledgeSoundAfter hsysO hckO hwO hrootO hsoundO
  obtain ⟨vA, hvA, vV, hvV, hKSIn⟩ :=
    twoKeyEntry_knowledgeSoundAfter_anySetup hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro V V_in κ₁ children calls R hRel P N hPpre hPlen A adv Q hQ root
  have hSO : (keygenRoot sysO TO).QueryBound NTO := queryBound_keygenRootComp .v6Batch sysO TO
  have hSIn : (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default)
      TV).QueryBound NS_in :=
    queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
      (queryBound_keygenRootComp .v6Batch _ _)
  have hSAll : (outerAggrSetup sysO TO (sysA.withFixedCommit default) TA
      (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup hSO hSIn
  let emptyNode : ByteNode := (ByteArray.empty, ByteArray.empty, ByteArray.empty)
  have hKSO_all := knowledgeSoundAfter_liftOption hSAll emptyNode
    (fun (x : MultiHopAggrNode m) => match x with | .hop _ o => some o | .inner _ => none)
    (knowledgeSoundAfter_pairSetup hSIn hKSO)
  have hKSIn_all := knowledgeSoundAfter_liftOption hSAll emptyNode
    (fun (x : MultiHopAggrNode m) => match x with | .inner n => some n | .hop _ _ => none)
    (hKSIn hSAll idxA)
  let κPer : Bool → ℕ → ℝ := fun b q =>
    if b then
      let qO := NS_in + (NS + (q + (NTO + NO_b)))
      tightBound 1 NTO NO_b SQO (NTO + (qO + (NTO + NO_b))) ((NTO + (qO + (NTO + NO_b))) * 2)
    else
      ∑ i : Bool, twoKeyTightErr (aiurProfile kA) (aiurProfile kV)
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        NS V_in.queries (NS + (q + V_in.queries))
        (fun b => (NS + (q + V_in.queries)) *
          ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) i
  have hKSAll : KnowledgeSoundAfter
      (outerAggrSetup sysO TO (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) V
      (multiHopAggrGood m Pf kO sysO TO kA kV sysA sysV TA TV) κ₁ := by
    have hD := knowledgeSoundAfter_dispatch hSAll multiHopAggrIdx
      (multiHopAggrVerifiers m Pf kO sysO TO hvO kA kV idxA hvA hvV)
      (multiHopAggrGoods m Pf kO sysO TO kA kV sysA sysV TA TV) κPer
      (fun b => by
        cases b with
        | true => exact hKSO_all
        | false => exact hKSIn_all)
    have heq : (fun q => ∑ i : Bool, κPer i (NS + (q + V.queries))) = κ₁ := by
      funext q
      rw [Fintype.sum_bool]
      rfl
    change KnowledgeSoundAfter _ V (multiHopAggrGood m Pf kO sysO TO kA kV sysA sysV TA TV)
      (fun q => ∑ i : Bool, κPer i (NS + (q + V.queries))) at hD
    rwa [heq] at hD
  have hSound := multiHopShrink_acceptedSound m hmaO LO hsysO hckO hwO hrootO hvO
    preparedA hsel LA hdecA hchkA hsA hdecV hchkV hsV hvA hvV children calls (idxV := idxV)
  exact prob_leaves_not_holds_relativized_le hSAll hKSAll hRel hSound hPpre hPlen adv hQ root

end OuterShrinkNodes

/-! ## 12. Three-Key Mixed `IxVM-A`/`IxVM-C` 122-Bit Relativized PCD

Instantiates `RecursionPinned.threeKeyRecSystem` (`MixedKeyId`: `.aggr`, `.ixvmA`, `.ixvmC`) with
CertiFRI's simultaneous tight knowledge theorem, proved `AcceptedSound` on all three families
(handwritten `IxVM-A` leaves, compiled `IxVM-C` leaves, and inner `ix_aggr` nodes), and an explicit
122-bit work discharge (`3 * work / 2^124 ≤ work / 2^122`). -/

section MixedIxvmAC

open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAccepted
  verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight)
open Cryptix.CertiFRI.P3.TranscriptSim (transcriptLoad)
open Ix.Cert.ProgramBridge (pair_consumer circuitSoundOf_true tupleArgs tupleWords)

/-- Transcript-load weights of the three verifying-key families in a mixed `IxVM-A`/`IxVM-C` tree. -/
def threeKeyLoad (PA PVA PVC : Profile) : MixedKeyId → DomainSep.KeyedInput → ℕ
  | .aggr => transcriptLoad .v6Batch (PA.bounds.shards + 1)
  | .ixvmA => transcriptLoad .v6Batch (PVA.bounds.shards + 1)
  | .ixvmC => transcriptLoad .v6Batch (PVC.bounds.shards + 1)

/-- Tight per-family errors for the three-key tree at query bound `Q` and loads `W`. -/
noncomputable def threeKeyTightErr (PA PVA PVC : Profile)
    (sysA sysVA sysVC : System Goldilocks Digest) (TA TVA TVC : FixedTrace Goldilocks)
    (NS ND Q : ℕ) (W : MixedKeyId → ℕ) : MixedKeyId → ℝ
  | .aggr => keyTightErr PA sysA TA ((NS + Q) + ND)
      (NS * (PA.bounds.shards + 1) + W .aggr + ND * (PA.bounds.shards + 1))
  | .ixvmA => keyTightErr PVA sysVA TVA ((NS + Q) + ND)
      (NS * (PVA.bounds.shards + 1) + W .ixvmA + ND * (PVA.bounds.shards + 1))
  | .ixvmC => keyTightErr PVC sysVC TVC ((NS + Q) + ND)
      (NS * (PVC.bounds.shards + 1) + W .ixvmC + ND * (PVC.bounds.shards + 1))

private theorem threeKeyTightErr_nonneg (PA PVA PVC : Profile)
    (sysA sysVA sysVC : System Goldilocks Digest) (TA TVA TVC : FixedTrace Goldilocks)
    (NS ND Q : ℕ) (W : MixedKeyId → ℕ) (i : MixedKeyId) :
    0 ≤ threeKeyTightErr PA PVA PVC sysA sysVA sysVC TA TVA TVC NS ND Q W i := by
  cases i <;> exact simBound_nonneg _ _ _ _

/-- Entry-claim gate for the three-key tree: aggregation nodes must carry `entryClaimOk idxA`. -/
noncomputable def threeKeyEntryGate (kA kVA kVC : Key) (idxA : ℕ) (n : ByteNode) : Bool :=
  if threeKeyFamilyIdx kA kVA kVC n == some .aggr then entryClaimOk idxA n else true

theorem threeKeyEntryGate_eq_true_iff {kA kVA kVC : Key} {idxA : ℕ} {n : ByteNode} :
    threeKeyEntryGate kA kVA kVC idxA n = true ↔
      (IsThreeKeyAggrNode kA kVA kVC n → entryClaimOk idxA n = true) := by
  unfold threeKeyEntryGate IsThreeKeyAggrNode
  cases h : threeKeyFamilyIdx kA kVA kVC n with
  | none => simp
  | some id =>
    cases id <;> simp

/-- Entry-gated three-key recursive system for mixed `IxVM-A`/`IxVM-C` aggregation trees. -/
noncomputable def threeKeyEntryRecSystem (PA PVA PVC : Profile) (kA kVA kVC : Key)
    (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    {sysA sysVA sysVC : System Goldilocks Digest} {TA TVA TVC : FixedTrace Goldilocks}
    {NA NVA NVC : ℕ}
    {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckOf PA kA sysA TA) NA vA)
    (hvVA : ComputesByteVerifier (fixedCheckOf PVA kVA sysVA TVA) NVA vVA)
    (hvVC : ComputesByteVerifier (fixedCheckOf PVC kVC sysVC TVC) NVC vVC)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) : RecSystem ByteAns ByteNode :=
  (threeKeyRecSystem PA PVA PVC kA kVA kVC msgsOf hvA hvVA hvVC children calls).gate
    (threeKeyEntryGate kA kVA kVC idxA)

private theorem sum_mixedKeyId (f : MixedKeyId → ℝ) :
    (∑ i : MixedKeyId, f i) = f .aggr + f .ixvmA + f .ixvmC := by
  change (({MixedKeyId.aggr, MixedKeyId.ixvmA, MixedKeyId.ixvmC} : Finset MixedKeyId).sum f) = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private theorem three_div_124_le_122 {p₁ p₂ p₃ T : ℝ}
    (h1 : p₁ ≤ T / 2 ^ 124) (h2 : p₂ ≤ T / 2 ^ 124) (h3 : p₃ ≤ T / 2 ^ 124) (hT : 0 ≤ T) :
    p₁ + p₂ + p₃ ≤ T / 2 ^ 122 := by
  linarith

/-- **Three-key 122-bit work discharge**: the capped sum of the three keys' tight errors is at most
`((NS + Q) + ND + max (W .aggr) (max (W .ixvmA) (W .ixvmC))) / 2 ^ 122`. -/
theorem threeKeyTightErr_sum_bits_122
    {vkA vkVA vkVC : ByteArray} {kA kVA kVC : Key}
    {TA TVA TVC : FixedTrace Goldilocks} {sysA sysVA sysVC : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecVA : decodeKey vkVA = some kVA)
    (hchkVA : (aiurProfile kVA).keyChecksPinnedImported .binary vkVA TVA false true = true)
    (hsVA : kVA.toPinnedSystem = some sysVA)
    (hdecVC : decodeKey vkVC = some kVC)
    (hchkVC : (aiurProfile kVC).keyChecksPinnedImported .binary vkVC TVC false true = true)
    (hsVC : kVC.toPinnedSystem = some sysVC)
    {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (hvVA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kVA) kVA (sysVA.withFixedCommit default) TVA)
      (nodeQueries (aiurProfile kVA) (sysVA.withFixedCommit default) TVA) vVA)
    (hvVC : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kVC) kVC (sysVC.withFixedCommit default) TVC)
      (nodeQueries (aiurProfile kVC) (sysVC.withFixedCommit default) TVC) vVC)
    (idxA : ℕ) (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (Q : ℕ) (W : MixedKeyId → ℕ) :
    let R := threeKeyEntryRecSystem (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
      kA kVA kVC proofMessagesBytes idxA hvA hvVA hvVC children calls
    let NS := (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysVA.withFixedCommit default) TVA) +
      fixedRootQueries starkModel (sysVC.withFixedCommit default) TVC
    min 1 (∑ i : MixedKeyId, threeKeyTightErr (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
        (sysA.withFixedCommit default) (sysVA.withFixedCommit default)
        (sysVC.withFixedCommit default) TA TVA TVC NS R.verifier.queries Q W i) ≤
      (((NS + Q) + R.verifier.queries + max (W .aggr) (max (W .ixvmA) (W .ixvmC)) : ℕ) : ℝ) /
        2 ^ 122 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysVA', hsVA', -, -, -, -, -, hchkVA', htsVA⟩ := deployed_family hdecVA hchkVA
  obtain ⟨sysVC', hsVC', -, -, -, -, -, hchkVC', htsVC⟩ := deployed_family hdecVC hchkVC
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eVA : sysVA' = sysVA := Option.some.inj (hsVA'.symm.trans hsVA)
  have eVC : sysVC' = sysVC := Option.some.inj (hsVC'.symm.trans hsVC)
  subst sysA'; subst sysVA'; subst sysVC'
  obtain ⟨hwA, -, hksA, hTA, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwVA, -, hksVA, hTVA, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkVA' htsVA
  obtain ⟨hwVC, -, hksVC, hTVC, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkVC' htsVC
  have hSA : (aiurProfile kA).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kA
  have hSVA : (aiurProfile kVA).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kVA
  have hSVC : (aiurProfile kVC).bounds.shards ≤ 2 ^ 16 := aiurProfile_shards_le kVC
  have hNTA : fixedRootQueries starkModel (sysA.withFixedCommit default) TA ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTA
  have hNTVA : fixedRootQueries starkModel (sysVA.withFixedCommit default) TVA ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTVA
  have hNTVC : fixedRootQueries starkModel (sysVC.withFixedCommit default) TVC ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTVC
  have hqA : (sysA.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwA hksA
  have hqVA : (sysVA.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwVA hksVA
  have hqVC : (sysVC.withFixedCommit default).fri.numQueries < 2 ^ 16 :=
    numQueries_lt_of_keyWith_toPinnedSystem hwVC hksVC
  set R := threeKeyEntryRecSystem (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
    kA kVA kVC proofMessagesBytes idxA hvA hvVA hvVC children calls
  set NTA := fixedRootQueries starkModel (sysA.withFixedCommit default) TA
  set NTVA := fixedRootQueries starkModel (sysVA.withFixedCommit default) TVA
  set NTVC := fixedRootQueries starkModel (sysVC.withFixedCommit default) TVC
  set NA := ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
    (aiurProfile kA).bounds.shards
  set NVA := ByteQueries.pinnedBatchQueries (sysVA.withFixedCommit default).fri.numQueries
    (aiurProfile kVA).bounds.shards
  set NVC := ByteQueries.pinnedBatchQueries (sysVC.withFixedCommit default).fri.numQueries
    (aiurProfile kVC).bounds.shards
  set NS := (NTA + NTVA) + NTVC
  set ND := R.verifier.queries
  have hND_eq : ND = max (NTA + NA) (max (NTVA + NVA) (NTVC + NVC)) := by
    change (({MixedKeyId.aggr, MixedKeyId.ixvmA, MixedKeyId.ixvmC} : Finset MixedKeyId).sup
      (fun id => (threeKeyVerifiers (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
        kA kVA kVC proofMessagesBytes hvA hvVA hvVC id).queries)) = _
    rw [Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
    simp only [threeKeyVerifiers, fixedNodeVerifier, nodeQueries, NTA, NTVA, NTVC, NA, NVA, NVC]
  have hNA_le : NA ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NA = ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
      (aiurProfile kA).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSA (by omega)) 2304
  have hNVA_le : NVA ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NVA = ByteQueries.pinnedBatchQueries (sysVA.withFixedCommit default).fri.numQueries
      (aiurProfile kVA).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSVA (by omega)) 2304
  have hNVC_le : NVC ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [show NVC = ByteQueries.pinnedBatchQueries (sysVC.withFixedCommit default).fri.numQueries
      (aiurProfile kVC).bounds.shards from rfl, ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSVC (by omega)) 2304
  have hB : NS + ND ≤ 2 ^ 48 := by rw [hND_eq]; omega
  have hSQA : (aiurProfile kA).bounds.shards *
      shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysA.withFixedCommit default) (aiurProfile kA).bounds NTA hSA
    have hle : NTA + (NTA + NA) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hSQVA : (aiurProfile kVA).bounds.shards *
      shardQueriesPinnedSponge (sysVA.withFixedCommit default) (aiurProfile kVA).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysVA.withFixedCommit default) (aiurProfile kVA).bounds NTVA hSVA
    have hle : NTVA + (NTVA + NVA) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  have hSQVC : (aiurProfile kVC).bounds.shards *
      shardQueriesPinnedSponge (sysVC.withFixedCommit default) (aiurProfile kVC).bounds.toBounds 32 ≤
      2 * (NS + ND) := by
    have h1 := pinnedSQ_le_two_mul_16 (sysVC.withFixedCommit default) (aiurProfile kVC).bounds NTVC hSVC
    have hle : NTVC + (NTVC + NVC) ≤ NS + ND := by rw [hND_eq]; omega
    omega
  set Wmax := max (W .aggr) (max (W .ixvmA) (W .ixvmC))
  have hA124 : min 1 (threeKeyTightErr (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
        (sysA.withFixedCommit default) (sysVA.withFixedCommit default)
        (sysVC.withFixedCommit default) TA TVA TVC NS ND Q W .aggr) ≤
      (((NS + Q) + ND + Wmax : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kA).bounds.shards NTA
      ((aiurProfile kA).bounds.shards *
        shardQueriesPinnedSponge (sysA.withFixedCommit default) (aiurProfile kA).bounds.toBounds 32)
      NS ND Q (W .aggr) hSA hB (by omega) hSQA
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W .aggr ≤ (NS + Q) + ND + Wmax)
  have hVA124 : min 1 (threeKeyTightErr (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
        (sysA.withFixedCommit default) (sysVA.withFixedCommit default)
        (sysVC.withFixedCommit default) TA TVA TVC NS ND Q W .ixvmA) ≤
      (((NS + Q) + ND + Wmax : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kVA).bounds.shards NTVA
      ((aiurProfile kVA).bounds.shards *
        shardQueriesPinnedSponge (sysVA.withFixedCommit default) (aiurProfile kVA).bounds.toBounds 32)
      NS ND Q (W .ixvmA) hSVA hB (by omega) hSQVA
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W .ixvmA ≤ (NS + Q) + ND + Wmax)
  have hVC124 : min 1 (threeKeyTightErr (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
        (sysA.withFixedCommit default) (sysVA.withFixedCommit default)
        (sysVC.withFixedCommit default) TA TVA TVC NS ND Q W .ixvmC) ≤
      (((NS + Q) + ND + Wmax : ℕ) : ℝ) / 2 ^ 124 := by
    have h0 := simBound_setup_bits_124 (aiurProfile kVC).bounds.shards NTVC
      ((aiurProfile kVC).bounds.shards *
        shardQueriesPinnedSponge (sysVC.withFixedCommit default) (aiurProfile kVC).bounds.toBounds 32)
      NS ND Q (W .ixvmC) hSVC hB (by omega) hSQVC
    refine h0.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact_mod_cast (by omega : (NS + Q) + ND + W .ixvmC ≤ (NS + Q) + ND + Wmax)
  set err := threeKeyTightErr (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
      (sysA.withFixedCommit default) (sysVA.withFixedCommit default)
      (sysVC.withFixedCommit default) TA TVA TVC NS ND Q W
  change min 1 (∑ i : MixedKeyId, err i) ≤ (((NS + Q) + ND + Wmax : ℕ) : ℝ) / 2 ^ 122
  rw [sum_mixedKeyId]
  have h12 := min_one_add_le_add_min_one
    (add_nonneg (threeKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ .aggr)
      (threeKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ .ixvmA) : 0 ≤ err .aggr + err .ixvmA)
    (threeKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ .ixvmC : 0 ≤ err .ixvmC)
  have h1 := min_one_add_le_add_min_one
    (threeKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ .aggr : 0 ≤ err .aggr)
    (threeKeyTightErr_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ .ixvmA : 0 ≤ err .ixvmA)
  exact (h12.trans (add_le_add h1 le_rfl)).trans
    (three_div_124_le_122 hA124 hVA124 hVC124 (Nat.cast_nonneg _))

/-- Mixed leaf statement for a three-key `IxVM-A`/`IxVM-C` tree: `IxVM-A` leaves satisfy `LeafFacts`
at `kVA`, and `IxVM-C` leaves satisfy `LeafFactsWithCap MAX_BATCH_ROWS` at `kVC`. -/
def MixedLeafHolds (kA kVA kVC : Key) (sysVA sysVC : System Goldilocks Digest)
    (TVA TVC : FixedTrace Goldilocks) (idxVA idxVC : ℕ) (n : ByteNode) : Prop :=
  (IsThreeKeyVmANode kA kVA kVC n → ∀ d : Digest16, ClaimsFor idxVA d n.2.1 →
    LeafFacts kVA sysVA TVA idxVA d (pinnedBatchOf n.2.2).batch.preamble) ∧
  (IsThreeKeyVmCNode kA kVA kVC n → ∀ d : Digest16, ClaimsFor idxVC d n.2.1 →
    LeafFactsWithCap MAX_BATCH_ROWS kVC sysVC TVC idxVC d (pinnedBatchOf n.2.2).batch.preamble)

/-- Inner aggregation witness predicate for a three-key mixed tree. -/
def ThreeKeyAggrExecWitnessed {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    {kA : Key} {sysA : System Goldilocks Digest} {TA : FixedTrace Goldilocks} {idxA : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (kVA kVC : Key) (n : ByteNode) (_cs : List ByteNode) : Prop :=
  IsThreeKeyAggrNode kA kVA kVC n ∧
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn ixAggrEntry (aggrArgsOfPreamble idxA n) value heap calls ∧
      ∃ rom : Aiur.WidthROM Fp, rom.Valid ∧ rom.entries.length ≤ 2 ^ 39 ∧
        Aiur.Generic.SourceSemantics.CallsInROM (LA.cert.compiled.traceROM rom) calls

/-- **Proved `AcceptedSound` for three-key mixed `IxVM-A`/`IxVM-C` trees** (all three families
discharged with zero assumptions). -/
theorem threeKeyEntry_acceptedSound_proved {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {vkA vkVA vkVC : ByteArray} {kA kVA kVC : Key}
    {TA TVA TVC : FixedTrace Goldilocks} {sysA sysVA sysVC : System Goldilocks Digest}
    {idxA idxVA idxVC : ℕ}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecVA : decodeKey vkVA = some kVA)
    (hchkVA : (aiurProfile kVA).keyChecksPinnedImported .binary vkVA TVA false true = true)
    (hsVA : kVA.toPinnedSystem = some sysVA)
    (hdecVC : decodeKey vkVC = some kVC)
    (hchkVC : (aiurProfile kVC).keyChecksPinnedImported .binary vkVC TVC false true = true)
    (hsVC : kVC.toPinnedSystem = some sysVC)
    {NA NVA NVC : ℕ} {vA vVA vVC : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvVA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kVA) kVA (sysVA.withFixedCommit default) TVA) NVA vVA)
    (hvVC : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kVC) kVC (sysVC.withFixedCommit default) TVC) NVC vVC)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    AcceptedSound
      (threeKeyEntryRecSystem (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
        kA kVA kVC proofMessagesBytes idxA hvA hvVA hvVC children calls)
      (IsThreeKeyLeafNode kA kVA kVC)
      (MixedLeafHolds kA kVA kVC sysVA sysVC TVA TVC idxVA idxVC)
      (ThreeKeyAggrExecWitnessed preparedA LA kVA kVC) := by
  unfold threeKeyEntryRecSystem
  obtain ⟨hrootA, hdecKA, hfixedA⟩ := vm_key_facts hdecA hchkA hsA
  obtain ⟨hrootVA, hdecKVA, hfixedVA⟩ := vm_key_facts hdecVA hchkVA hsVA
  obtain ⟨hrootVC, hdecKVC, hfixedVC⟩ := vm_key_facts hdecVC hchkVC hsVC
  refine acceptedSound_gate_iff.mpr ⟨fun l n hAcc _ hG _ => ⟨fun hVA d hcl => ?_, fun hVC d hcl => ?_⟩,
    fun l n hAcc hg hG hNL => ?_⟩
  · obtain ⟨G, -, hv⟩ := hAcc
    have hVA' : threeKeyFamilyIdx kA kVA kVC n = some .ixvmA := hVA
    simp only [threeKeyRecSystem, threeKeyVerifier, RomVerifier.dispatch, hVA', Option.elim,
      threeKeyVerifiers, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
    exact leafFacts_of_accepted hsVA hrootVA hdecKVA hfixedVA hv.2.1 hv.2.2.1 hv.2.2.2 hcl
      (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds
        (hG .ixvmA hVA'))
  · obtain ⟨G, -, hv⟩ := hAcc
    have hVC' : threeKeyFamilyIdx kA kVA kVC n = some .ixvmC := hVC
    simp only [threeKeyRecSystem, threeKeyVerifier, RomVerifier.dispatch, hVC', Option.elim,
      threeKeyVerifiers, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
    exact leafFactsWithCap_max_iff.mpr
      (leafFacts_of_accepted hsVC hrootVC hdecKVC hfixedVC hv.2.1 hv.2.2.1 hv.2.2.2 hcl
        (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds
          (hG .ixvmC hVC')))
  · have hA : IsThreeKeyAggrNode kA kVA kVC n := isThreeKeyAggrNode_of_accepts_of_not_leaf hAcc hNL
    have hEntry : entryClaimOk idxA n = true := threeKeyEntryGate_eq_true_iff.mp hg hA
    obtain ⟨G, -, hv⟩ := hAcc
    have hA' : threeKeyFamilyIdx kA kVA kVC n = some .aggr := hA
    simp only [threeKeyRecSystem, threeKeyVerifier, RomVerifier.dispatch, hA', Option.elim,
      threeKeyVerifiers, fixedNodeVerifier, Bool.and_eq_true, familyGate, decide_eq_true_eq] at hv
    obtain ⟨e, he⟩ := hv.2.1
    obtain ⟨G', hG'⟩ := hv.2.2.1
    rw [he] at hG'
    obtain ⟨hm, hr, hh, ht, hl, -⟩ := Ix.Cert.IxVMBridge.facts_of_accepted
      (o := (n.2.1, proofMessagesBytes n.2.2, n.2.2)) hsA hrootA hdecKA hfixedA hG' hv.2.2.2
    have hbase : BatchStatementHoldsFieldPlainBase starkModel sysA TA Goldilocks.toZMod
        (aiurProfile kA).bounds (pinnedBatchOf n.2.2).batch.preamble :=
      Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes.holds (hG .aggr hA')
    obtain ⟨a, b, -, hclaims, hargs⟩ := aggrClaimPairOf_of_entryClaimOk hEntry
    obtain ⟨value, heap, calls, hobs, hrom, -⟩ :=
      pair_consumer LA hbase hm hr hh ht hl hclaims (fun _ _ => True)
        (circuitSoundOf_true preparedA.environment.source sel.resolved.name
          (tupleArgs (widths := [8, 8])))
    refine ⟨hA, value, heap, calls, ⟨sel, hsel, ?_⟩, hrom⟩
    rw [hargs]
    exact hobs

/-- **Three-Key Mixed `IxVM-A`/`IxVM-C` 122-Bit Relativized All-Depth PCD (R24).**
For `allAdversaries` with `Q` queries and transcript loads `W : MixedKeyId → ℕ`, in any relativized
three-key entry-gated tree `R`, every `IxVM-A` leaf satisfies `ConsumerHolds`, every `IxVM-C` leaf
satisfies `CompiledIxVMExecBounded LC`, and every inner aggregation node satisfies
`ThreeKeyAggrExecWitnessed`, except with probability `≤ work / 2 ^ 122`. -/
theorem mixedIxvmAC_relativized_pcd_bits_122
    {progA : Aiur.Modules.Program Fp}
    (preparedA : Aiur.Modules.Prepared progA)
    {sel : Aiur.Modules.Selection progA preparedA.environment.assembly.instances}
    (hsel : preparedA.find? ixAggrEntry = some sel)
    {sourceC : Aiur.Generic.Source Fp} {entryC : String}
    {vkA vkVA vkVC : ByteArray} {kA kVA kVC : Key}
    {TA TVA TVC : FixedTrace Goldilocks} {sysA sysVA sysVC : System Goldilocks Digest}
    {idxA idxVA idxVC : ℕ} {argsOfC : Digest16 → List (Aiur.SourceValue Fp)}
    (LA : ProgramLink preparedA.environment.source sel.resolved.name kA sysA TA idxA
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (LVA : IxVMLink kVA sysVA TVA idxVA)
    (LVC : ProgramLink sourceC entryC kVC sysVC TVC idxVC argsOfC (fun d => List.ofFn d))
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecVA : decodeKey vkVA = some kVA)
    (hchkVA : (aiurProfile kVA).keyChecksPinnedImported .binary vkVA TVA false true = true)
    (hsVA : kVA.toPinnedSystem = some sysVA)
    (hdecVC : decodeKey vkVC = some kVC)
    (hchkVC : (aiurProfile kVC).keyChecksPinnedImported .binary vkVC TVC false true = true)
    (hsVC : kVC.toPinnedSystem = some sysVC)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vVA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvVA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kVA) kVA (sysVA.withFixedCommit default) TVA)
        (nodeQueries (aiurProfile kVA) (sysVA.withFixedCommit default) TVA) vVA)
      (vVC : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvVC : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kVC) kVC (sysVC.withFixedCommit default) TVC)
        (nodeQueries (aiurProfile kVC) (sysVC.withFixedCommit default) TVC) vVC),
      ∀ (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := threeKeyEntryRecSystem (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
          kA kVA kVC proofMessagesBytes idxA hvA hvVA hvVC children calls
        Relativized R →
        ∀ (A : Type) (adv : (Digest × Digest) × Digest → OracleComp ByteAns A) (Q : ℕ),
          (∀ k, (adv k).QueryBound Q) →
          ∀ (root : ((Digest × Digest) × Digest) × A → ByteNode) (W : MixedKeyId → ℕ),
          LoadBounded (threeKeyLoad (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)) W
            A adv root →
          let NS := (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries starkModel (sysVA.withFixedCommit default) TVA) +
            fixedRootQueries starkModel (sysVC.withFixedCommit default) TVC
          prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (m : ByteNode),
              nodeAt R.children l (root r.1) p = some m ∧
              ((IsThreeKeyVmANode kA kVA kVC m ∧
                ¬ ∀ dd : Digest16, ClaimsFor idxVA dd m.2.1 → ConsumerHolds dd) ∨
               (IsThreeKeyVmCNode kA kVA kVC m ∧
                ¬ ∀ dd : Digest16, ClaimsFor idxVC dd m.2.1 → CompiledIxVMExecBounded LVC dd) ∨
               (¬ IsThreeKeyLeafNode kA kVA kVC m ∧
                ¬ ThreeKeyAggrExecWitnessed preparedA LA kVA kVC m (R.children l m))))
            (experiment R.verifier (afterSetup
              (threeKeySetup (sysA.withFixedCommit default) TA
                (sysVA.withFixedCommit default) TVA
                (sysVC.withFixedCommit default) TVC) adv) root) [] ≤
            (((NS + Q) + R.verifier.queries +
              max (W .aggr) (max (W .ixvmA) (W .ixvmC)) : ℕ) : ℝ) / 2 ^ 122 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysVA', hsVA', -, -, -, -, -, hchkVA', htsVA⟩ := deployed_family hdecVA hchkVA
  obtain ⟨sysVC', hsVC', -, -, -, -, -, hchkVC', htsVC⟩ := deployed_family hdecVC hchkVC
  have eA : sysA' = sysA := Option.some.inj (hsA'.symm.trans hsA)
  have eVA : sysVA' = sysVA := Option.some.inj (hsVA'.symm.trans hsVA)
  have eVC : sysVC' = sysVC := Option.some.inj (hsVC'.symm.trans hsVC)
  subst sysA'; subst sysVA'; subst sysVC'
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwVA, hckVA, hksVA, hTVA, hmaVA, hblVA, hqnVA, hqpowVA, hcpowVA, hadmVA, hpinOkVA,
    hmainOkVA, hplainCVA⟩ := checked_hyps hchkVA' htsVA
  obtain ⟨hwVC, hckVC, hksVC, hTVC, hmaVC, hblVC, hqnVC, hqpowVC, hcpowVC, hadmVC, hpinOkVC,
    hmainOkVC, hplainCVC⟩ := checked_hyps hchkVC' htsVC
  obtain ⟨vA, hvA, hA⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
  obtain ⟨vVA, hvVA, hVA⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwVA hckVA hksVA hTVA hmaVA hblVA hqnVA hqpowVA hcpowVA hadmVA hpinOkVA hmainOkVA hplainCVA s₀
  obtain ⟨vVC, hvVC, hVC⟩ := verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
    hwVC hckVC hksVC hTVC hmaVC hblVC hqnVC hqpowVC hcpowVC hadmVC hpinOkVC hmainOkVC hplainCVC s₀
  refine ⟨vA, hvA, vVA, hvVA, vVC, hvVC, ?_⟩
  intro children calls R hRel A adv Q hQ root W hW NS
  have hSound := threeKeyEntry_acceptedSound_proved preparedA hsel LA hdecA hchkA hsA
    hdecVA hchkVA hsVA hdecVC hchkVC hsVC hvA hvVA hvVC children calls
    (idxVA := idxVA) (idxVC := idxVC)
  let bad : MixedKeyId → Log ByteAns → Prop := fun i l =>
    match i with
    | .aggr => LogInvalidAccepted (aiurProfile kA) kA vA
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kA (sysA.withFixedCommit default) TA
          (aiurProfile kA).bounds (569 / 1024) l d pb) l
    | .ixvmA => LogInvalidAccepted (aiurProfile kVA) kVA vVA
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kVA (sysVA.withFixedCommit default) TVA
          (aiurProfile kVA).bounds (569 / 1024) l d pb) l
    | .ixvmC => LogInvalidAccepted (aiurProfile kVC) kVC vVC
        (fun l d pb => ExtractedFieldPlainBaseValidBytes kVC (sysVC.withFixedCommit default) TVC
          (aiurProfile kVC).bounds (569 / 1024) l d pb) l
  have hS : (threeKeySetup (sysA.withFixedCommit default) TA (sysVA.withFixedCommit default) TVA
      (sysVC.withFixedCommit default) TVC).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_pairSetup (queryBound_keygenRootComp .v6Batch _ _)
        (queryBound_keygenRootComp .v6Batch _ _))
      (queryBound_keygenRootComp .v6Batch _ _)
  have hE := queryBound_experiment R.verifier (queryBound_afterSetup hS hQ) root
  have hL : ∀ i : MixedKeyId,
      let P := match i with | .aggr => aiurProfile kA | .ixvmA => aiurProfile kVA | .ixvmC => aiurProfile kVC
      (experiment R.verifier (afterSetup
        (threeKeySetup (sysA.withFixedCommit default) TA (sysVA.withFixedCommit default) TVA
          (sysVC.withFixedCommit default) TVC) adv) root).QueryCost
        (threeKeyLoad (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC) i)
        (NS * (P.bounds.shards + 1) + W i + R.verifier.queries * (P.bounds.shards + 1)) := by
    intro i
    cases i
    · exact queryCost_experiment_afterSetup R.verifier hS
        (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le .v6Batch _ x) (hW .aggr) root
    · exact queryCost_experiment_afterSetup R.verifier hS
        (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le .v6Batch _ x) (hW .ixvmA) root
    · exact queryCost_experiment_afterSetup R.verifier hS
        (fun x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le .v6Batch _ x) (hW .ixvmC) root
  have hStep0 :
      prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (m : ByteNode),
          nodeAt R.children l (root r.1) p = some m ∧
          ((IsThreeKeyVmANode kA kVA kVC m ∧
            ¬ ∀ dd : Digest16, ClaimsFor idxVA dd m.2.1 → ConsumerHolds dd) ∨
           (IsThreeKeyVmCNode kA kVA kVC m ∧
            ¬ ∀ dd : Digest16, ClaimsFor idxVC dd m.2.1 → CompiledIxVMExecBounded LVC dd) ∨
           (¬ IsThreeKeyLeafNode kA kVA kVC m ∧
            ¬ ThreeKeyAggrExecWitnessed preparedA LA kVA kVC m (R.children l m))))
        (experiment R.verifier (afterSetup
          (threeKeySetup (sysA.withFixedCommit default) TA (sysVA.withFixedCommit default) TVA
            (sysVC.withFixedCommit default) TVC) adv) root) [] ≤
      prob (fun r l => r.2 = true ∧ ∃ (p : List ℕ) (m : ByteNode),
          nodeAt R.children l (root r.1) p = some m ∧ ¬ (Accepts R.verifier l m ∧ R.Good l m))
        (experiment R.verifier (afterSetup
          (threeKeySetup (sysA.withFixedCommit default) TA (sysVA.withFixedCommit default) TVA
            (sysVC.withFixedCommit default) TVC) adv) root) [] := by
    refine prob_mono (fun r l ⟨hacc, p, m, hm, hfail⟩ => ⟨hacc, p, m, hm, fun ⟨hAm, hGm⟩ => ?_⟩) _ _
    rcases hfail with ⟨hVA', hnot⟩ | ⟨hVC', hnot⟩ | ⟨hNL, hnot⟩
    · exact hnot fun dd hcl =>
        consumerHolds_of_leafFacts LVA ((hSound.leaf l m hAm hGm (Or.inl hVA')).1 hVA' dd hcl)
    · exact hnot fun dd hcl =>
        Ix.Cert.IxVMBridge.compiledExecBounded_of_leafFacts LVC
          (leafFacts_of_withCap ((hSound.leaf l m hAm hGm (Or.inr hVC')).2 hVC' dd hcl))
    · exact hnot (hSound.inner l m hAm hGm hNL)
  have hStep1 := prob_all_nodes_valid_relativized_of_logBad_le
    (setup := threeKeySetup (sysA.withFixedCommit default) TA (sysVA.withFixedCommit default) TVA
      (sysVC.withFixedCommit default) TVC)
    hRel (LogBad := fun l => ∃ i, bad i l)
    (fun l m hst hng => by
      have hstBase := outcome_of_outcome_gate hst
      obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := threeKeyFamilyIdx kA kVA kVC)
        (Good := threeKeyGoods (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
          kA kVA kVC (sysA.withFixedCommit default) (sysVA.withFixedCommit default)
          (sysVC.withFixedCommit default) TA TVA TVC) hng
      have hst' := RomVerifier.dispatch_verifyM
        (V := threeKeyVerifiers (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
          kA kVA kVC proofMessagesBytes hvA hvVA hvVC)
        (Y := ByteAns) hi
      change Outcome ((RomVerifier.dispatch (threeKeyFamilyIdx kA kVA kVC)
        (threeKeyVerifiers (aiurProfile kA) (aiurProfile kVA) (aiurProfile kVC)
          kA kVA kVC proofMessagesBytes hvA hvVA hvVC)).verifyM m) l true l at hstBase
      rw [hst'] at hstBase
      refine ⟨i, ?_⟩
      cases i
      · exact logInvalidAccepted_of_fixedNode hvA
          (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
          (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hstBase hg
      · exact logInvalidAccepted_of_fixedNode hvVA
          (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwVA) hckVA)
          (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksVA) hstBase hg
      · exact logInvalidAccepted_of_fixedNode hvVC
          (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwVC) hckVC)
          (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksVC) hstBase hg) adv root
  have hStep2 :
      prob (fun _ l => ∃ i, bad i l)
        (experiment R.verifier (afterSetup
          (threeKeySetup (sysA.withFixedCommit default) TA (sysVA.withFixedCommit default) TVA
            (sysVC.withFixedCommit default) TVC) adv) root) [] ≤
      min 1 (∑ i : MixedKeyId, threeKeyTightErr (aiurProfile kA) (aiurProfile kVA)
        (aiurProfile kVC) (sysA.withFixedCommit default) (sysVA.withFixedCommit default)
        (sysVC.withFixedCommit default) TA TVA TVC NS R.verifier.queries Q W i) :=
    le_min (prob_le_one _ _ _)
      (prob_exists_key_le (fun i _ l => bad i l) _ _ fun i => by
        cases i
        · exact hA _ _ _ _ hE (hL .aggr)
        · exact hVA _ _ _ _ hE (hL .ixvmA)
        · exact hVC _ _ _ _ hE (hL .ixvmC))
  have h122 := threeKeyTightErr_sum_bits_122 hdecA hchkA hsA hdecVA hchkVA hsVA hdecVC hchkVC hsVC
    hvA hvVA hvVC idxA children calls Q W
  exact ((hStep0.trans hStep1).trans hStep2).trans h122

end MixedIxvmAC

/-! ## 13. R24 / Proved-Inner / Outer-Shrink / Mixed-Key Axiom Audit Fences -/

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.aggrInnerExecution_of_accepted_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrInnerExecution_of_accepted_good

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.aggrInnerExecution_of_accepted_good_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrInnerExecution_of_accepted_good_weak

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyEntry_acceptedSound_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntry_acceptedSound_proved

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyEntryWeak_acceptedSound_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntryWeak_acceptedSound_proved

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_acceptedSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_acceptedSound

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_acceptedSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_acceptedSound

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyEntry_relativized_all_nodes_valid_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntry_relativized_all_nodes_valid_tight

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyEntryWeak_relativized_all_nodes_valid_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms twoKeyEntryWeak_relativized_all_nodes_valid_tight

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_relativized_pcd_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_relativized_pcd_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_relativized_pcd_weak_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_ixvm_aggr_relativized_pcd_weak_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.handwritten_aggr_relativized_pcd_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms handwritten_aggr_relativized_pcd_bits_123

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.outerCompact_acceptedSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_acceptedSound

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.outerCompact_knowledgeSoundAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerCompact_knowledgeSoundAfter

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.outerShrink_acceptedSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerShrink_acceptedSound

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.outerShrink_relativized_pcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerShrink_relativized_pcd

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.multiHopShrink_acceptedSound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopShrink_acceptedSound

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.multiHopShrink_relativized_pcd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHopShrink_relativized_pcd

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.threeKeyTightErr_sum_bits_122' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms threeKeyTightErr_sum_bits_122

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.threeKeyEntry_acceptedSound_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms threeKeyEntry_acceptedSound_proved

/-- info: 'Ix.Cert.Aggr.MultiStarkAggrPcd.mixedIxvmAC_relativized_pcd_bits_122' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedIxvmAC_relativized_pcd_bits_122

end Ix.Cert.Aggr.MultiStarkAggrPcd
