import Ix.Aggr.TreeOrder
import Ix.Cert.Aggr.ConditionalShard
import Ix.Cert.Aggr.Shapes
import Ix.Cert.Aggr.HashAcyclicity
import Ix.Cert.MultiStarkRefinement.EndToEnd
import Ix.Cert.MultiStark.EndToEnd
import Ix.Cert.MultiStark.GraphAirBridge

/-! # Stage-Isolated Aggregated Root Soundness (`Ix.Cert.Aggr.EndToEnd`)

Composes the stage-isolated certification stack from an accepted outer `MultiStark.aggregateProgram`
trace (`MultiStark::ix_aggr`) spanning ALL 19 aggregation shapes (`0..18`) together with an
explicit `AcceptedAggrTree` witness tree down to:
- Pinned deployed Aiur programs (`MultiStark.recursionProgram` and `MultiStark.aggregateProgram`),
- Observed trace extraction (`prepared_obs_of_extracted_trace` via
  `Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_goldilocks_observed`),
- Recursive `MultiStark.recursionProgram` verification (`recursion_obs_refines_verifyBatch`),
  including every Shape `10` (`aggr_range_leaf`) shard verification,
- Inductive 19-shape soundness (`Aggr.aggrDerivation19_checkEnv_sound`,
  `Aggr.aggrDerivation19_linked_checkEnv_sound`, `Aggr.aggrDerivation19_catalog_sound`,
  `Aggr.aggrDerivation19_dynamicLink_sound`, lifted here to `aggregated_root_catalog_sound` and
  `aggregated_root_dynamicLink_sound`),
- Tier 1 & Tier 2 dynamic linking (`Ix.DynamicLink.Soundness`): Mode 2 (`@Eq` `Claim.check`)
  discharges into distinct validators `14`/`15` (`10 → 14` / `11 → 15`, zero external circuits,
  never aliasing direct validators `3`/`4`), whereas Mode 3a
  (`DynamicLinkStatement`) explicitly records every `LinkedCircuitEntry` into validators `12`/`13`
  (never erasing into validators `3`/`4`),
- Conditional shards `CheckEnv(S, A)` with `A7` axiom merging and Shape 18 eval discharge.
  (The handwritten-`IxVM` set-theoretic model corollaries live in
  `Ix.Cert.Aggr.IxVMABridge`, and the compiled-leaf set-theoretic model theorems live in
  `Ix.Cert.Aggr.CompiledLeaf`.)

**Scope Honesty Note:** `aggregated_root_sound`, `aggregated_root_sound_of_lowered`, and
`aggregated_root_sound_of_certifri` are **stage-isolated** composition theorems:
`t : AcceptedAggrTree` is passed as an explicit witness alongside the extracted
`prepared.ObsFn ixAggrEntry` derivation, without tying `rootStmt` to `outClaimDig`.
Their root-claim-bound counterparts (`aggregated_root_sound_bound`,
`aggregated_root_sound_of_lowered_bound`, `aggregated_root_sound_of_certifri_bound`) eliminate
this disconnected-conjunct gap by explicitly binding `rootStmt` to `outClaimDig` via
`RootClaimDigestBound` (tying `outClaimDig` to serialized `claimBytes` via
`packDigest8V05 (AddressV05.blake3Pure claimBytes) = outClaimDig` and decoding `claimBytes` to
`rootStmt`), while mechanical extraction of `AcceptedAggrTree` from `ObsFn ixAggrEntry` remains
outside this deterministic module.

The theorems here are deterministic: they say nothing about the child proofs the tree verifies.
Against a fixed hash (BLAKE3) accepting proofs of false statements exist, so no deterministic
statement about acceptance implies a child statement. Turning a child the circuit accepted into
a true child statement, with an error bound summed over the tree's verifications, needs
knowledge soundness of the root and the recursive-composition assumption for the children; that
probabilistic composition is `Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth`
(see `Ix/Cert/Aggr/Recursion.lean` and
`docs/claims.md#4-explicit-named-assumptions-and-scope-boundaries`).

Also includes five constructive negative controls verifying rejection of:
1. Weak Shape 17 security envelopes (`< 220` conjectured security bits),
2. Deceptive high-blowup Shape 17 envelopes (`(4, 55, 0)` — 220 conjectured yet 50.2-bit UD),
3. `A7` dropped user axioms during pair/discharge merge,
4. Shape 18 premature full discharge (`10 → 14` / `11 → 15`) with an undischarged `EvalAssumption`,
5. Shape 18 Mode 3a erasure of `LinkedCircuitEntry` or emission of validator `3`/`4`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

namespace Ix.Cert.Aggr

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark
open Ix.Cert.MultiStarkRefinement
open Ix.DynamicLink
open _root_.Aggr

/-! ## 1. Stage-Isolated Headline Theorem: `aggregated_root_sound` (All 19 Shapes `0..18`) -/

/-- **Stage-Isolated Headline Theorem (`aggregated_root_sound`):**
Given:
1. An extracted outer Multi-STARK trace `(rom, rows)` (`rows.length ≤ 2^39`) of the pinned
   deployed `MultiStark.aggregateProgram` at entry `MultiStark::ix_aggr`, satisfying sharded
   `MEMSEG = 16` interval balance, `Plan.inspectRow`, and Goldilocks field-level LogUp balance;
2. A stage-isolated 19-shape aggregation proof tree `t : AcceptedAggrTree sem batchClaim rootStmt`
   with `t.verificationCount` child verifications;

Then:
- Both deployed Aiur programs (`MultiStark.recursionProgram` and `MultiStark.aggregateProgram`)
  satisfy their kernel-checked AST pins;
- The outer trace yields an observed `MultiStark::ix_aggr` derivation whose calls are carried
  by `compiled.traceROM rom`; and
- The root statement satisfies `AggrNodeHolds sem rootStmt` (via `AggrDerivation19` across
  all 19 shapes `0..18`).

The probabilistic composition over the child proofs of `t` is
`Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth`, under the
recursive-composition assumption (`Ix/Cert/Aggr/Recursion.lean`,
`docs/claims.md#4-explicit-named-assumptions-and-scope-boundaries`).

**Stage-isolation note:** This original theorem keeps `t` and `rootStmt` unconstrained with
respect to `outClaimDig` for backward compatibility with existing audit pins. Use
`aggregated_root_sound_bound` to tie `rootStmt` directly to `outClaimDig` via
`RootClaimDigestBound`. -/
theorem aggregated_root_sound
    -- Outer `MultiStark.aggregateProgram` trace extraction
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    {rom : Aiur.WidthROM Fp}
    (ivlsOf : ℕ → List (ℕ × ℕ))
    (hdisj : ∀ w, DisjointIntervals (ivlsOf w))
    (hrom_lt : ∀ w,
      (∑ x : Fp, (rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length) + 1 <
        Cryptix.CertiFRI.P3.Goldilocks.order)
    (hmemseg : ∀ (w : ℕ) (x : Fp),
      (((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length : Fp) -
        ((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x - 1)).length : Fp)) +
        memsegBoundary (ivlsOf w) x = 0)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (rows : List (Row Fp)) (hrows_len : rows.length ≤ 2 ^ 39)
    (inspected : List (Option (RuleClaims (Message Fp))))
    (hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM rom) root = .ok ())
    (hinsp : rows.mapM (plan.inspectRow (Erasure.rawROM rom)) = .ok inspected)
    (hdem_lt : (Balance.required
        (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
        root (activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order)
    (provWeight : RuleClaims (Message Fp) → Fp)
    (hbal : ∀ claim ∈ Balance.required
          (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
          root (activeRules inspected),
        (((activeRules inspected).filter fun r => decide (r.1 = claim)).map provWeight).sum =
          ((((Balance.required
            (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
            root (activeRules inspected)).countP fun x => decide (x = claim)) : ℕ) : Fp))
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    -- Stage-isolated 19-shape recursive aggregation tree
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt) :
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    AggrNodeHolds sem rootStmt := by
  have hObs := prepared_obs_of_extracted_trace prepared compiled physical certified bits plan
    activated selected ivlsOf hdisj hrom_lt hmemseg signed rooted outside rows hrows_len
    inspected hctx hinsp hdem_lt provWeight hbal arguments decoded
  exact ⟨recursionProgram_ast_pinned, aggregateProgram_ast_pinned, hObs,
    aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)⟩

/-- **Lowered-AIR Aggregated Root Soundness (`aggregated_root_sound_of_lowered`):**
Rewires `aggregated_root_sound` to consume `Aiur.MultiStarkBridge.LoweredSystemSatisfied`
directly (via `lowerFullSystem_checkDepthPlan_obs_segmented_goldilocks`) instead of raw
`(hinsp, hbal, hmemseg, provWeight)` hypotheses!

**Stage-isolation note:** As in `aggregated_root_sound`, `t` and `rootStmt` are passed as a
stage-isolated witness without tying `rootStmt` to `outClaimDig`; use
`aggregated_root_sound_of_lowered_bound` for the root-claim-bound variant. -/
theorem aggregated_root_sound_of_lowered
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config} {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta) (romWidths : List Nat)
    (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : Aiur.MultiStarkSpec.RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP
      Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsat : Aiur.MultiStarkBridge.LoweredSystemSatisfied callableId plan fixedMaps romWidths
      logBlowup true extDegree romLayout root
      (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : Aiur.MultiStarkBridge.totalRows
      (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr =>
        (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 <
          Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM ⟨[]⟩) root = .ok ())
    -- Stage-isolated 19-shape recursive aggregation tree
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt) :
    let rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    rom.Valid ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    AggrNodeHolds sem rootStmt := by
  obtain ⟨hRomValid, hObs⟩ := lowerFullSystem_checkDepthPlan_obs_segmented_goldilocks
    prepared compiled physical plan certOK selected signed rooted outside arguments decoded
    callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj
    traces hsat hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  exact ⟨recursionProgram_ast_pinned, aggregateProgram_ast_pinned, hRomValid, hObs,
    aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)⟩

/-- **CertiFRI STARK → Aggregated Root Soundness (`aggregated_root_sound_of_certifri`):**
Composes `loweredSystemSatisfied_of_certifri_stark` directly with `aggregated_root_sound_of_lowered`,
going from `Cryptix.CertiFRI.Stark`'s `¬ ConstraintFail` + `Balanced (allItems ...)` (`BatchLookupsBalancedTensor`)
on `lowerFullSystem` straight to observed `MultiStark::ix_aggr` execution and 19-shape root soundness
with ZERO raw `(hinsp, hbal)` hypotheses and ZERO duplicate Schwartz–Zippel!

**Stage-isolation note:** As in `aggregated_root_sound`, `t` and `rootStmt` are passed as a
stage-isolated witness without tying `rootStmt` to `outClaimDig`; use
`aggregated_root_sound_of_certifri_bound` for the root-claim-bound variant. -/
theorem aggregated_root_sound_of_certifri
    {F EF D L : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field L] [DecidableEq L] [Inhabited D] [DecidableEq D]
    (M : Cryptix.CertiFRI.Exec.Stark.StarkModel F EF L) (ofBase : Fp → F) (embed : Fp →+* L)
    (hι : ∀ x : Fp, M.base.toModel (ofBase x) = embed x)
    (h2ne : (2 : L) ≠ 0)
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config} {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta) (romWidths : List Nat)
    (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : Aiur.MultiStarkSpec.RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP
      Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (sys : Cryptix.CertiFRI.Stark.System F D) (θ : ℝ) (com : Cryptix.CertiFRI.Compiled.Committed L D)
    (pre : Cryptix.CertiFRI.Stark.BatchPreamble F D) (hdr : Cryptix.CertiFRI.Stark.ShardHeader F D)
    {stage2 quot : D} {β γ acc0 : L} {accs : Array L}
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsys : sys.circuits = ((Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths
      logBlowup true extDegree romLayout).map (compileToCertiFriCircuit ofBase)).toArray)
    (hpreHdr : pre.headers = #[hdr])
    (hclaims : hdr.claims = #[((Aiur.Tiling.Bridge.encode callableId root).map ofBase).toArray])
    (hmsgs : ∃ baseMsgs : List (Fp × List Fp),
      pre.messages.toList.map (fun m => (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) =
        baseMsgs.map (fun p => (embed p.1, p.2.map embed)) ∧
      itemsLedger baseMsgs = Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf)
    (hext : ExtractedCircuitTraces M sys θ com embed hdr.active hdr.logDegrees hdr.stage1Commit
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces)
    (hnoFail : ¬ Cryptix.CertiFRI.Exec.Stark.ConstraintFail M sys θ com hdr.active hdr.logDegrees
      hdr.stage1Commit stage2 quot β γ acc0 accs)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiFRI.Exec.Stark.allItems M sys θ com pre))
    (hfixed : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system)
      callableId (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps logBlowup)
      (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces))
    (henables : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true)
    (hrowsBound : Aiur.MultiStarkBridge.totalRows
      (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr =>
        (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 <
          Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM ⟨[]⟩) root = .ok ())
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTree sem batchClaim rootStmt) :
    let rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    rom.Valid ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    AggrNodeHolds sem rootStmt := by
  have hsat := loweredSystemSatisfied_of_certifri_stark M ofBase embed hι h2ne callableId plan
    fixedMaps romWidths logBlowup true extDegree romLayout root
    (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf)
    sys θ com pre hdr traces hsys hpreHdr hclaims hmsgs hext hnoFail hbal hfixed henables
    (Aiur.MultiStarkBridge.memsegPreambleLedger_head romWidths ivlsOf)
  exact aggregated_root_sound_of_lowered prepared compiled physical plan certOK selected
    allowedDig outClaimDig signed rooted outside arguments decoded callableId idOk names
    fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj traces hsat
    hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty t

/-! ## 1b. Root-Claim-Bound Variants (`RootClaimDigestBound`, `aggregated_root_sound*_bound`) -/

/-- **Explicit root-claim digest binding (`RootClaimDigestBound`):**
Ties an `AggrNodeStmt` root statement `rootStmt` to the public 8-word Goldilocks output digest
`outClaimDig : Fin 8 → Fp` passed into `MultiStark::ix_aggr` via serialized claim bytes
`claimBytes`:
1. `packDigest8V05 (AddressV05.blake3Pure claimBytes) = outClaimDig` — the 32-byte BLAKE3 digest
   of `claimBytes` packs word-for-word to `outClaimDig`; and
2. `stmtOfBytes claimBytes rootStmt` — `claimBytes` decodes/interprets to `rootStmt` under the
   caller's claim-decoding relation `stmtOfBytes`. -/
def RootClaimDigestBound
    (stmtOfBytes : ByteArray →
      AggrNodeStmt Address Address EvalAssumption Address K
        DynamicLinkStatement LinkedCircuitEntry → Prop)
    (outClaimDig : Fin 8 → Fp)
    (rootStmt : AggrNodeStmt Address Address EvalAssumption Address K
      DynamicLinkStatement LinkedCircuitEntry) : Prop :=
  ∃ claimBytes : ByteArray,
    packDigest8V05 (AddressV05.blake3Pure claimBytes) = outClaimDig ∧
    stmtOfBytes claimBytes rootStmt

/-- **Uniqueness up to concrete BLAKE3 collision for `RootClaimDigestBound`:**
If two serialized root claim payloads `c₁` and `c₂` both pack to `outClaimDig` under
`packDigest8V05 ∘ AddressV05.blake3Pure`, then either `c₁ = c₂` or `(c₁, c₂)` is a concrete
two-preimage collision for `AddressV05.blake3Pure`. -/
theorem rootClaimDigestBound_unique_or_collision
    {outClaimDig : Fin 8 → Fp} {c₁ c₂ : ByteArray}
    (h₁ : packDigest8V05 (AddressV05.blake3Pure c₁) = outClaimDig)
    (h₂ : packDigest8V05 (AddressV05.blake3Pure c₂) = outClaimDig) :
    c₁ = c₂ ∨ (c₁ ≠ c₂ ∧ AddressV05.blake3Pure c₁ = AddressV05.blake3Pure c₂) := by
  by_cases heq : c₁ = c₂
  · exact Or.inl heq
  · refine Or.inr ⟨heq, ?_⟩
    exact packDigest8V05_inj (addressV05_blake3Pure_size c₁) (addressV05_blake3Pure_size c₂)
      (h₁.trans h₂.symm)

/-- **Negative control (digest mismatch):** if `rootStmt` uniquely serializes to `claimBytes`
whose packed BLAKE3 digest differs from `outClaimDig`, then `RootClaimDigestBound` is refuted. -/
theorem negControl_rootClaimDigestBound_mismatch
    {stmtOfBytes : ByteArray →
      AggrNodeStmt Address Address EvalAssumption Address K
        DynamicLinkStatement LinkedCircuitEntry → Prop}
    {outClaimDig : Fin 8 → Fp}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K
      DynamicLinkStatement LinkedCircuitEntry}
    {claimBytes : ByteArray}
    (huniq : ∀ c, stmtOfBytes c rootStmt → c = claimBytes)
    (hne : packDigest8V05 (AddressV05.blake3Pure claimBytes) ≠ outClaimDig) :
    ¬ RootClaimDigestBound stmtOfBytes outClaimDig rootStmt := by
  rintro ⟨c, hdig, hdec⟩
  exact hne (huniq c hdec ▸ hdig)

/-- **Root-Claim-Bound Headline Theorem (`aggregated_root_sound_bound`):**
Strengthens `aggregated_root_sound` by explicitly tying `t : AcceptedAggrTree sem batchClaim rootStmt`
to the public output claim digest `outClaimDig` of the observed `MultiStark::ix_aggr` execution
via `hBind : RootClaimDigestBound stmtOfBytes outClaimDig rootStmt`, exposing the committed
`claimBytes` with `packDigest8V05 (AddressV05.blake3Pure claimBytes) = outClaimDig`,
`stmtOfBytes claimBytes rootStmt`, and `AggrNodeHolds sem rootStmt` in a single bound conclusion. -/
theorem aggregated_root_sound_bound
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    {rom : Aiur.WidthROM Fp}
    (ivlsOf : ℕ → List (ℕ × ℕ))
    (hdisj : ∀ w, DisjointIntervals (ivlsOf w))
    (hrom_lt : ∀ w,
      (∑ x : Fp, (rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length) + 1 <
        Cryptix.CertiFRI.P3.Goldilocks.order)
    (hmemseg : ∀ (w : ℕ) (x : Fp),
      (((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x)).length : Fp) -
        ((rom.entries.filter fun e => decide (e.2.length = w ∧ e.1 = x - 1)).length : Fp)) +
        memsegBoundary (ivlsOf w) x = 0)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (rows : List (Row Fp)) (hrows_len : rows.length ≤ 2 ^ 39)
    (inspected : List (Option (RuleClaims (Message Fp))))
    (hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM rom) root = .ok ())
    (hinsp : rows.mapM (plan.inspectRow (Erasure.rawROM rom)) = .ok inspected)
    (hdem_lt : (Balance.required
        (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
        root (activeRules inspected)).length < Cryptix.CertiFRI.P3.Goldilocks.order)
    (provWeight : RuleClaims (Message Fp) → Fp)
    (hbal : ∀ claim ∈ Balance.required
          (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
          root (activeRules inspected),
        (((activeRules inspected).filter fun r => decide (r.1 = claim)).map provWeight).sum =
          ((((Balance.required
            (fun c => decide ((Aiur.Optimized.Depth.system cfg physical.system).MapClaim c))
            root (activeRules inspected)).countP fun x => decide (x = claim)) : ℕ) : Fp))
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (stmtOfBytes : ByteArray →
      AggrNodeStmt Address Address EvalAssumption Address K
        DynamicLinkStatement LinkedCircuitEntry → Prop)
    (hBind : RootClaimDigestBound stmtOfBytes outClaimDig rootStmt)
    (t : AcceptedAggrTree sem batchClaim rootStmt) :
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    (∃ claimBytes : ByteArray,
      packDigest8V05 (AddressV05.blake3Pure claimBytes) = outClaimDig ∧
      stmtOfBytes claimBytes rootStmt ∧
      AggrNodeHolds sem rootStmt) := by
  obtain ⟨hRecPin, hAggPin, hObs, hHolds⟩ :=
    aggregated_root_sound prepared compiled physical certified bits plan activated selected
      ivlsOf hdisj hrom_lt hmemseg allowedDig outClaimDig signed rooted outside rows hrows_len
      inspected hctx hinsp hdem_lt provWeight hbal arguments decoded t
  obtain ⟨claimBytes, hdig, hdec⟩ := hBind
  exact ⟨hRecPin, hAggPin, hObs, claimBytes, hdig, hdec, hHolds⟩

/-- **Root-Claim-Bound Lowered-AIR Aggregated Root Soundness (`aggregated_root_sound_of_lowered_bound`):**
Ties `t : AcceptedAggrTree sem batchClaim rootStmt` to `outClaimDig` via `RootClaimDigestBound`
on top of `aggregated_root_sound_of_lowered`. -/
theorem aggregated_root_sound_of_lowered_bound
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config} {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta) (romWidths : List Nat)
    (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : Aiur.MultiStarkSpec.RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP
      Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsat : Aiur.MultiStarkBridge.LoweredSystemSatisfied callableId plan fixedMaps romWidths
      logBlowup true extDegree romLayout root
      (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : Aiur.MultiStarkBridge.totalRows
      (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr =>
        (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 <
          Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM ⟨[]⟩) root = .ok ())
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (stmtOfBytes : ByteArray →
      AggrNodeStmt Address Address EvalAssumption Address K
        DynamicLinkStatement LinkedCircuitEntry → Prop)
    (hBind : RootClaimDigestBound stmtOfBytes outClaimDig rootStmt)
    (t : AcceptedAggrTree sem batchClaim rootStmt) :
    let rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    rom.Valid ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    (∃ claimBytes : ByteArray,
      packDigest8V05 (AddressV05.blake3Pure claimBytes) = outClaimDig ∧
      stmtOfBytes claimBytes rootStmt ∧
      AggrNodeHolds sem rootStmt) := by
  obtain ⟨hRecPin, hAggPin, hRomValid, hObs, hHolds⟩ :=
    aggregated_root_sound_of_lowered prepared compiled physical plan certOK selected
      allowedDig outClaimDig signed rooted outside arguments decoded callableId idOk names
      fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj traces hsat
      hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty t
  obtain ⟨claimBytes, hdig, hdec⟩ := hBind
  exact ⟨hRecPin, hAggPin, hRomValid, hObs, claimBytes, hdig, hdec, hHolds⟩

/-- **Root-Claim-Bound CertiFRI STARK → Aggregated Root Soundness
(`aggregated_root_sound_of_certifri_bound`):**
Ties `t : AcceptedAggrTree sem batchClaim rootStmt` to `outClaimDig` via `RootClaimDigestBound`
on top of `aggregated_root_sound_of_certifri`. -/
theorem aggregated_root_sound_of_certifri_bound
    {F EF D L : Type} [FieldOps F] [FieldOps EF] [TwoAdicOps F] [ExtensionOps F EF]
    [Field L] [DecidableEq L] [Inhabited D] [DecidableEq D]
    (M : Cryptix.CertiFRI.Exec.Stark.StarkModel F EF L) (ofBase : Fp → F) (embed : Fp →+* L)
    (hι : ∀ x : Fp, M.base.toModel (ofBase x) = embed x)
    (h2ne : (2 : L) ≠ 0)
    (prepared : Aiur.Modules.Prepared MultiStark.aggregateProgram)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config} {id : String → Except String ℕ}
    (plan : Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {entry : Aiur.Modules.Selection MultiStark.aggregateProgram
      prepared.environment.assembly.instances}
    (selected : prepared.find? ixAggrEntry = some entry)
    (allowedDig outClaimDig : Fin 8 → Fp)
    {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues [digest8SourceValue allowedDig, digest8SourceValue outClaimDig]))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta) (romWidths : List Nat)
    (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : Aiur.MultiStarkSpec.RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP
      Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (sys : Cryptix.CertiFRI.Stark.System F D) (θ : ℝ) (com : Cryptix.CertiFRI.Compiled.Committed L D)
    (pre : Cryptix.CertiFRI.Stark.BatchPreamble F D) (hdr : Cryptix.CertiFRI.Stark.ShardHeader F D)
    {stage2 quot : D} {β γ acc0 : L} {accs : Array L}
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsys : sys.circuits = ((Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths
      logBlowup true extDegree romLayout).map (compileToCertiFriCircuit ofBase)).toArray)
    (hpreHdr : pre.headers = #[hdr])
    (hclaims : hdr.claims = #[((Aiur.Tiling.Bridge.encode callableId root).map ofBase).toArray])
    (hmsgs : ∃ baseMsgs : List (Fp × List Fp),
      pre.messages.toList.map (fun m => (M.base.toModel m.multiplicity, m.args.toList.map M.base.toModel)) =
        baseMsgs.map (fun p => (embed p.1, p.2.map embed)) ∧
      itemsLedger baseMsgs = Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf)
    (hext : ExtractedCircuitTraces M sys θ com embed hdr.active hdr.logDegrees hdr.stage1Commit
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces)
    (hnoFail : ¬ Cryptix.CertiFRI.Exec.Stark.ConstraintFail M sys θ com hdr.active hdr.logDegrees
      hdr.stage1Commit stage2 quot β γ acc0 accs)
    (hbal : Cryptix.CertiFRI.Stark.Model.Balanced (Cryptix.CertiFRI.Exec.Stark.allItems M sys θ com pre))
    (hfixed : Aiur.MultiStarkBridge.FixedTablesValid (Aiur.Optimized.Depth.system cfg physical.system)
      callableId (Aiur.MultiStarkSpec.lowerFixedTables (F := Fp) fixedMaps logBlowup)
      (Aiur.MultiStarkBridge.tblTracesOf callableId plan fixedMaps logBlowup traces))
    (henables : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, Aiur.Tiling.Bridge.checkChipEnables c = true)
    (hrowsBound : Aiur.MultiStarkBridge.totalRows
      (Aiur.MultiStarkBridge.fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkSpec.lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr =>
        (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 <
          Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM ⟨[]⟩) root = .ok ())
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    (stmtOfBytes : ByteArray →
      AggrNodeStmt Address Address EvalAssumption Address K
        DynamicLinkStatement LinkedCircuitEntry → Prop)
    (hBind : RootClaimDigestBound stmtOfBytes outClaimDig rootStmt)
    (t : AcceptedAggrTree sem batchClaim rootStmt) :
    let rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.romTracesOf callableId plan fixedMaps logBlowup traces)
    RecursionVerifierAstPinned MultiStark.recursionProgram = true ∧
    AggregateProgramAstPinned MultiStark.aggregateProgram = true ∧
    rom.Valid ∧
    (∃ value heap calls,
      prepared.ObsFn ixAggrEntry
        [digest8SourceValue allowedDig, digest8SourceValue outClaimDig] value heap calls ∧
      Aiur.Represents (compiled.traceROM rom) heap value result ∧
      Aiur.Generic.SourceSemantics.CallsInROM (compiled.traceROM rom) calls) ∧
    (∃ claimBytes : ByteArray,
      packDigest8V05 (AddressV05.blake3Pure claimBytes) = outClaimDig ∧
      stmtOfBytes claimBytes rootStmt ∧
      AggrNodeHolds sem rootStmt) := by
  obtain ⟨hRecPin, hAggPin, hRomValid, hObs, hHolds⟩ :=
    aggregated_root_sound_of_certifri M ofBase embed hι h2ne prepared compiled physical plan
      certOK selected allowedDig outClaimDig signed rooted outside arguments decoded callableId
      idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj sys θ com
      pre hdr traces hsys hpreHdr hclaims hmsgs hext hnoFail hbal hfixed henables hrowsBound
      hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty t
  obtain ⟨claimBytes, hdig, hdec⟩ := hBind
  exact ⟨hRecPin, hAggPin, hRomValid, hObs, claimBytes, hdig, hdec, hHolds⟩

/-! ## 2. Specialized Corollaries: `CheckEnv`, `LinkedCheckEnv`, `Catalog`, `DynamicLink` -/

/-- **Unconditional (or Axiom-Explicit `Ax`) Unlinked `CheckEnv` Root Soundness (`aggregated_root_checkEnv_sound`):**
For any accepted 19-shape aggregation tree whose root is an assumption-free, eval-free,
unlinked, binding-discharged `CheckEnv` (`validator ∈ {3, 5}`, `A = ∅`, `EvalA = ∅`, `Linked = ∅`,
explicit axioms `Ax`):
1. every subject `x ∈ S` satisfies `Valid mode.bindingOf Ax x`, and
2. **zero** Shape 18 Mode 3a external dynamic-circuit discharges occurred (`t.dynamicLinkDischarges = 0`). -/
theorem aggregated_root_checkEnv_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {mode : ValidatorMode Address} {S Ax : Address → Prop}
    (hDis : mode.isBindingDischarged = true)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    (∀ x, S x → Valid mode.bindingOf Ax x) ∧
    t.dynamicLinkDischarges = 0 := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at hDis ⊢
  exact ⟨aggrDerivation19_checkEnv_sound hWf hStep hDis (acceptedAggrTree_refines_derivation19 t),
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t⟩

/-- **Mode 3a Linked `CheckEnv` Root Soundness (`aggregated_root_linked_checkEnv_sound`):**
For an accepted 19-shape aggregation tree closing to validator `12` (`.linked b`) with `A = ∅`,
`EvalA = ∅`, explicit axioms `Ax`, and explicit `Linked` circuit set, every subject `x ∈ S`
satisfies `Valid b Ax Linked x` relative to the committed `Linked` circuits (for `ClaimPolicy`
allowlisting). -/
theorem aggregated_root_linked_checkEnv_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → (LinkedCircuitEntry → Prop) → Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    {b : Address} {S Ax : Address → Prop} {Linked : LinkedCircuitEntry → Prop}
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x :=
  aggrDerivation19_linked_checkEnv_sound hWf hStep (acceptedAggrTree_refines_derivation19 t)

/-- **`Catalog` Root Soundness (`aggregated_root_catalog_sound`, Shape `16`):**
Every member `(b, S, Ax)` of an accepted `Catalog` root satisfies `Valid b Ax x` for all
subjects `x ∈ S` (with `Linked = ∅`). -/
theorem aggregated_root_catalog_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {members : (Address × (Address → Prop) × (Address → Prop)) → Prop}
    (t : AcceptedAggrTree sem batchClaim (.catalogStmt members)) :
    ∀ b S Ax, members (b, S, Ax) → ∀ x, S x → Valid b Ax x :=
  aggrDerivation19_catalog_sound hWf hStep (acceptedAggrTree_refines_derivation19 t)

/-- **Tier 1 `DynamicLink` Root Soundness & Reification (`aggregated_root_dynamicLink_sound`, Shape `17`):**
For an accepted Shape 17 `DynamicLinkStatement` root whose `DynamicLinkValid` certifies external
trace acceptance under `accepts`, combining with an IxVM-verified soundness bridge `EvalSound`
reifies directly to the target Lean proposition `R x y`! -/
theorem aggregated_root_dynamicLink_sound
    {α β : Type} {accepts : TraceRelation}
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {s : DynamicLinkStatement}
    (hDLTrace : sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {encode : α → β → Array UInt64} {R : α → β → Prop} {x : α} {y : β}
    (hEnc : encode x y = s.expectedMultiStarkClaim)
    (hBridge : EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R)
    (t : AcceptedAggrTree sem batchClaim (.dynamicLinkStmt s)) :
    R x y :=
  reify_accepted_eval_trace
    (hDLTrace (aggrDerivation19_dynamicLink_sound (acceptedAggrTree_refines_derivation19 t)))
    hEnc hBridge

/-! ## 3. Constructive Negative Controls (Shape 17 Envelope, `A7` Axioms, Shape 18 Mode 2 & Mode 3a) -/

/-- Weak external STARK parameters (`1 * 50 + 10 = 60 < 220` conjectured bits). -/
def weakExternalStarkParams : StarkParams :=
  { logBlowup := 1
    capHeight := 0
    logFinalPolyLen := 0
    maxLogArity := 1
    numQueries := 50
    commitPowBits := 0
    queryPowBits := 10 }

/-- Deceptive high-blowup parameters `(logBlowup = 4, numQueries = 55, queryPow = 0)`:
meets the `4 * 55 + 0 = 220` conjectured ethSTARK floor yet yields only `50.2` bits provable UD! -/
def deceptiveHighBlowupParams : StarkParams :=
  { logBlowup := 4
    capHeight := 0
    logFinalPolyLen := 0
    maxLogArity := 1
    numQueries := 55
    commitPowBits := 0
    queryPowBits := 0 }

/-- **Negative Control 1 (Shape 17 Security Envelope — Conjectured Floor):**
An external accelerator VK with `< 220` conjectured security bits is rejected by
`SecurityEnvelopeOk` (and by `Aiur.meetsSecurityFloor`). -/
theorem negative_control_weak_security_envelope :
    ¬ SecurityEnvelopeOk weakExternalStarkParams := by
  intro h
  have hsec := h.2.2.2.2.2.2.2.2.1
  unfold weakExternalStarkParams Aiur.minConjecturedSecurityBits at hsec
  dsimp only at hsec
  omega

/-- **Negative Control 2 (Shape 17 Security Envelope — Provable UD Floor):**
The deceptive `(4, 55, 0)` config passes `220` conjectured bits yet has only `50.2` bits provable
unique-decoding query soundness (`912 * 55 = 50160 < 80000`) and is REJECTED by `SecurityEnvelopeOk`! -/
theorem negative_control_deceptive_high_blowup_envelope :
    ¬ SecurityEnvelopeOk deceptiveHighBlowupParams := by
  intro h
  have hud := h.2.2.2.2.2.2.2.2.2.1
  unfold deceptiveHighBlowupParams minProvableUdMillibits udQueryMillibits udMillibitsPerQuery at hud
  simp at hud

/-- **Negative Control 3 (`A7` Axiom Merge):**
Dropping a user axiom `a₀` present in the left child violates `Aggr.AxiomMergeRel`. -/
theorem negative_control_a7_dropped_axiom (a₀ : Address) :
    ¬ AxiomMergeRel (fun a => a = a₀) (fun _ => False) (fun _ => False) := by
  intro h
  exact (h a₀).mpr (.inl rfl)

/-- **Negative Control 4 (Shape 18 Eval Discharge):**
Transitioning to `EvalAfter = ∅` (`10 → 14` / `11 → 15`) when a second distinct `EvalAssumption`
leaf `e₁ ≠ e₀` remains in `EvalBefore` violates `Aggr.EvalRemoveRel`. -/
theorem negative_control_shape18_undischarged_eval {e₀ e₁ : EvalAssumption} (hne : e₁ ≠ e₀) :
    ¬ EvalRemoveRel (fun e => e = e₀ ∨ e = e₁) (fun _ => False) e₀ := by
  intro hRem
  exact hne (evalRemoveRel_rejects_undischarged hRem (.inr rfl))

/-- **Negative Control 5 (Shape 18 Mode 3a — No Erasure / No Validator `3`/`4` Emission):**
Recording a `LinkedCircuitEntry` in Mode 3a can NEVER satisfy `LinkedMergeRel` with an empty
`LinkedAfter = ∅`, and `ValidatorMode.toLinkedMode` NEVER produces validator `3` or `4` (always
emitting a linked validator `12`/`13`). -/
theorem negative_control_mode3a_cannot_erase_linked
    (LinkedBefore : LinkedCircuitEntry → Prop) (entry : LinkedCircuitEntry) :
    (¬ LinkedMergeRel LinkedBefore entry (fun _ => False)) ∧
    (∀ (m out : ValidatorMode Address),
      m.toLinkedMode = some out →
      out.isLinked = true ∧ out.validatorCode ≠ 3 ∧ out.validatorCode ≠ 4) :=
  ⟨linkedMergeRel_rejects_erasure, fun _ _ h =>
    let ⟨h1, h2, h3, _, _⟩ := validatorMode_toLinkedMode_props h
    ⟨h1, h2, h3⟩⟩

/-- **Negative Control 6 (F46 Pure Mode 2 / Mode 3a Segregation — Both Orderings):**
1. Linked claims (`12`/`13`) cannot transition via Mode 2 (`toMode2Partial = none`,
   `dischargeAllEvals = none`), closing `Mode 3a → Mode 2`;
2. Mode 2 partial claims (`16`/`17`) cannot transition via Mode 3a (`toLinkedMode = none`),
   closing `Mode 2 → Mode 3a`! -/
theorem negative_control_f46_mode2_mode3a_segregation (b : Address) :
    (ValidatorMode.linked b).toMode2Partial = none ∧
    (ValidatorMode.bindingLinked b).toMode2Partial = none ∧
    (ValidatorMode.linked b).dischargeAllEvals = none ∧
    (ValidatorMode.bindingLinked b).dischargeAllEvals = none ∧
    (ValidatorMode.evalMode2Partial b).toLinkedMode = none ∧
    (ValidatorMode.bindingEvalMode2Partial b).toLinkedMode = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 4. Conditional Aggregates, Validators `10–17`, Shapes `15–16`, & Derived Tree-Order Capstones

Eliminates the global `WellFounded (fun y x => sem.Dep x y)` hypothesis across ALL `.checkEnv`
validator modes (`3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17`), open conditional roots (`A ≠ ∅`,
`Ax ≠ ∅`, `EvalA ≠ ∅`, `Linked ≠ ∅`), Shape `15` cross-binding joins, and Shape `16` `Catalog`
roots using `Ix.Cert.Aggr.HashAcyclicity`'s derived positional tree-order acyclicity. -/

/-- **Unified semantic meaning of any conditional `.checkEnv` aggregate root** across all 11
`ValidatorMode`s (open `A`, open `Ax`, open `EvalA`, open `Linked`):
1. Under `mode.bindingCond sem.BindingValid`, every root subject `x ∈ S` is `sem.Checked` relative
   to `(mode.bindingOf, Ax, EvalA, Linked)`;
2. Every direct dependency of `x ∈ S` lies in `S ∪ A`;
3. The computable in-order leaf list `HashAcyclicity.inOrderCheckEnvLeaves t` satisfies
   `TreeOrderDischarged` (derived positional acyclicity, zero `WellFounded`);
4. Whenever `mode.isLinked = false` (validators `3, 4, 5, 10, 11, 14, 15, 16, 17`), zero Mode 3a
   external-circuit discharges occurred (`t.dynamicLinkDischarges = 0`). -/
structure ConditionalAggrMeaning
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} {S A Ax : Address → Prop}
    {EvalA : EvalAssumption → Prop} {Linked : LinkedCircuitEntry → Prop}
    (t : AcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) : Prop where
  checked : mode.bindingCond sem.BindingValid →
    ∀ x, S x → sem.Checked mode.bindingOf Ax EvalA Linked x
  dep_closed : ∀ x y, S x → sem.Dep x y → S y ∨ A y
  tree_order : HashAcyclicity.TreeOrderDischarged (HashAcyclicity.inOrderCheckEnvLeaves t) S A
  leaves_ok : ∀ leaf ∈ HashAcyclicity.inOrderCheckEnvLeaves t,
    HashAcyclicity.CheckEnvLeafOk sem mode Ax EvalA Linked leaf
  unlinked_zero_dynamicLink : mode.isLinked = false → t.dynamicLinkDischarges = 0

/-- **Unified Conditional Aggregate Meaning Theorem (`aggregated_root_conditional_meaning`):**
Holds unconditionally for EVERY `.checkEnv` `AcceptedAggrTree` across ALL 11 validator modes
(`3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17`), with ZERO `WellFounded` hypothesis. -/
theorem aggregated_root_conditional_meaning
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} {S A Ax : Address → Prop}
    {EvalA : EvalAssumption → Prop} {Linked : LinkedCircuitEntry → Prop}
    (t : AcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) :
    ConditionalAggrMeaning t := by
  obtain ⟨hChk, hCl, _⟩ := aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)
  obtain ⟨hOrd, hOk⟩ := HashAcyclicity.acceptedAggrTree_checkEnv_treeOrder t
  exact
    { checked := hChk
      dep_closed := hCl
      tree_order := hOrd
      leaves_ok := hOk
      unlinked_zero_dynamicLink := fun hUnl =>
        acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t }

/-- **Conditional 19-Shape Soundness by Derived Tree Order (`aggregated_root_conditional_sound_treeOrder`):**
Covers ALL 11 validator modes (`3, 4, 5, 10, 11, 12, 13, 14, 15, 16, 17`) with arbitrary open
assumptions `A`, axioms `Ax`, eval assumptions `EvalA`, and linked circuits `Linked` — with
**zero** `WellFounded sem.Dep` hypothesis. -/
theorem aggregated_root_conditional_sound_treeOrder
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} {S A Ax : Address → Prop}
    {EvalA : EvalAssumption → Prop} {Linked : LinkedCircuitEntry → Prop}
    {Valid : Address → Prop}
    (hCond : mode.bindingCond sem.BindingValid)
    (hRootAsms : ∀ a, A a → Valid a)
    (hLeafStep : ∀ (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked mode.bindingOf Ax EvalA Linked x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid a) →
      ∀ s, leaf.S s → Valid s)
    (t : AcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) :
    ∀ x, S x → Valid x :=
  HashAcyclicity.aggrDerivation19_checkEnv_conditional_sound_treeOrder
    hCond hRootAsms hLeafStep (acceptedAggrTree_refines_derivation19 t)

/-- **Unconditional Unlinked `CheckEnv` Soundness by Derived Tree Order (Zero `WellFounded`):**
Upgrades `aggregated_root_checkEnv_sound` by eliminating `hWf : WellFounded (fun y x => sem.Dep x y)`
for validators `3` and `5`, while preserving `t.dynamicLinkDischarges = 0`. -/
theorem aggregated_root_checkEnv_sound_treeOrder
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hLeafStep : ∀ b Ax (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid b Ax a) →
      ∀ s, leaf.S s → Valid b Ax s)
    {mode : ValidatorMode Address} {S Ax : Address → Prop}
    (hDis : mode.isBindingDischarged = true)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    (∀ x, S x → Valid mode.bindingOf Ax x) ∧ t.dynamicLinkDischarges = 0 := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at hDis ⊢
  exact ⟨HashAcyclicity.aggrDerivation19_checkEnv_unconditional_sound_treeOrder
      hLeafStep hDis (acceptedAggrTree_refines_derivation19 t),
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t⟩

/-- **Mode 3a Linked `CheckEnv` Soundness by Derived Tree Order (Validator `12`, Zero `WellFounded`).** -/
theorem aggregated_root_linked_checkEnv_sound_treeOrder
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → (LinkedCircuitEntry → Prop) → Address → Prop}
    (hLeafStep : ∀ b Ax Linked (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) Linked x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid b Ax Linked a) →
      ∀ s, leaf.S s → Valid b Ax Linked s)
    {b : Address} {S A Ax : Address → Prop} {Linked : LinkedCircuitEntry → Prop}
    (hRootAsms : ∀ a, A a → Valid b Ax Linked a)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.linked b) S A Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x :=
  aggregated_root_conditional_sound_treeOrder (mode := .linked b) trivial hRootAsms
    (fun leaf hC hCl hA => hLeafStep b Ax Linked leaf hC hCl hA) t

/-- **Validator `13` (`bindingLinked`) Soundness by Derived Tree Order (Zero `WellFounded`).**
Conditional on `sem.BindingValid b` and any open assumptions `A` / eval assumptions `EvalA`,
with explicit `Linked` circuits. -/
theorem aggregated_root_bindingLinked_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {b : Address} {S A Ax : Address → Prop}
    {EvalA : EvalAssumption → Prop} {Linked : LinkedCircuitEntry → Prop}
    {Valid : Address → Prop}
    (hBind : sem.BindingValid b)
    (hRootAsms : ∀ a, A a → Valid a)
    (hLeafStep : ∀ (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax EvalA Linked x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid a) →
      ∀ s, leaf.S s → Valid s)
    (t : AcceptedAggrTree sem batchClaim (.checkEnv (.bindingLinked b) S A Ax EvalA Linked)) :
    ∀ x, S x → Valid x :=
  aggregated_root_conditional_sound_treeOrder (mode := .bindingLinked b) hBind hRootAsms hLeafStep t

/-- **Shape `15` Cross-Binding Soundness (`aggregated_root_crossBinding_sound`, Validator `5`,
Zero `WellFounded`):** for an accepted `.literalClass k` root (`A = ∅`, `EvalA = ∅`, `Linked = ∅`,
explicit `A7` axioms `Ax`), every subject `x ∈ S` satisfies `Valid k Ax x` and zero Mode 3a
dynamic-link discharges occurred (`t.dynamicLinkDischarges = 0`). -/
theorem aggregated_root_crossBinding_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hLeafStep : ∀ k Ax (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked k Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid k Ax a) →
      ∀ s, leaf.S s → Valid k Ax s)
    {k : Address} {S Ax : Address → Prop}
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.literalClass k) S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    (∀ x, S x → Valid k Ax x) ∧ t.dynamicLinkDischarges = 0 :=
  aggregated_root_checkEnv_sound_treeOrder hLeafStep rfl t

/-- **Shape `16` `Catalog` Soundness by Derived Tree Order (`aggregated_root_catalog_sound_treeOrder`,
Zero `WellFounded`):** every member `(b, S, Ax)` of an accepted `Catalog` root satisfies
`Valid b Ax x` for all `x ∈ S`, with ZERO `WellFounded` hypothesis and `t.dynamicLinkDischarges = 0`. -/
theorem aggregated_root_catalog_sound_treeOrder
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hLeafStep : ∀ b Ax (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid b Ax a) →
      ∀ s, leaf.S s → Valid b Ax s)
    {members : (Address × (Address → Prop) × (Address → Prop)) → Prop}
    (t : AcceptedAggrTree sem batchClaim (.catalogStmt members)) :
    (∀ b S Ax, members (b, S, Ax) → ∀ x, S x → Valid b Ax x) ∧
    t.dynamicLinkDischarges = 0 :=
  ⟨HashAcyclicity.aggrDerivation19_catalog_sound_treeOrder
      hLeafStep (acceptedAggrTree_refines_derivation19 t),
    acceptedAggrTree_catalog_zero_dynamicLinkDischarges t⟩

/-- **Validator `10` (`evalAssumed`) Soundness by Derived Tree Order (Zero `WellFounded`).**
Carries explicit `EvalA` (and optional open `A`, `Ax`), with `Linked = ∅` and
`t.dynamicLinkDischarges = 0`. -/
theorem aggregated_root_evalAssumed_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {b : Address} {S A Ax : Address → Prop} {EvalA : EvalAssumption → Prop}
    {Valid : Address → Prop}
    (hRootAsms : ∀ a, A a → Valid a)
    (hLeafStep : ∀ (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax EvalA (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid a) →
      ∀ s, leaf.S s → Valid s)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.evalAssumed b) S A Ax EvalA (fun _ => False))) :
    (∀ x, S x → Valid x) ∧ t.dynamicLinkDischarges = 0 :=
  ⟨aggregated_root_conditional_sound_treeOrder (mode := .evalAssumed b) trivial hRootAsms hLeafStep t,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges rfl t⟩

/-- **Validator `11` (`bindingEvalAssumed`) Soundness by Derived Tree Order (Zero `WellFounded`).**
Explicitly requires `sem.BindingValid b` (matching the circuit's validator `11` semantics:
`aggr_discharge_binding` does NOT discharge validator `11 → 10`) together with `EvalA`, with
`Linked = ∅` and `t.dynamicLinkDischarges = 0`. -/
theorem aggregated_root_bindingEvalAssumed_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {b : Address} {S A Ax : Address → Prop} {EvalA : EvalAssumption → Prop}
    {Valid : Address → Prop}
    (hBind : sem.BindingValid b)
    (hRootAsms : ∀ a, A a → Valid a)
    (hLeafStep : ∀ (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax EvalA (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid a) →
      ∀ s, leaf.S s → Valid s)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.bindingEvalAssumed b) S A Ax EvalA (fun _ => False))) :
    (∀ x, S x → Valid x) ∧ t.dynamicLinkDischarges = 0 :=
  ⟨aggregated_root_conditional_sound_treeOrder (mode := .bindingEvalAssumed b) hBind hRootAsms hLeafStep t,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges rfl t⟩

/-- **Validators `14` (`evalDischarged`) & `15` (`bindingEvalDischarged`) Mode 2 Soundness
(Zero `WellFounded`):** full Mode 2 eval discharge (`EvalA = ∅`, `Linked = ∅`,
`t.dynamicLinkDischarges = 0`). -/
theorem aggregated_root_evalDischarged_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} {S A Ax : Address → Prop}
    {Valid : Address → Prop}
    (hMode : (∃ b, mode = .evalDischarged b) ∨ (∃ b, mode = .bindingEvalDischarged b))
    (hCond : mode.bindingCond sem.BindingValid)
    (hRootAsms : ∀ a, A a → Valid a)
    (hLeafStep : ∀ (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked mode.bindingOf Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid a) →
      ∀ s, leaf.S s → Valid s)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S A Ax (fun _ => False) (fun _ => False))) :
    (∀ x, S x → Valid x) ∧ t.dynamicLinkDischarges = 0 := by
  have hUnl : mode.isLinked = false := by
    rcases hMode with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> rfl
  exact ⟨aggregated_root_conditional_sound_treeOrder hCond hRootAsms hLeafStep t,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t⟩

/-- **Validators `16` (`evalMode2Partial`) & `17` (`bindingEvalMode2Partial`) Mode 2 Partial
Soundness (Zero `WellFounded`):** F46 pure Mode 2 partial discharge (`Linked = ∅`,
`t.dynamicLinkDischarges = 0`). -/
theorem aggregated_root_evalMode2Partial_sound
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} {S A Ax : Address → Prop} {EvalA : EvalAssumption → Prop}
    {Valid : Address → Prop}
    (hMode : (∃ b, mode = .evalMode2Partial b) ∨ (∃ b, mode = .bindingEvalMode2Partial b))
    (hCond : mode.bindingCond sem.BindingValid)
    (hRootAsms : ∀ a, A a → Valid a)
    (hLeafStep : ∀ (leaf : HashAcyclicity.OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked mode.bindingOf Ax EvalA (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid a) →
      ∀ s, leaf.S s → Valid s)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S A Ax EvalA (fun _ => False))) :
    (∀ x, S x → Valid x) ∧ t.dynamicLinkDischarges = 0 := by
  have hUnl : mode.isLinked = false := by
    rcases hMode with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> rfl
  exact ⟨aggregated_root_conditional_sound_treeOrder hCond hRootAsms hLeafStep t,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t⟩

/-- **Leaf-Acyclic Unlinked `CheckEnv` Root Soundness (`aggregated_root_checkEnv_sound_of_leafAcyclic`):**
Replaces the global `WellFounded (fun y x => sem.Dep x y)` hypothesis of
`aggregated_root_checkEnv_sound` with leaf-local acyclicity on single leaves (`hLeafWf`) and
range-root batches (`hBatchWf`), backed by `Aggr.aggrDerivation19_checkEnv_sound_deterministic`
(in `Ix.Aggr.TreeOrder`, without importing `Ix.Cert.Aggr.IxVMAConditionalShardBridge`). For any
accepted 19-shape aggregation tree whose root is an assumption-free, eval-free, unlinked,
binding-discharged `CheckEnv` (`validator ∈ {3, 5}`, `A = ∅`, `EvalA = ∅`, `Linked = ∅`,
explicit axioms `Ax`):
1. every subject `x ∈ S` satisfies `Valid mode.bindingOf Ax x`, and
2. zero Shape 18 Mode 3a external dynamic-circuit discharges occurred (`t.dynamicLinkDischarges = 0`). -/
theorem aggregated_root_checkEnv_sound_of_leafAcyclic
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    {mode : ValidatorMode Address} {S Ax : Address → Prop}
    (hDis : mode.isBindingDischarged = true)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    (∀ x, S x → Valid mode.bindingOf Ax x) ∧
    t.dynamicLinkDischarges = 0 := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at hDis ⊢
  exact ⟨aggrDerivation19_checkEnv_sound_deterministic hLeafWf hBatchWf hStep hDis
      (acceptedAggrTree_refines_derivation19 t),
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t⟩

/-- **Leaf-Acyclic Mode 3a Linked `CheckEnv` Root Soundness (`aggregated_root_linked_checkEnv_sound_of_leafAcyclic`):**
Replaces the global `WellFounded (fun y x => sem.Dep x y)` hypothesis of
`aggregated_root_linked_checkEnv_sound` with leaf-local acyclicity (`hLeafWf`, `hBatchWf`),
backed by `Aggr.aggrDerivation19_linked_checkEnv_sound_deterministic` (in `Ix.Aggr.TreeOrder`,
without importing `Ix.Cert.Aggr.IxVMAConditionalShardBridge`). For an accepted 19-shape aggregation
tree closing to validator `12` (`.linked b`) with `A = ∅`, `EvalA = ∅`, explicit axioms `Ax`, and
explicit `Linked` circuit set, every subject `x ∈ S` satisfies `Valid b Ax Linked x`. -/
theorem aggregated_root_linked_checkEnv_sound_of_leafAcyclic
    {sem : AggrSemantics Address Address EvalAssumption Address K DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → (LinkedCircuitEntry → Prop) → Address → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    {b : Address} {S Ax : Address → Prop} {Linked : LinkedCircuitEntry → Prop}
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x :=
  aggrDerivation19_linked_checkEnv_sound_deterministic hLeafWf hBatchWf hStep
    (acceptedAggrTree_refines_derivation19 t)

/-! ## 5. Mechanical `#guard_msgs` Axiom Fences -/

/-- info: 'Ix.Cert.Aggr.aggregated_root_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_sound

/-- info: 'Ix.Cert.Aggr.aggregated_root_sound_of_lowered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_sound_of_lowered

/-- info: 'Ix.Cert.Aggr.aggregated_root_sound_of_certifri' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_sound_of_certifri

/-- info: 'Ix.Cert.Aggr.rootClaimDigestBound_unique_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rootClaimDigestBound_unique_or_collision

/-- info: 'Ix.Cert.Aggr.aggregated_root_sound_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_sound_bound

/-- info: 'Ix.Cert.Aggr.aggregated_root_sound_of_lowered_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_sound_of_lowered_bound

/-- info: 'Ix.Cert.Aggr.aggregated_root_sound_of_certifri_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_sound_of_certifri_bound

/-- info: 'Ix.Cert.Aggr.aggregated_root_conditional_meaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_conditional_meaning

/-- info: 'Ix.Cert.Aggr.aggregated_root_conditional_sound_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_conditional_sound_treeOrder

/-- info: 'Ix.Cert.Aggr.aggregated_root_checkEnv_sound_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_checkEnv_sound_treeOrder

/-- info: 'Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_linked_checkEnv_sound_treeOrder

/-- info: 'Ix.Cert.Aggr.aggregated_root_bindingLinked_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_bindingLinked_sound

/-- info: 'Ix.Cert.Aggr.aggregated_root_crossBinding_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_crossBinding_sound

/-- info: 'Ix.Cert.Aggr.aggregated_root_catalog_sound_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_catalog_sound_treeOrder

/-- info: 'Ix.Cert.Aggr.aggregated_root_evalAssumed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_evalAssumed_sound

/-- info: 'Ix.Cert.Aggr.aggregated_root_bindingEvalAssumed_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_bindingEvalAssumed_sound

/-- info: 'Ix.Cert.Aggr.aggregated_root_evalDischarged_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_evalDischarged_sound

/-- info: 'Ix.Cert.Aggr.aggregated_root_evalMode2Partial_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_evalMode2Partial_sound

/-- info: 'Ix.Cert.Aggr.aggregated_root_checkEnv_sound_of_leafAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_checkEnv_sound_of_leafAcyclic

/-- info: 'Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound_of_leafAcyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregated_root_linked_checkEnv_sound_of_leafAcyclic

end Ix.Cert.Aggr
