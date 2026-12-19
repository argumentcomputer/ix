import Ix.Cert.Aggr.Shapes
import Ix.Cert.Aggr.ConditionalShard
import Ix.Cert.Aggr.EndToEnd
import Ix.Cert.Aggr.IxVMAConditionalShardBridge
import IxVM_A_Refinement.Endpoint.ConditionalShards
import Aiur.MultiStarkBridge

/-! # IxVM-A Aggregation Kernel-Model Semantics (`Ix.Cert.Aggr.IxVMAAggregateSpec`)

Separated from `IxCCAiur/IxCCAiur/Compression/AggregateSpec.lean` so the compiled-leaf (`IxVM-C`)
aggregation specification and `IxCCAiur/IxCCAiur/Compression/` stay completely free of
`IxVMRefinement.Endpoint.*` and Aiur-authored `IxVM-A` TCB imports.

Provides the `IxVM-A` aggregation headlines (`ConditionalShards` +
`circuitShardedComposed` + `circuitComposed` + `Aiur.MultiStarkBridge` → `Ix.Kernel.Model W`):
* `acceptedCircuitRun_of_loweredSystem_unsegmented` and
  `acceptedCircuitRun_of_loweredSystem_segmented` — discharging `Ix.Cert.Aggr.AcceptedCircuitRun`
  directly from `Aiur.MultiStarkBridge.LoweredSystemSatisfied` for unsegmented and segmented
  (`MEMSEG = 16`) Goldilocks traces.
* `ShardedKernelModel`, `shardedKernelModel_of_shardedModelConclusion`, and
  `ixvmShardedAggrSemantics` — concrete `Aggr.AggrSemantics` instantiation over
  `IxVMRefinement.Endpoint.ConditionalShards`.
* `acceptedAggrTree_sharded_yields_kernel_model` and
  `acceptedAggrTree_singleRun_yields_kernel_model` — connecting an accepted unconditional
  `CheckEnv` aggregation tree to `IxVM.Refinement.Endpoint.circuitShardedComposed` and
  `IxVM.Refinement.Endpoint.circuitComposed`, yielding `Nonempty (Ix.Kernel.Model W (claimedEnv env))`
  + `SeedsNotFalse` + `SeedsInhabited` (barring a BLAKE3 collision).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`/`unsafe`; strictly `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

universe u

namespace Ix.Cert.Aggr.IxVMAAggregateSpec

open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxVM.Consistency IxVM.Refinement IxVM.Refinement.Endpoint
open Ix.Cert.Aggr

/-- **Discharging `Ix.Cert.Aggr.AcceptedCircuitRun` from `Aiur.MultiStarkBridge.LoweredSystemSatisfied`
(Unsegmented Goldilocks):**
Given an unsegmented lowered Multi-STARK trace family for `IxVM_A.source` at entry `verifyClaim`
satisfying `LoweredSystemSatisfied`, `physical.checkDepthPlan = true`, lookup budget `< 2 ^ 63`,
and ROM size `≤ 2 ^ 39`, constructs a full `Ix.Cert.Aggr.AcceptedCircuitRun d` (discharging
`DepthCertified`, `cfg.bits ≤ 24`, `WellFormedActivation`, `rom.Valid`, `wrows.length ≤ 2 ^ 39`,
and `plan.checkMemo = .ok ()` automatically via `Aiur.MultiStarkBridge`).

**Honest `D2` scope note:** Assumes trace-level `LoweredSystemSatisfied` (not raw FRI/STARK
proof-byte extraction from `verifyBatchBytes = true`). -/
noncomputable def acceptedCircuitRun_of_loweredSystem_unsegmented
    {d : IxVM.Refinement.Digest}
    {id : String → Except String Nat}
    (specialized : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim])
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (plan : Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (wires : List (Aiur.WireValue IxVM_A.F)) (output : Aiur.WireValue IxVM_A.F)
    (result : Aiur.Value IxVM_A.F)
    (signed : Erasure.Signed compiled.system
      { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (root : Circuit.Message IxVM_A.F)
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.system
        { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [IxVM.Refinement.digestValue d]))
    (decoded : WireValue.decode specialized.program.enums output = some result)
    (traces : List (CircuitTrace IxVM_A.F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
      extDegree romLayout root 0 traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup false extDegree romLayout)
      traces < 2 ^ 63)
    (hromCap : List.Forall₂ (fun w tr => romLayoutLanes romLayout w * tr.height ≤ 2 ^ 63)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromSmall : (extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)).entries.length ≤ 2 ^ 39)
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    AcceptedCircuitRun d :=
  let hbridge := lowerFullSystem_checkDepthPlan_checkMemo_unsegmented_goldilocks
    compiled physical plan certOK callableId idOk names fixedMaps romWidths hndRom
    logBlowup extDegree romLayout root traces hsat hrowsBound hbudget hromCap
    hromWidths hmemWidth hshaped hctxEmpty
  let wrows := Classical.choose hbridge.2.2
  let hwSpec := Classical.choose_spec hbridge.2.2
  { id := id
    specialized := specialized
    compiled := compiled
    physical := physical
    cfg := cfg
    certified := hbridge.1.1
    bits := hbridge.1.2.1
    plan := plan
    activated := hbridge.1.2.2
    rom := extractWidthROM romWidths romLayout (romTracesOf callableId plan fixedMaps logBlowup traces)
    valid := hbridge.2.1
    small := hromSmall
    wires := wires
    output := output
    result := result
    signed := signed
    root := root
    rooted := rooted
    outside := outside
    rows := wrows
    bound := hwSpec.1
    checked := hwSpec.2
    arguments := arguments
    decoded := decoded }

/-- **Discharging `Ix.Cert.Aggr.AcceptedCircuitRun` from `Aiur.MultiStarkBridge.LoweredSystemSatisfied`
(Segmented Goldilocks with `MEMSEG = 16` Interval Balance):**
Discharges `rom.Valid` via `extractWidthROM_valid_segmented_zmod` and `plan.checkMemo = .ok ()`
via `lowerFullSystem_satisfied_implies_checkMemo`.

**Honest `D2` scope note:** Assumes trace-level `LoweredSystemSatisfied` (not raw FRI/STARK
proof-byte extraction from `verifyBatchBytes = true`). -/
noncomputable def acceptedCircuitRun_of_loweredSystem_segmented
    {d : IxVM.Refinement.Digest}
    {id : String → Except String Nat}
    (specialized : Aiur.Generic.Specialized IxVM_A.source [IxVM.Refinement.verifyClaim])
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (plan : Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    {measures : Aiur.Optimized.Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.inlined.program cfg measures plan = true)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (wires : List (Aiur.WireValue IxVM_A.F)) (output : Aiur.WireValue IxVM_A.F)
    (result : Aiur.Value IxVM_A.F)
    (signed : Erasure.Signed compiled.system
      { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (root : Circuit.Message IxVM_A.F)
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Erasure.message compiled.system
        { channel := IxVM.Refinement.verifyClaim, args := wires, result := output })
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues specialized.program.enums wires
      (entryValues [IxVM.Refinement.digestValue d]))
    (decoded : WireValue.decode specialized.program.enums output = some result)
    (traces : List (CircuitTrace IxVM_A.F))
    (hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ Aiur.MultiStarkSpec.maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < 2 ^ 63)
    (hromCnt : List.Forall₂ (fun w tr => (extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromSmall : (extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)).entries.length ≤ 2 ^ 39)
    (hromWidths : ∀ w ∈ romWidths, w < 2 ^ 63)
    (hmemWidth : ∀ c ∈ Aiur.Tiling.Grouped.allChips plan, ∀ m ∈ c.memory, m.value.words.length < 2 ^ 63)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system cfg physical.system)
      (Aiur.Tiling.Grouped.allChips plan) callableId root (2 ^ 63) = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    AcceptedCircuitRun d :=
  have hplan := Aiur.Optimized.Physical.Prepared.checkDepthPlan_sound certOK
  have hp16 : 16 < Aiur.Library.U32.Goldilocks.modulus := by norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have h63lt : 2 ^ 63 < Aiur.Library.U32.Goldilocks.modulus := by norm_num [Aiur.Library.U32.Goldilocks.modulus]
  have hromValid : (extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)).Valid :=
    extractWidthROM_valid_segmented_zmod hp16 callableId idOk plan fixedMaps romWidths hndRom
      (fun w hw => lt_trans (hromWidths w hw) h63lt) logBlowup extDegree romLayout root ivlsOf
      hdisj traces hsat hromCnt
  have hctx : (Aiur.Optimized.Depth.system cfg physical.system).checkContext
      (Erasure.rawROM (extractWidthROM romWidths romLayout
        (romTracesOf callableId plan fixedMaps logBlowup traces))) root = .ok () := by
    obtain ⟨hformed, hpub, _, hwf⟩ := Circuit.System.checkContext_iff.mp hctxEmpty
    exact Circuit.System.checkContext_iff.mpr ⟨hformed, hpub, Erasure.rawROM_valid hromValid, hwf⟩
  have hmemo := lowerFullSystem_satisfied_implies_checkMemo callableId idOk plan hplan.2.2 names
    fixedMaps romWidths logBlowup true extDegree romLayout root
    (memsegPreambleLedger romWidths ivlsOf) traces hsat goldilocks_smallCast_63
    goldilocks_sixteen_lt_63 hbudget hromWidths hmemWidth hshaped hctx
  let wrows := Classical.choose hmemo
  let hwSpec := Classical.choose_spec hmemo
  { id := id
    specialized := specialized
    compiled := compiled
    physical := physical
    cfg := cfg
    certified := hplan.1
    bits := hplan.2.1
    plan := plan
    activated := hplan.2.2
    rom := extractWidthROM romWidths romLayout (romTracesOf callableId plan fixedMaps logBlowup traces)
    valid := hromValid
    small := hromSmall
    wires := wires
    output := output
    result := result
    signed := signed
    root := root
    rooted := rooted
    outside := outside
    rows := wrows
    bound := hwSpec.1.trans hrowsBound
    checked := hwSpec.2
    arguments := arguments
    decoded := decoded }

/-- **Unified `IxVM-A` Set-Theoretic Model Postcondition (`ShardedKernelModel`):**
States that either a BLAKE3 collision occurred across the shard + binding runs, OR the binding
table `tRole` admits at `b` (`AllBound`, `TableShape`) and there exists a consistent kernel
environment `env` extending `envT` covering EVERY constant in `seeds` such that:
1. **`Nonempty (Ix.Kernel.Model W (claimedEnv env))`** for EVERY `W : Type u` with `[Ix.Kernel.SetTheory W]`,
2. **`SeedsNotFalse`** (no constant in `seeds` has type `False`), and
3. **`SeedsInhabited`** (every constant's stored type in `seeds` is inhabited in every model). -/
def ShardedKernelModel
    (allCalls callsB : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F))
    (shardBytes : List ByteArray) (bytesB : ByteArray)
    (V : IxVM.Refinement.View) (b : _root_.Address) (seeds : List _root_.Address) : Prop :=
  V.HashedCollision (shardBytes ++ bytesB :: committedFootprint) (allCalls ++ callsB) ∨
    ComposedWith.{u}
      (fun tRole R envT =>
        (∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
          LoadedBy allCalls E₀ ∧
          (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
          (∀ s ∈ seeds, ∀ s', SeedConstant E₀ s s' →
            ∃ ci, env.find? (keyOf tRole s') = some ci ∧
              (PinnedBasis ci ∨ KeptIn tRole (storeOver E₀ R) (blobOver E₀ R) s' ci)) ∧
          (∀ (W : Type u) [Ix.Kernel.SetTheory W],
            Nonempty (Ix.Kernel.Model W (claimedEnv env)))) ∧
        (∀ (W : Type u) [Ix.Kernel.SetTheory W], SeedsNotFalse allCalls tRole R seeds) ∧
        SeedsInhabited.{u} allCalls tRole R seeds)
      callsB b

theorem shardedKernelModel_of_shardedModelConclusion
    {allCalls callsB : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)}
    {shardBytes : List ByteArray} {bytesB : ByteArray}
    {V : IxVM.Refinement.View} {b : _root_.Address} {seeds : List _root_.Address}
    (h : ShardedModelConclusion.{u} allCalls callsB shardBytes bytesB V b seeds) :
    ShardedKernelModel.{u} allCalls callsB shardBytes bytesB V b seeds := by
  rcases h with hcol | ⟨tb, tRole, R, envT, htb, ht, hall, hload, hshape, hread⟩
  · exact Or.inl hcol
  · have hread' := hread
    obtain ⟨E₀, env, hloadE, _, hsub, _, hcov, hmod⟩ := hread'
    exact Or.inr ⟨tb, tRole, R, envT, htb, ht, hall, hload, hshape,
      ⟨E₀, env, hloadE, hsub, hcov, hmod⟩,
      fun W _ => ConsistentReadOver.seeds_not_false W hread,
      ConsistentReadOver.seeds_inhabited hread⟩

/-- **`IxVM-A` Concrete `Aggr.AggrSemantics` Instantiation (`ixvmShardedAggrSemantics`):**
Concretely instantiates ALL fields and ALL 6 semantic laws of `Aggr.AggrSemantics` over
`IxVMRefinement.Endpoint.ConditionalShards`. -/
def ixvmShardedAggrSemantics
    (allCalls callsB : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F))
    (shardBytes : List ByteArray) (bytesB : ByteArray)
    (V : IxVM.Refinement.View) (b₀ : _root_.Address) (seeds : List _root_.Address)
    (Dep : _root_.Address → _root_.Address → Prop)
    (AxHolds : _root_.Address → _root_.Address → Prop)
    (EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop)
    (LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (LiteralClassOf : _root_.Address → _root_.Address → Prop)
    (DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop)
    (LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀)
    (hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a)
    (hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e)
    (hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l)
    (shardCount : Nat → Nat)
    (shardResidual : Nat → Nat → Ix.Cert.MultiStark.K)
    (messagesAccFn : Nat → Ix.Cert.MultiStark.K)
    (hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S A Ax EvalA →
      ((mode.bindingCond (fun b => b = b₀) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun _ x => x ∈ seeds → ShardedKernelModel.{u} allCalls callsB shardBytes bytesB V b₀ seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry where
  Checked := ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
    (fun _ x => x ∈ seeds → ShardedKernelModel.{u} allCalls callsB shardBytes bytesB V b₀ seeds)
  Dep := Dep
  BindingValid := fun b => b = b₀
  LiteralClassOf := LiteralClassOf
  EvalValid := ConditionalEvalValid AxHolds EvalHolds
  DynamicLinkValid := DynamicLinkValid
  LinkedRecords := LinkedRecords
  residualMonoid := Ix.Cert.Aggr.kResidualMonoid
  shardCount := shardCount
  shardResidual := shardResidual
  messagesAcc := messagesAccFn
  checked_mono_ax := fun hSub hC hAx hEv hLnk => hC (fun a ha => hAx a (hSub a ha)) hEv hLnk
  checked_discharge_eval := fun hRem hE hC hAx hAfter hLnk =>
    hC hAx (fun e he => by
      rcases (hRem.before_iff e).mp he with rfl | hm
      · exact hE hAx
      · exact hAfter e hm) hLnk
  checked_discharge_eval_via_link := fun hRem hDL hRec hMerge hC =>
    conditionalCheckedWithLinks_discharge_via_link hRem hMerge (hLinkSound hDL hRec) hC
  evalValid_mono_ax := fun hSub hE => conditionalEvalValid_mono_ax hSub hE
  checked_to_class := fun hCls hC hAxK hEvK hLnkK =>
    hC (fun a ha => hClassAx hCls (hAxK a ha))
       (fun e he => hClassEval hCls (hEvK e he))
       (fun l hl => hClassLink hCls (hLnkK l hl))
  batch_balance_sound := hBatchSound

/-- **`IxVM-A` Sharded Headline Theorem (`acceptedAggrTree_sharded_yields_kernel_model`):**
Conjoins an accepted unconditional `CheckEnv` aggregation tree (under standard binding-discharged
validator `3` `.validated b` or literal-class validator `5` `.literalClass k`, with `A = ∅`,
`Ax = ∅`, `EvalA = ∅`, `Linked = ∅`) with an accepted `binding spec b` circuit run `runB` and
a finite closed DAG partition `shardRuns` of conditional `IxVM-A` shard runs via
`IxVM.Refinement.Endpoint.circuitShardedComposed` (`ConditionalShards.lean`) — discharging
sharded gluing unconditionally with zero external `CompiledPartitionCoherence` assumption.

**Honest `D2` scope note:** Assumes `AcceptedCircuitRun` (trace-level `checkMemo` satisfaction)
for `runB` and `shardRuns`, and conjoins the tree invariants of `t` with `circuitShardedComposed`
rather than extracting `shardRuns` from `t`'s opaque `verifyBatchBytes` child proofs. -/
theorem acceptedAggrTree_sharded_yields_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    {b : _root_.Address} {S : _root_.Address → Prop}
    {dB : IxVM.Refinement.Digest} (runB : AcceptedCircuitRun dB)
    {bytesB : ByteArray} {spec : _root_.Address}
    (hdeB : Ix.Claim.de bytesB = .ok (.binding spec b))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    (shardRuns : List (Sigma AcceptedCircuitRun))
    (hSumRom : (shardRuns.map fun r => r.2.rom.entries.length).sum ≤ 2 ^ 39)
    {assumed : Bool} {V : IxVM.Refinement.View} {entries : List ShardClaimEntry}
    (hPart : ClosedShardPartition (shardRuns.map (·.1)) b assumed V entries)
    (hS : ∀ x, S x ↔ x ∈ ShardClaimEntry.allSeeds entries)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    ∃ (callsB : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F))
      (shardCalls : List (List (Aiur.Generic.SourceSemantics.Call IxVM_A.F))),
      (∃ vB hB, Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
          [IxVM.Refinement.digestValue dB] [] vB hB callsB ∧
        Aiur.Generic.SourceSemantics.CallsInROM (runB.compiled.traceROM runB.rom) callsB) ∧
      List.Forall₂ (fun (run : Sigma AcceptedCircuitRun) calls =>
        ∃ v h, Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
            [IxVM.Refinement.digestValue run.1] [] v h calls ∧
          Aiur.Generic.SourceSemantics.CallsInROM (run.2.compiled.traceROM run.2.rom) calls)
        shardRuns shardCalls ∧
      (NoBlockAssumedRef shardCalls.flatten (ShardClaimEntry.allAsms entries) →
        (∀ x, S x → sem.Checked mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x) ∧
        (∀ x y, S x → sem.Dep x y → S y) ∧
        t.dynamicLinkDischarges = 0 ∧
        (V.HashedCollision (ShardClaimEntry.allBytes entries ++ bytesB :: committedFootprint)
            (shardCalls.flatten ++ callsB) ∨
          ComposedWith.{u}
            (fun tRole R envT =>
              (∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
                LoadedBy shardCalls.flatten E₀ ∧
                (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
                (∀ s, S s → ∀ s', SeedConstant E₀ s s' →
                  ∃ ci, env.find? (keyOf tRole s') = some ci ∧
                    (PinnedBasis ci ∨ KeptIn tRole (storeOver E₀ R) (blobOver E₀ R) s' ci)) ∧
                Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
              SeedsNotFalse shardCalls.flatten tRole R (ShardClaimEntry.allSeeds entries) ∧
              SeedsInhabited.{u} shardCalls.flatten tRole R (ShardClaimEntry.allSeeds entries))
            callsB b)) := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.isLinked] at hDis ⊢
  have hBindCond : mode.bindingCond sem.BindingValid := by
    cases mode <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.bindingCond] at hDis ⊢
  obtain ⟨hChk, hCl, _⟩ := _root_.Aggr.aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)
  obtain ⟨vB, hB, callsB, hObsB, hCarB, hShards⟩ :=
    circuitShardedComposed.{u} runB.compiled runB.physical runB.certified runB.bits runB.plan
      runB.activated runB.valid runB.small dB runB.signed runB.rooted runB.outside runB.bound
      runB.checked runB.arguments runB.decoded
  obtain ⟨shardCalls, hCarShards, hSpec⟩ := hShards shardRuns hSumRom
  refine ⟨callsB, shardCalls, ⟨vB, hB, hObsB, hCarB⟩, hCarShards, fun hNoBlk => ?_⟩
  refine ⟨hChk hBindCond, fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t, ?_⟩
  have hMod := shardedModelConclusion_of_shardedComposedSpec hSpec hdeB hdB hPart hNoBlk
  rcases shardedKernelModel_of_shardedModelConclusion hMod with hCol | hOk
  · exact Or.inl hCol
  · refine Or.inr (ComposedWith.imp (fun tRole R envT ⟨⟨E₀, env, hE₀, hSub, hCov, hM⟩, hNF, hInh⟩ => ?_) hOk)
    exact ⟨⟨E₀, env, hE₀, hSub, fun s hs => hCov s ((hS s).mp hs), hM W⟩, hNF W, hInh⟩

/-- **Single-Run `IxVM-A` `circuitComposed` Corollary (`acceptedAggrTree_singleRun_yields_kernel_model`):**
Conjoins an accepted unconditional `CheckEnv` aggregation tree (under standard validator `3`)
with a single `InScopeTyping` run `runA` and `binding` run `runB` via
`IxVM.Refinement.Endpoint.circuitComposed` to an actual `Nonempty (Ix.Kernel.Model W (claimedEnv env))`. -/
theorem acceptedAggrTree_singleRun_yields_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {b : _root_.Address} {S : _root_.Address → Prop}
    {dB dA : IxVM.Refinement.Digest}
    (runB : AcceptedCircuitRun dB) (runA : AcceptedCircuitRun dA)
    {bytesB : ByteArray} {spec : _root_.Address}
    (hdeB : Ix.Claim.de bytesB = .ok (.binding spec b))
    (hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB)
    {bytesA : ByteArray} {cA : Ix.Claim}
    (hdeA : Ix.Claim.de bytesA = .ok cA)
    (hdA : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesA) = dA)
    (hsc : InScopeTyping cA)
    {ctx : Ix.ClaimContext} (hctx : cA.context? = some ctx) (hba : ctx.binding = b)
    {V : IxVM.Refinement.View} {seeds : List _root_.Address} (hseeds : ClaimSeeds cA V seeds)
    (hS : ∀ x, S x ↔ x ∈ seeds)
    (t : AcceptedAggrTree sem batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    ∃ (callsB callsA : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)),
      t.dynamicLinkDischarges = 0 ∧
      (V.HashedCollision (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
        ComposedWith.{u}
          (fun tRole R envT =>
            (∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
              LoadedBy callsA E₀ ∧
              (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
              (∀ s, S s → ∀ s', SeedConstant E₀ s s' →
                ∃ ci, env.find? (keyOf tRole s') = some ci ∧
                  (PinnedBasis ci ∨ KeptIn tRole (storeOver E₀ R) (blobOver E₀ R) s' ci)) ∧
              Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
            SeedsNotFalse callsA tRole R seeds ∧
            SeedsInhabited.{u} callsA tRole R seeds)
          callsB b) := by
  obtain ⟨_, _, callsB, _, _, hA⟩ :=
    circuitComposed.{u} runB.compiled runB.physical runB.certified runB.bits runB.plan
      runB.activated runB.valid runB.small dB runB.signed runB.rooted runB.outside runB.bound
      runB.checked runB.arguments runB.decoded
  obtain ⟨_, _, callsA, _, _, hComp⟩ :=
    hA runA.compiled runA.physical runA.certified runA.bits runA.plan
      runA.activated runA.valid runA.small dA runA.signed runA.rooted runA.outside runA.bound
      runA.checked runA.arguments runA.decoded
  refine ⟨callsB, callsA, acceptedAggrTree_unlinked_zero_dynamicLinkDischarges rfl t, ?_⟩
  rcases hComp.apply hdeB hdB hdeA hdA hsc hctx hba hseeds with hCol | hOk
  · exact Or.inl hCol
  · refine Or.inr (ComposedWith.imp (fun tRole R envT hread => ?_) hOk)
    have hread' := hread
    obtain ⟨E₀, env, hloadE, _, hsub, _, hcov, hmod⟩ := hread'
    exact ⟨⟨E₀, env, hloadE, hsub, fun s hs => hcov s ((hS s).mp hs), hmod W⟩,
      ConsistentReadOver.seeds_not_false W hread,
      ConsistentReadOver.seeds_inhabited hread⟩

section AxiomFences

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedCircuitRun_of_loweredSystem_unsegmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedCircuitRun_of_loweredSystem_unsegmented

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedCircuitRun_of_loweredSystem_segmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedCircuitRun_of_loweredSystem_segmented

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.ixvmShardedAggrSemantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.ixvmShardedAggrSemantics

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_sharded_yields_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_sharded_yields_kernel_model

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_yields_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_yields_kernel_model

end AxiomFences

end Ix.Cert.Aggr.IxVMAAggregateSpec
