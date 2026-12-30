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
* `ShardedKernelModel`, `shardedKernelModel_of_shardedModelConclusion`,
  `AcceptedBindingWitness`, `AcceptedSingleRunTypingWitness`, `AcceptedSingleRunWitness`,
  `AcceptedShardedRunsWitness`, `AcceptedShardedWitness`, `ClassReach`,
  `ixvmSingleRunAggrSemantics`, and `ixvmShardedAggrSemantics` — concrete `Aggr.AggrSemantics`
  instantiations whose `BindingValid` and `Checked` predicates carry `AcceptedCircuitRun`
  witnesses tied directly to the tree's binding/subject/digest payloads.
* `acceptedAggrTree_extract_binding_witness`, `acceptedAggrTree_singleRun_extract_witness`,
  `acceptedAggrTree_sharded_extract_witness`, `acceptedAggrTree_sharded_yields_kernel_model`,
  and `acceptedAggrTree_singleRun_yields_kernel_model` — extracting `runB`, `runA` (and
  `shardRuns`) directly from `t : AcceptedAggrTree` and composing with
  `IxVM.Refinement.Endpoint.circuitComposed` / `IxVM.Refinement.Endpoint.circuitShardedComposed`
  to yield `Nonempty (Ix.Kernel.Model W (claimedEnv env))` + `SeedsNotFalse` + `SeedsInhabited`
  (barring a BLAKE3 collision).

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

/-- An accepted `IxVM-A` `binding` circuit execution witnessing `.binding spec b` at
binding address `b`, carrying its public claim digest `dB`, raw claim bytes `bytesB`,
spec address `spec`, and `AcceptedCircuitRun dB`. -/
structure AcceptedBindingWitness (b : _root_.Address) where
  dB : IxVM.Refinement.Digest
  runB : AcceptedCircuitRun dB
  bytesB : ByteArray
  spec : _root_.Address
  hdeB : Ix.Claim.de bytesB = .ok (.binding spec b)
  hdB : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesB) = dB

/-- An accepted `IxVM-A` single-run unconditional typing execution (`InScopeTyping`) under
binding address `b` and view `V`, whose `ClaimSeeds` match `S` (the typing half paired with
`AcceptedBindingWitness b` to form `AcceptedSingleRunWitness`). -/
structure AcceptedSingleRunTypingWitness (V : IxVM.Refinement.View) (b : _root_.Address)
    (S : _root_.Address → Prop) where
  dA : IxVM.Refinement.Digest
  runA : AcceptedCircuitRun dA
  bytesA : ByteArray
  cA : Ix.Claim
  ctx : Ix.ClaimContext
  seeds : List _root_.Address
  hdeA : Ix.Claim.de bytesA = .ok cA
  hdA : IxVM.Refinement.packDigest (_root_.Address.blake3Pure bytesA) = dA
  hsc : InScopeTyping cA
  hctx : cA.context? = some ctx
  hba : ctx.binding = b
  hseeds : ClaimSeeds cA V seeds
  hS : ∀ x, S x ↔ x ∈ seeds

/-- A paired single-run `IxVM-A` witness carried by `ixvmSingleRunAggrSemantics`: combines
an accepted binding execution `AcceptedBindingWitness b` (`runB`, `bytesB`, `dB`) with an
accepted unconditional typing execution `AcceptedSingleRunTypingWitness V b S`
(`runA`, `bytesA`, `dA`, `seeds`). -/
structure AcceptedSingleRunWitness (V : IxVM.Refinement.View) (b : _root_.Address)
    (S : _root_.Address → Prop) where
  binding : AcceptedBindingWitness b
  typing : AcceptedSingleRunTypingWitness V b S

/-- An accepted closed conditional-shard partition of `IxVM-A` circuit runs under binding `b`,
view `V`, and subject set `S` (the shard-partition half paired with `AcceptedBindingWitness b`
to form `AcceptedShardedWitness`). -/
structure AcceptedShardedRunsWitness (V : IxVM.Refinement.View) (b : _root_.Address)
    (S : _root_.Address → Prop) where
  shardRuns : List (Sigma AcceptedCircuitRun)
  hSumRom : (shardRuns.map fun r => r.2.rom.entries.length).sum ≤ 2 ^ 39
  assumed : Bool
  entries : List ShardClaimEntry
  hPart : ClosedShardPartition (shardRuns.map (·.1)) b assumed V entries
  hS : ∀ x, S x ↔ x ∈ ShardClaimEntry.allSeeds entries

/-- A paired sharded `IxVM-A` witness carried by `ixvmShardedAggrSemantics`: combines an
accepted binding execution `AcceptedBindingWitness b` (`runB`, `bytesB`, `dB`) with a closed
DAG partition `AcceptedShardedRunsWitness V b S` (`shardRuns`, `entries`, `hPart`). -/
structure AcceptedShardedWitness (V : IxVM.Refinement.View) (b : _root_.Address)
    (S : _root_.Address → Prop) where
  binding : AcceptedBindingWitness b
  shards : AcceptedShardedRunsWitness V b S

/-- Reflexive-transitive reachability along `LiteralClassOf`: `0` hops for a direct
`.validated b` root and `1+` hops when Shape 15 (`crossBinding`) lifts a validated binding `b`
into a 13-role `.literalClass k`. -/
inductive ClassReach (LiteralClassOf : _root_.Address → _root_.Address → Prop) :
    _root_.Address → _root_.Address → Prop where
  | refl (b : _root_.Address) : ClassReach LiteralClassOf b b
  | step {a b c : _root_.Address} :
      ClassReach LiteralClassOf a b → LiteralClassOf b c → ClassReach LiteralClassOf a c

/-- When no `LiteralClassOf` edge targets `b₀`, `ClassReach LiteralClassOf b b₀` forces `b = b₀`. -/
theorem ClassReach.eq_of_no_incoming {LiteralClassOf : _root_.Address → _root_.Address → Prop}
    {b b₀ : _root_.Address} (hNo : ∀ a, ¬ LiteralClassOf a b₀)
    (h : ClassReach LiteralClassOf b b₀) : b = b₀ := by
  cases h with
  | refl => rfl
  | step _ hEdge => exact (hNo _ hEdge).elim

/-- **`IxVM-A` Concrete Single-Run `Aggr.AggrSemantics` Instantiation
(`ixvmSingleRunAggrSemantics`):**
Concretely instantiates ALL fields and ALL 6 semantic laws of `Aggr.AggrSemantics` for
single-run `IxVM-A` trees (`validator 3` / `dischargeBinding` from `validator 4`), where:
- `BindingValid b` carries `Nonempty (AcceptedBindingWitness b)` (`runB` tied to `b` / `bytesB`),
- `Checked b Ax EvalA Linked x` carries `AcceptedSingleRunWitness V b S₀` (`runB` + `runA` tied
  to `b`, `bytesB`, `bytesA`, `S₀`, with `x ∈ typing.seeds`), conditioned on `Ax`, `EvalA`, `Linked`. -/
def ixvmSingleRunAggrSemantics
    (V : IxVM.Refinement.View) (S₀ : _root_.Address → Prop)
    (Dep : _root_.Address → _root_.Address → Prop)
    (AxHolds : _root_.Address → _root_.Address → Prop)
    (EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop)
    (LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop)
    (LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop)
    (hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀)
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
      ((mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun b x => ∃ w : AcceptedSingleRunWitness V b S₀, x ∈ w.typing.seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry where
  Checked := ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
    (fun b x => ∃ w : AcceptedSingleRunWitness V b S₀, x ∈ w.typing.seeds)
  Dep := Dep
  BindingValid := fun b => Nonempty (AcceptedBindingWitness b)
  LiteralClassOf := fun _ _ => False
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
  checked_to_class := fun hCls => False.elim hCls
  batch_balance_sound := hBatchSound

/-- **`IxVM-A` Concrete Sharded `Aggr.AggrSemantics` Instantiation (`ixvmShardedAggrSemantics`):**
Concretely instantiates ALL fields and ALL 6 semantic laws of `Aggr.AggrSemantics` over
`IxVMRefinement.Endpoint.ConditionalShards`, where:
- `BindingValid b` carries `Nonempty (AcceptedBindingWitness b)` (`runB` tied to `b` / `bytesB`),
- `Checked key Ax EvalA Linked x` carries `AcceptedShardedWitness V b S₀` (`runB` + `shardRuns`
  + `ClosedShardPartition` tied to `b`, `bytesB`, `entries`, `S₀`) with `ClassReach LiteralClassOf b key`
  and `x ∈ ShardClaimEntry.allSeeds w.shards.entries`. -/
def ixvmShardedAggrSemantics
    (V : IxVM.Refinement.View) (S₀ : _root_.Address → Prop)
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
      ((mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) → ∀ x, S x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun key x => ∃ (b : _root_.Address) (w : AcceptedShardedWitness V b S₀),
              ClassReach LiteralClassOf b key ∧ x ∈ ShardClaimEntry.allSeeds w.shards.entries)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S x → Dep x y → S y ∨ A y))) :
    _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry where
  Checked := ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
    (fun key x => ∃ (b : _root_.Address) (w : AcceptedShardedWitness V b S₀),
      ClassReach LiteralClassOf b key ∧ x ∈ ShardClaimEntry.allSeeds w.shards.entries)
  Dep := Dep
  BindingValid := fun b => Nonempty (AcceptedBindingWitness b)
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
  checked_to_class := fun hCls hC hAxK hEvK hLnkK => by
    obtain ⟨b₀, w, hReach, hx⟩ :=
      hC (fun a ha => hClassAx hCls (hAxK a ha))
         (fun e he => hClassEval hCls (hEvK e he))
         (fun l hl => hClassLink hCls (hLnkK l hl))
    exact ⟨b₀, w, .step hReach hCls, hx⟩
  batch_balance_sound := hBatchSound

/-! ## Leaf Extraction from `AcceptedAggrTree` -/

/-- Structural extraction from any `.bindingStmt b` subtree of an `AcceptedAggrTree`:
recovers a verified child proof `vp ∈ t.childProofs` together with `sem.BindingValid b`. -/
theorem acceptedAggrTree_extract_binding_witness
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {b : _root_.Address}
    (t : AcceptedAggrTree sem batchClaim (.bindingStmt b)) :
    (∃ vp ∈ t.childProofs, True) ∧ sem.BindingValid b := by
  have hAux : ∀ {stmt} (tr : AcceptedAggrTree sem batchClaim stmt),
      ∀ {b'}, stmt = .bindingStmt b' → (∃ vp ∈ tr.childProofs, True) ∧ sem.BindingValid b' := by
    intro stmt tr
    induction tr with
    | bindingLeaf vp hB =>
      intro b' hEq
      cases hEq
      exact ⟨⟨vp, by simp [AcceptedAggrTree.childProofs], trivial⟩, hB⟩
    | wrap _ vp tSub ih =>
      intro b' hEq
      obtain ⟨_, hB⟩ := ih hEq
      exact ⟨⟨vp, by simp [AcceptedAggrTree.childProofs], trivial⟩, hB⟩
    | _ => intro _ hEq; cases hEq
  exact hAux t rfl

/-- Every `.checkEnv` node in an `AcceptedAggrTree` executes at least one `VerifiedChildProof`. -/
theorem acceptedAggrTree_checkEnv_has_childProof
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} {S A Ax : _root_.Address → Prop}
    {EvalA : Ix.DynamicLink.EvalAssumption → Prop}
    {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    (t : AcceptedAggrTree sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) :
    t.childProofs ≠ [] := by
  cases t <;> simp [AcceptedAggrTree.childProofs]

/-- **Single-Run Leaf Extraction (`acceptedAggrTree_singleRun_extract_witness`):**
From an accepted unconditional `CheckEnv` tree `t` instantiated with `ixvmSingleRunAggrSemantics`
at validator `3` (`.validated b`) covering a nonempty subject set `S`, extracts directly from `t`:
1. `Nonempty (AcceptedSingleRunWitness V b S)` (both `runB` and `runA` tied to `b`, `bytesB`, `bytesA`, `S`),
2. `t.childProofs ≠ []`,
3. `Dep`-closure of `S`, and
4. `t.dynamicLinkDischarges = 0`. -/
theorem acceptedAggrTree_singleRun_extract_witness
    {V : IxVM.Refinement.View} {b : _root_.Address} {S : _root_.Address → Prop}
    {Dep : _root_.Address → _root_.Address → Prop}
    {AxHolds : _root_.Address → _root_.Address → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    {LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀}
    {shardCount : Nat → Nat}
    {shardResidual : Nat → Nat → Ix.Cert.MultiStark.K}
    {messagesAccFn : Nat → Ix.Cert.MultiStark.K}
    {hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S' A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S' A Ax EvalA →
      ((mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) → ∀ x, S' x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun b x => ∃ w : AcceptedSingleRunWitness V b S, x ∈ w.typing.seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S' x → Dep x y → S' y ∨ A y))}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hNonempty : ∃ x₀, S x₀)
    (t : AcceptedAggrTree
      (ixvmSingleRunAggrSemantics V S Dep AxHolds EvalHolds LinkHolds
        DynamicLinkValid LinkedRecords hLinkSound shardCount shardResidual messagesAccFn hBatchSound)
      batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    Nonempty (AcceptedSingleRunWitness V b S) ∧
    t.childProofs ≠ [] ∧
    (∀ x y, S x → Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 := by
  obtain ⟨x₀, hx₀⟩ := hNonempty
  obtain ⟨hChk, hCl, _⟩ := _root_.Aggr.aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)
  have hC : ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
      (fun b x => ∃ w : AcceptedSingleRunWitness V b S, x ∈ w.typing.seeds)
      b (fun _ => False) (fun _ => False) (fun _ => False) x₀ :=
    hChk trivial x₀ hx₀
  obtain ⟨w, _⟩ := conditionalCheckedWithLinks_unconditional hC
  exact ⟨⟨w⟩, acceptedAggrTree_checkEnv_has_childProof t,
    fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges rfl t⟩

/-- **Sharded Leaf Extraction (`acceptedAggrTree_sharded_extract_witness`):**
From an accepted unconditional binding-discharged `CheckEnv` tree `t` (`validator ∈ {3, 5}`)
instantiated with `ixvmShardedAggrSemantics` covering a nonempty subject set `S`, extracts
directly from `t`:
1. a binding `b` with `ClassReach LiteralClassOf b mode.bindingOf` and an
   `AcceptedShardedWitness V b S` (`runB`, `shardRuns`, `entries`, `hPart`),
2. `t.childProofs ≠ []`,
3. `Dep`-closure of `S`, and
4. `t.dynamicLinkDischarges = 0`. -/
theorem acceptedAggrTree_sharded_extract_witness
    {V : IxVM.Refinement.View} {S : _root_.Address → Prop}
    {Dep : _root_.Address → _root_.Address → Prop}
    {AxHolds : _root_.Address → _root_.Address → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    {LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {LiteralClassOf : _root_.Address → _root_.Address → Prop}
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀}
    {hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a}
    {hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e}
    {hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l}
    {shardCount : Nat → Nat}
    {shardResidual : Nat → Nat → Ix.Cert.MultiStark.K}
    {messagesAccFn : Nat → Ix.Cert.MultiStark.K}
    {hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S' A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S' A Ax EvalA →
      ((mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) → ∀ x, S' x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun key x => ∃ (b : _root_.Address) (w : AcceptedShardedWitness V b S),
              ClassReach LiteralClassOf b key ∧ x ∈ ShardClaimEntry.allSeeds w.shards.entries)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S' x → Dep x y → S' y ∨ A y))}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    (hNonempty : ∃ x₀, S x₀)
    (t : AcceptedAggrTree
      (ixvmShardedAggrSemantics V S Dep AxHolds EvalHolds LinkHolds LiteralClassOf
        DynamicLinkValid LinkedRecords hLinkSound hClassAx hClassEval hClassLink
        shardCount shardResidual messagesAccFn hBatchSound)
      batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    (∃ (b : _root_.Address), Nonempty (AcceptedShardedWitness V b S) ∧
      ClassReach LiteralClassOf b mode.bindingOf) ∧
    t.childProofs ≠ [] ∧
    (∀ x y, S x → Dep x y → S y) ∧
    t.dynamicLinkDischarges = 0 := by
  have hUnl : mode.isLinked = false := by
    cases mode <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.isLinked] at hDis ⊢
  have hBindCond : mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) := by
    cases mode <;> simp [_root_.Aggr.ValidatorMode.isBindingDischarged, _root_.Aggr.ValidatorMode.bindingCond] at hDis ⊢
  obtain ⟨x₀, hx₀⟩ := hNonempty
  obtain ⟨hChk, hCl, _⟩ := _root_.Aggr.aggrDerivation19_invariant (acceptedAggrTree_refines_derivation19 t)
  have hC : ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
      (fun key x => ∃ (b : _root_.Address) (w : AcceptedShardedWitness V b S),
        ClassReach LiteralClassOf b key ∧ x ∈ ShardClaimEntry.allSeeds w.shards.entries)
      mode.bindingOf (fun _ => False) (fun _ => False) (fun _ => False) x₀ :=
    hChk hBindCond x₀ hx₀
  obtain ⟨b, w, hReach, _⟩ := conditionalCheckedWithLinks_unconditional hC
  exact ⟨⟨b, ⟨w⟩, hReach⟩, acceptedAggrTree_checkEnv_has_childProof t,
    fun x y hx hDep => (hCl x y hx hDep).elim id False.elim,
    acceptedAggrTree_unlinked_zero_dynamicLinkDischarges hUnl t⟩

/-- **`IxVM-A` Sharded Headline Theorem (`acceptedAggrTree_sharded_yields_kernel_model`):**
Given an accepted unconditional binding-discharged `CheckEnv` aggregation tree `t` (validator `3`
`.validated b` or literal-class validator `5` `.literalClass k`, with `A = ∅`, `Ax = ∅`,
`EvalA = ∅`, `Linked = ∅`) over `ixvmShardedAggrSemantics` covering a nonempty subject set `S`,
**extracts** the binding circuit run `w.binding.runB` and the closed conditional-shard partition
`w.shards.shardRuns` / `w.shards.entries` **directly from `t`** (via
`acceptedAggrTree_sharded_extract_witness`) and composes them via
`IxVM.Refinement.Endpoint.circuitShardedComposed` (`ConditionalShards.lean`) — yielding
observed `IxVM::verify_claim` calls carried in each ROM, `Dep`-closure of `S`,
`t.dynamicLinkDischarges = 0`, and (barring a BLAKE3 collision)
`Nonempty (Ix.Kernel.Model W (claimedEnv env))` + `SeedsNotFalse` + `SeedsInhabited` covering
every subject in `S`.

**Honest `D2` scope note:** Assumes `AcceptedCircuitRun` (trace-level `checkMemo` satisfaction)
inside `t`'s instantiated `ixvmShardedAggrSemantics` leaf witnesses rather than extracting
`shardRuns` from raw FRI/STARK proof bytes (`verifyBatchBytes = true`). -/
theorem acceptedAggrTree_sharded_yields_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    {V : IxVM.Refinement.View} {S : _root_.Address → Prop}
    {Dep : _root_.Address → _root_.Address → Prop}
    {AxHolds : _root_.Address → _root_.Address → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    {LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {LiteralClassOf : _root_.Address → _root_.Address → Prop}
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀}
    {hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a}
    {hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e}
    {hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l}
    {shardCount : Nat → Nat}
    {shardResidual : Nat → Nat → Ix.Cert.MultiStark.K}
    {messagesAccFn : Nat → Ix.Cert.MultiStark.K}
    {hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S' A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S' A Ax EvalA →
      ((mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) → ∀ x, S' x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun key x => ∃ (b : _root_.Address) (w : AcceptedShardedWitness V b S),
              ClassReach LiteralClassOf b key ∧ x ∈ ShardClaimEntry.allSeeds w.shards.entries)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S' x → Dep x y → S' y ∨ A y))}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} (hDis : mode.isBindingDischarged = true)
    (hNonempty : ∃ x₀, S x₀)
    (t : AcceptedAggrTree
      (ixvmShardedAggrSemantics V S Dep AxHolds EvalHolds LinkHolds LiteralClassOf
        DynamicLinkValid LinkedRecords hLinkSound hClassAx hClassEval hClassLink
        shardCount shardResidual messagesAccFn hBatchSound)
      batchClaim
      (.checkEnv mode S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    ∃ (b : _root_.Address) (w : AcceptedShardedWitness V b S)
      (callsB : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F))
      (shardCalls : List (List (Aiur.Generic.SourceSemantics.Call IxVM_A.F))),
      ClassReach LiteralClassOf b mode.bindingOf ∧
      (∃ vB hB, Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
          [IxVM.Refinement.digestValue w.binding.dB] [] vB hB callsB ∧
        Aiur.Generic.SourceSemantics.CallsInROM
          (w.binding.runB.compiled.traceROM w.binding.runB.rom) callsB) ∧
      List.Forall₂ (fun (run : Sigma AcceptedCircuitRun) calls =>
        ∃ v h, Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
            [IxVM.Refinement.digestValue run.1] [] v h calls ∧
          Aiur.Generic.SourceSemantics.CallsInROM (run.2.compiled.traceROM run.2.rom) calls)
        w.shards.shardRuns shardCalls ∧
      (∀ x y, S x → Dep x y → S y) ∧
      t.childProofs ≠ [] ∧
      t.dynamicLinkDischarges = 0 ∧
      (V.HashedCollision
          (ShardClaimEntry.allBytes w.shards.entries ++ w.binding.bytesB :: committedFootprint)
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
            SeedsNotFalse shardCalls.flatten tRole R (ShardClaimEntry.allSeeds w.shards.entries) ∧
            SeedsInhabited.{u} shardCalls.flatten tRole R (ShardClaimEntry.allSeeds w.shards.entries))
          callsB b) := by
  obtain ⟨⟨b, ⟨w⟩, hReach⟩, hChild, hCl, hZero⟩ :=
    acceptedAggrTree_sharded_extract_witness hDis hNonempty t
  obtain ⟨vB, hB, callsB, hObsB, hCarB, hShards⟩ :=
    circuitShardedComposed.{u} w.binding.runB.compiled w.binding.runB.physical
      w.binding.runB.certified w.binding.runB.bits w.binding.runB.plan w.binding.runB.activated
      w.binding.runB.valid w.binding.runB.small w.binding.dB w.binding.runB.signed
      w.binding.runB.rooted w.binding.runB.outside w.binding.runB.bound w.binding.runB.checked
      w.binding.runB.arguments w.binding.runB.decoded
  obtain ⟨shardCalls, hCarShards, hSpec⟩ := hShards w.shards.shardRuns w.shards.hSumRom
  refine ⟨b, w, callsB, shardCalls, hReach, ⟨vB, hB, hObsB, hCarB⟩, hCarShards,
    hCl, hChild, hZero, ?_⟩
  have hMod := shardedModelConclusion_of_shardedComposedSpec hSpec w.binding.hdeB w.binding.hdB
    w.shards.hPart
  rcases shardedKernelModel_of_shardedModelConclusion hMod with hCol | hOk
  · exact Or.inl hCol
  · refine Or.inr (ComposedWith.imp (fun tRole R envT ⟨⟨E₀, env, hE₀, hSub, hCov, hM⟩, hNF, hInh⟩ => ?_) hOk)
    exact ⟨⟨E₀, env, hE₀, hSub, fun s hs => hCov s ((w.shards.hS s).mp hs), hM W⟩, hNF W, hInh⟩

/-- **Single-Run `IxVM-A` `circuitComposed` Theorem (`acceptedAggrTree_singleRun_yields_kernel_model`):**
Given an accepted unconditional `CheckEnv` aggregation tree `t` (validator `3`, `.validated b`,
`A = ∅`, `Ax = ∅`, `EvalA = ∅`, `Linked = ∅`) instantiated with `ixvmSingleRunAggrSemantics`
covering a nonempty subject set `S`, **extracts** both `w.binding.runB` and `w.typing.runA`
(together with `bytesB`, `bytesA`, `seeds`) **directly from `t`** via
`acceptedAggrTree_singleRun_extract_witness` and composes them via
`IxVM.Refinement.Endpoint.circuitComposed` to yield observed `IxVM::verify_claim` calls carried
in each ROM, `Dep`-closure of `S`, `t.dynamicLinkDischarges = 0`, and (barring a BLAKE3
collision) `Nonempty (Ix.Kernel.Model W (claimedEnv env))` + `SeedsNotFalse` + `SeedsInhabited`. -/
theorem acceptedAggrTree_singleRun_yields_kernel_model (W : Type u) [Ix.Kernel.SetTheory W]
    {V : IxVM.Refinement.View} {b : _root_.Address} {S : _root_.Address → Prop}
    {Dep : _root_.Address → _root_.Address → Prop}
    {AxHolds : _root_.Address → _root_.Address → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    {LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀}
    {shardCount : Nat → Nat}
    {shardResidual : Nat → Nat → Ix.Cert.MultiStark.K}
    {messagesAccFn : Nat → Ix.Cert.MultiStark.K}
    {hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S' A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S' A Ax EvalA →
      ((mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) → ∀ x, S' x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun b x => ∃ w : AcceptedSingleRunWitness V b S, x ∈ w.typing.seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S' x → Dep x y → S' y ∨ A y))}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hNonempty : ∃ x₀, S x₀)
    (t : AcceptedAggrTree
      (ixvmSingleRunAggrSemantics V S Dep AxHolds EvalHolds LinkHolds
        DynamicLinkValid LinkedRecords hLinkSound shardCount shardResidual messagesAccFn hBatchSound)
      batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False))) :
    ∃ (w : AcceptedSingleRunWitness V b S)
      (callsB callsA : List (Aiur.Generic.SourceSemantics.Call IxVM_A.F)),
      (∃ vB hB, Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
          [IxVM.Refinement.digestValue w.binding.dB] [] vB hB callsB ∧
        Aiur.Generic.SourceSemantics.CallsInROM
          (w.binding.runB.compiled.traceROM w.binding.runB.rom) callsB) ∧
      (∃ vA hA, Aiur.Generic.SourceSemantics.ObsFn IxVM_A.source.world IxVM.Refinement.verifyClaim
          [IxVM.Refinement.digestValue w.typing.dA] [] vA hA callsA ∧
        Aiur.Generic.SourceSemantics.CallsInROM
          (w.typing.runA.compiled.traceROM w.typing.runA.rom) callsA) ∧
      (∀ x y, S x → Dep x y → S y) ∧
      t.childProofs ≠ [] ∧
      t.dynamicLinkDischarges = 0 ∧
      (V.HashedCollision (w.typing.bytesA :: w.binding.bytesB :: committedFootprint) (callsA ++ callsB) ∨
        ComposedWith.{u}
          (fun tRole R envT =>
            (∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
              LoadedBy callsA E₀ ∧
              (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
              (∀ s, S s → ∀ s', SeedConstant E₀ s s' →
                ∃ ci, env.find? (keyOf tRole s') = some ci ∧
                  (PinnedBasis ci ∨ KeptIn tRole (storeOver E₀ R) (blobOver E₀ R) s' ci)) ∧
              Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
            SeedsNotFalse callsA tRole R w.typing.seeds ∧
            SeedsInhabited.{u} callsA tRole R w.typing.seeds)
          callsB b) := by
  obtain ⟨⟨w⟩, hChild, hCl, hZero⟩ := acceptedAggrTree_singleRun_extract_witness hNonempty t
  obtain ⟨vB, hB, callsB, hObsB, hCarB, hA⟩ :=
    circuitComposed.{u} w.binding.runB.compiled w.binding.runB.physical w.binding.runB.certified
      w.binding.runB.bits w.binding.runB.plan w.binding.runB.activated w.binding.runB.valid
      w.binding.runB.small w.binding.dB w.binding.runB.signed w.binding.runB.rooted
      w.binding.runB.outside w.binding.runB.bound w.binding.runB.checked w.binding.runB.arguments
      w.binding.runB.decoded
  obtain ⟨vA, hA', callsA, hObsA, hCarA, hComp⟩ :=
    hA w.typing.runA.compiled w.typing.runA.physical w.typing.runA.certified w.typing.runA.bits
      w.typing.runA.plan w.typing.runA.activated w.typing.runA.valid w.typing.runA.small
      w.typing.dA w.typing.runA.signed w.typing.runA.rooted w.typing.runA.outside
      w.typing.runA.bound w.typing.runA.checked w.typing.runA.arguments w.typing.runA.decoded
  refine ⟨w, callsB, callsA, ⟨vB, hB, hObsB, hCarB⟩, ⟨vA, hA', hObsA, hCarA⟩,
    hCl, hChild, hZero, ?_⟩
  rcases hComp.apply w.binding.hdeB w.binding.hdB w.typing.hdeA w.typing.hdA w.typing.hsc
      w.typing.hctx w.typing.hba w.typing.hseeds with hCol | hOk
  · exact Or.inl hCol
  · refine Or.inr (ComposedWith.imp (fun tRole R envT hread => ?_) hOk)
    have hread' := hread
    obtain ⟨E₀, env, hloadE, _, hsub, _, hcov, hmod⟩ := hread'
    exact ⟨⟨E₀, env, hloadE, hsub, fun s hs => hcov s ((w.typing.hS s).mp hs), hmod W⟩,
      ConsistentReadOver.seeds_not_false W hread,
      ConsistentReadOver.seeds_inhabited hread⟩

/-! ## Constructive Non-Vacuity Witnesses (Shapes `13–14` Binding Discharge Composition) -/

/-- Constructively builds a genuine two-leaf Shape `13–14` (`.dischargeBinding`) `AcceptedAggrTree`
over `ixvmSingleRunAggrSemantics` from separate binding (`wb`, `vpB`) and typing (`wt`, `vpC`)
witnesses, demonstrating non-vacuity of `acceptedAggrTree_singleRun_yields_kernel_model` with
`runB` carried in `.bindingLeaf` and `runA` carried in `.leaf`. -/
def acceptedAggrTree_singleRun_of_dischargeBinding
    {V : IxVM.Refinement.View} {b : _root_.Address} {S : _root_.Address → Prop}
    {Dep : _root_.Address → _root_.Address → Prop}
    {AxHolds : _root_.Address → _root_.Address → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    {LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀}
    {shardCount : Nat → Nat}
    {shardResidual : Nat → Nat → Ix.Cert.MultiStark.K}
    {messagesAccFn : Nat → Ix.Cert.MultiStark.K}
    {hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S' A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S' A Ax EvalA →
      ((mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) → ∀ x, S' x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun b x => ∃ w : AcceptedSingleRunWitness V b S, x ∈ w.typing.seeds)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S' x → Dep x y → S' y ∨ A y))}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (vpC vpB : VerifiedChildProof)
    (wb : AcceptedBindingWitness b)
    (wt : AcceptedSingleRunTypingWitness V b S)
    (hClosed : ∀ x y, S x → Dep x y → S y) :
    AcceptedAggrTree
      (ixvmSingleRunAggrSemantics V S Dep AxHolds EvalHolds LinkHolds
        DynamicLinkValid LinkedRecords hLinkSound shardCount shardResidual messagesAccFn hBatchSound)
      batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) :=
  .dischargeBinding false vpC vpB
    (.leaf vpC
      { unlinked := rfl
        disjoint := fun _ _ hF => hF
        checked_under_cond := fun ⟨wb'⟩ x hx _ _ _ => ⟨⟨wb', wt⟩, (wt.hS x).mp hx⟩
        closed := fun x y hx hDep => Or.inl (hClosed x y hx hDep) })
    (.bindingLeaf vpB ⟨wb⟩)

/-- Constructively builds a genuine two-leaf Shape `13–14` (`.dischargeBinding`) `AcceptedAggrTree`
over `ixvmShardedAggrSemantics` from separate binding (`wb`, `vpB`) and sharded partition
(`ws`, `vpC`) witnesses, demonstrating non-vacuity of `acceptedAggrTree_sharded_yields_kernel_model`. -/
def acceptedAggrTree_sharded_of_dischargeBinding
    {V : IxVM.Refinement.View} {b : _root_.Address} {S : _root_.Address → Prop}
    {Dep : _root_.Address → _root_.Address → Prop}
    {AxHolds : _root_.Address → _root_.Address → Prop}
    {EvalHolds : _root_.Address → Ix.DynamicLink.EvalAssumption → Prop}
    {LinkHolds : _root_.Address → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {LiteralClassOf : _root_.Address → _root_.Address → Prop}
    {DynamicLinkValid : Ix.DynamicLink.DynamicLinkStatement → Prop}
    {LinkedRecords : Ix.DynamicLink.DynamicLinkStatement → _root_.Address →
      Ix.DynamicLink.EvalAssumption → Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {hLinkSound : ∀ {stmt b e₀ entry},
      DynamicLinkValid stmt → LinkedRecords stmt b e₀ entry → LinkHolds b entry → EvalHolds b e₀}
    {hClassAx : ∀ {b k a}, LiteralClassOf b k → AxHolds k a → AxHolds b a}
    {hClassEval : ∀ {b k e}, LiteralClassOf b k → EvalHolds k e → EvalHolds b e}
    {hClassLink : ∀ {b k l}, LiteralClassOf b k → LinkHolds k l → LinkHolds b l}
    {shardCount : Nat → Nat}
    {shardResidual : Nat → Nat → Ix.Cert.MultiStark.K}
    {messagesAccFn : Nat → Ix.Cert.MultiStark.K}
    {hBatchSound : ∀ (batchId : Nat) (mode : _root_.Aggr.ValidatorMode _root_.Address)
      (S' A Ax : _root_.Address → Prop) (EvalA : Ix.DynamicLink.EvalAssumption → Prop),
      Ix.Cert.Aggr.kResidualMonoid.add (messagesAccFn batchId)
        (_root_.Aggr.rangeSum Ix.Cert.Aggr.kResidualMonoid (shardResidual batchId) 0 (shardCount batchId)) =
        Ix.Cert.Aggr.kResidualMonoid.zero →
      (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
        (_root_.Address → Prop) → (_root_.Address → Prop) →
        (Ix.DynamicLink.EvalAssumption → Prop) → Prop) →
      batchClaim batchId mode S' A Ax EvalA →
      ((mode.bindingCond (fun b => Nonempty (AcceptedBindingWitness b)) → ∀ x, S' x →
          ConditionalCheckedWithLinks AxHolds EvalHolds LinkHolds
            (fun key x => ∃ (b : _root_.Address) (w : AcceptedShardedWitness V b S),
              ClassReach LiteralClassOf b key ∧ x ∈ ShardClaimEntry.allSeeds w.shards.entries)
            mode.bindingOf Ax EvalA (fun _ => False) x) ∧
        (∀ x y, S' x → Dep x y → S' y ∨ A y))}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (vpC vpB : VerifiedChildProof)
    (wb : AcceptedBindingWitness b)
    (ws : AcceptedShardedRunsWitness V b S)
    (hClosed : ∀ x y, S x → Dep x y → S y) :
    AcceptedAggrTree
      (ixvmShardedAggrSemantics V S Dep AxHolds EvalHolds LinkHolds LiteralClassOf
        DynamicLinkValid LinkedRecords hLinkSound hClassAx hClassEval hClassLink
        shardCount shardResidual messagesAccFn hBatchSound)
      batchClaim
      (.checkEnv (.validated b) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) :=
  .dischargeBinding false vpC vpB
    (.leaf vpC
      { unlinked := rfl
        disjoint := fun _ _ hF => hF
        checked_under_cond := fun ⟨wb'⟩ x hx _ _ _ =>
          ⟨b, ⟨wb', ws⟩, .refl b, (ws.hS x).mp hx⟩
        closed := fun x y hx hDep => Or.inl (hClosed x y hx hDep) })
    (.bindingLeaf vpB ⟨wb⟩)

section AxiomFences

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedCircuitRun_of_loweredSystem_unsegmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedCircuitRun_of_loweredSystem_unsegmented

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedCircuitRun_of_loweredSystem_segmented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedCircuitRun_of_loweredSystem_segmented

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.ixvmSingleRunAggrSemantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.ixvmSingleRunAggrSemantics

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.ixvmShardedAggrSemantics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.ixvmShardedAggrSemantics

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_extract_binding_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_extract_binding_witness

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_extract_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_extract_witness

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_sharded_extract_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_sharded_extract_witness

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_sharded_yields_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_sharded_yields_kernel_model

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_yields_kernel_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_yields_kernel_model

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_of_dischargeBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_singleRun_of_dischargeBinding

/-- info: 'Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_sharded_of_dischargeBinding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Ix.Cert.Aggr.IxVMAAggregateSpec.acceptedAggrTree_sharded_of_dischargeBinding

end AxiomFences

end Ix.Cert.Aggr.IxVMAAggregateSpec
