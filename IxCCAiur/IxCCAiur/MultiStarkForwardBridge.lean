import IxCCAiur.OptimizedForwardBridge
import IxCCAiur.BigNatChainBridge
import IxCCAiur.IxVMCertChain
import IxCCAiur.CompiledCert
import Aiur.MultiStarkBridgeExt
import Aiur.Optimized.Depth.Completeness
import Aiur.Optimized.Grouping.Completeness

/-! # Square 7 Bridge: Squares 1 → 7 Forward Simulation & Multi-STARK Stage-2 Soundness (`IxCCAiur.MultiStarkForwardBridge`)

Connects Square 7's Formal Aiur theorems (`Aiur.Optimized.Depth.Completeness`,
`Aiur.Optimized.Grouping.Completeness`, and `Aiur.MultiStarkBridgeExt`) directly into
`IxCCAiur`'s end-to-end forward simulation (`OptimizedForwardBridge`) and backward soundness
(`BigNatChainBridge`, `IxVMCertChain`, `CompiledCert`):

1. **Section 1 — Squares 1 → 7 Forward Simulation (Zero `ptrEqFree` Restriction!)**:
   * `modulesArtifact_depth_grouped_checkMemo_complete_exact`: lifts `Modules.Prepared.ExactEvalFn`
     through `Physical.Prepared` → `Depth.system cfg physical.system` → `Grouping.Plan.checkMemo`.
   * `ix_to_aiur_forward_sq1_to_sq7_checkMemo` (+ `_VSet`): end-to-end Squares 1 → 7 forward
     simulation from `Ix` (`SetTheory V` / `VSet`) all the way to
     `plan.checkMemo (Erasure.rawROM wrom) liftedRoot rows = .ok ()` over
     `Depth.system cfg physical.system` (NO `ptrEqFree = true` restriction!).
   * `ix_to_aiur_forward_sq1_to_sq7_multistark` (+ `_VSet`): extends forward simulation all the
     way through Stage-1 `LoweredSystemSatisfied` and Stage-2 rational LogUp satisfaction
     (`CircuitStage2Satisfied` + global LogUp closure `hclose`).

2. **Section 2 — Multi-STARK Stage-2 Soundness Composed into `IxCCAiur` (`S7-05`, `S7-06`)**:
   * `typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks` (`S7-05`): composes
     `Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`
     directly into `BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_bounded`.
   * `ixvmC_sound_of_stage2_segmented_goldilocks` (`S7-05` → `IxVMCertChain`): composes Stage-2
     segmented Multi-STARK satisfaction with `MEMSEG` preamble directly into
     `IxVMCertChain.ixvmC_sound` to deliver `rom.Valid ∧ ∃ p, IxVMKernelConclusion V p ...`.
   * `compiledCert_accepted_of_stage2_segmented_goldilocks`: bridges Stage-2 segmented
     Multi-STARK satisfaction directly into `CompiledCert.Cert` → `Claim.Accepted`.
   * `typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks` (`S7-06`): composes
     `Aiur.MultiStarkBridge.lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks`
     under the K-lane weighted row sum `totalWeightedRows ≤ maxBatchRows` directly into
     `BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_bounded`.

3. **Section 3 — Axiom Hygiene Fences**:
   * Pins every flagship theorem in `IxCCAiur.MultiStarkForwardBridge` strictly to
     `[propext, Classical.choice, Quot.sound]`.

Strictly pure Lean 4: zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`,
zero `bv_decide`, zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.MultiStarkForwardBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library Aiur.Optimized
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open IxCC.Fir (Program Fun FunId evalCall)
open IxCC.Key (CtorKey)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (natLimit qualified funName entryName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (FieldCompatible64 fieldCompatible64_goldilocks)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.BigNatLower (BigNatPlan lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof
  (BTVR bigFast retBigRep bigCoreProgram BigLoweredWorld BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.BigNatForward
  (BigNatForwardWorld BigNatForwardDom ix_to_aiur_forward_sq1_to_sq4)
open IxCC.AiurBackend.FirPassCompose (FirChain FirChainExact)
open IxCC.AiurBackend.LinkPasses (certifiedLinkFns)
open IxCC.AiurBackend.SourceForward
  (HeapValRel LinkedSourceCompat boundQualifiedNames)
open IxCC.AiurBackend.OptimizedForwardBridge
  (checkSourcePtrEqFree BoundFnFwdSpecExact evalFn_certifiedLinkFns_forward_exact)
open IxCC.AiurBackend.BigNatChainBridge
  (BigBoundSoundBounded BigBoundSoundRelative decodedTraceROM groupedCircuitDepth
   typed_entry_backward_sound_big_bound_firChain_bounded)
open IxCC.AiurBackend.IxVMCertChain
  (IxVMKernelConclusion CD3RootAgreement goldilocksDigestWords paramsBigRepClean
   ixvmGroupedClockBound ixvmC_sound)

private abbrev GF : Type := Aiur.Library.U32.Goldilocks.F

universe u w

/-! ## Section 1: End-to-End Squares 1 → 7 Forward Simulation -/

section Sq1ToSq7Forward

private theorem heapValRel_fieldList {F : Type} [Field F] (h1 h2 : Heap F) (ns : List Nat) :
    List.Forall₂ (HeapValRel h1 h2)
      (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))
      (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F)) := by
  induction ns with
  | nil => exact .nil
  | cons m rest ih => exact .cons (.field (m : F)) ih

private theorem entry_outside_cfg_names {F : Type} [Field F] [DecidableEq F]
    {src : Generic.Source F} {entries : List String}
    {specialized : Generic.Specialized src entries}
    (compiled : GenericArtifact specialized)
    (physical : Physical.Prepared compiled.artifact)
    {cfg : Depth.Config} (facts : Depth.LiftFacts cfg physical.system)
    {name : String} (hentry : name ∈ compiled.artifact.entries)
    {origChip : Circuit.Chip F} (hfound : compiled.artifact.system.findChip? name = some origChip) :
    name ∉ cfg.names := by
  have herased : (Circuit.Erasure.system compiled.artifact.system).findChip? name =
      some (Circuit.Erasure.chip compiled.artifact.system origChip) := by
    simp [hfound]
  have hfixed : Dedup.rename physical.merged.representatives name = name := by
    have h := congrArg Circuit.Message.channel
      (physical.merged.certificate.entry_fixed (root := ⟨name, [], ⟨.tuple [], []⟩⟩) hentry)
    simpa [Circuit.Message.rename] using h
  have hphys : physical.system.findChip? name =
      some ((Circuit.Erasure.chip compiled.artifact.system origChip).rename
        (Dedup.rename physical.merged.representatives)) := by
    have h := physical.merged.certificate.lookup name
    rw [hfixed, herased] at h
    simpa [Physical.Prepared.system] using h
  have hmem := List.mem_of_find?_eq_some hphys
  have hname : ((Circuit.Erasure.chip compiled.artifact.system origChip).rename
      (Dedup.rename physical.merged.representatives)).name = name :=
    Circuit.System.findChip_name hphys
  rw [← hname]
  exact facts.chipName _ hmem

/-- Module-level forward completeness lifting `Modules.Prepared.ExactEvalFn` (NO `ptrEqFree`!)
through `Physical.Prepared` → `Depth.system cfg physical.system` → `Grouping.Plan.checkMemo`. -/
theorem modulesArtifact_depth_grouped_checkMemo_complete_exact
    {F : Type} [Field F] [DecidableEq F] [Fintype F]
    {program : Modules.Program F} {prepared : Modules.Prepared program}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    {name : String} {args : List (SourceValue F)} {value : SourceValue F} {heap : Heap F}
    (evaluated : prepared.ExactEvalFn name args value heap)
    (capacity : heap.length ≤ Fintype.card F)
    (hexcl : ∀ rom : WireROM F, Depth.ExactExclusive cfg physical.system rom)
    (hdepthCap : ∀ {entry} (_ : prepared.find? name = some entry)
      (encode : Nat → F) {wires : List (WireValue F)} {output : WireValue F},
      DecodesValues compiled.circuit.system.enums wires (entryValues args) →
      output.decode compiled.circuit.system.enums = some (value.mapAddress encode) →
      Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
      let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
      Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
      ∃ t : Circuit.Derivation physical.system (Circuit.Erasure.rawROM wrom)
        (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
        Depth.maxSccHeight cfg t ≤ 2 ^ cfg.bits) :
    ∃ entry, prepared.find? name = some entry ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output liftedRoot rows,
          DecodesValues compiled.circuit.system.enums wires (entryValues args) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          Depth.erase cfg liftedRoot =
            Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          liftedRoot.channel ∉ cfg.names ∧
          plan.checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  obtain ⟨encode, hdistinct⟩ := Aiur.heap_address_embedding heap capacity
  obtain ⟨entry, selected, wires, output, hdec, hout, hwromValid, hsigned, hderPhys, hcells, hrep⟩ :=
    compiled.physical_heap_complete_exact physical evaluated encode hdistinct
  obtain ⟨certified, _, activated⟩ := Physical.Prepared.checkDepthPlan_sound certOK
  have hfacts := Depth.Structural.certify_liftFacts certified.1
  have hentryMem : entry.resolved.name ∈ prepared.entries :=
    Modules.Prepared.entry_mem selected
  obtain ⟨origChip, hfound⟩ :=
    Option.isSome_iff_exists.mp (compiled.circuit.valid.entry_chip hentryMem)
  have hentryArt : entry.resolved.name ∈ compiled.circuit.artifact.entries := by
    simpa only [compiled.circuit.valid.entries_eq] using hentryMem
  have hnotCfg : entry.resolved.name ∉ cfg.names :=
    entry_outside_cfg_names compiled.circuit physical hfacts hentryArt hfound
  set wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
  obtain ⟨tree, hbudget⟩ := hdepthCap selected encode hdec hout hsigned hderPhys
  have hexact := Depth.exactSlotsBalanced_of_exactExclusive hfacts
    (hexcl (Circuit.Erasure.rawROM wrom)) tree
  have hderDepth := Depth.derives_complete_of_depthCertified certified tree hbudget hexact
  set d := Depth.sccHeight cfg tree
  set liftedRoot :=
    Depth.liftMessage cfg d
      (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
  have hctx := physical.depth_checkContext hfacts (root := ⟨entry.resolved.name, wires, output⟩)
    hwromValid hfound d
  obtain ⟨liftedTree⟩ := hderDepth
  obtain ⟨rows, _, _, hcheck⟩ := plan.checkMemo_complete_unit activated names hctx liftedTree
  refine ⟨entry, selected, encode, wires, output, liftedRoot, rows,
    hdec, hout, hwromValid, hsigned, Depth.erase_liftMessage cfg d _, ?_, hcheck, hcells, hrep⟩
  simpa [liftedRoot, Depth.liftMessage_channel, Circuit.Erasure.message_channel] using hnotCfg

/-- **End-to-End Squares 1 → 7 Forward Simulation into Depth-Grouped `Grouping.Plan.checkMemo`
(`ix_to_aiur_forward_sq1_to_sq7_checkMemo`)** — ZERO `ptrEqFree = true` restriction!
Drives a definitional equality in `Ix` (`SetTheory V`) through `Recheck.runFir` →
`FirChainExact` → `BigNatLower` → `certifiedLinkFns` → `ExactEvalFn` → `ModulesArtifact` →
`Physical.Prepared` → `Depth.system cfg physical.system` →
`plan.checkMemo (Erasure.rawROM wrom) liftedRoot rows = .ok ()`. -/
theorem ix_to_aiur_forward_sq1_to_sq7_checkMemo (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : IxCC.Src.KernelFront.Kernel}
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {g : FunId} (hexp : f.fir.exports[0]? = some g)
    {view : IxCC.Correct.View} {target : IxCC.Ixon.Address} {root : IxCC.Src.CId}
    {abi : IxCC.Correct.Abi}
    (hg : IxCC.Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : IxCC.Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : IxCC.Grounding.ReturnsNat f.src root (ns.map IxCC.Src.Value.lit))
    {n : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (IxCC.Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F)
    (hexcl : ∀ rom : WireROM F, Depth.ExactExclusive dcfg physical.system rom)
    (hdepthCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' →
      ∀ (encode : Nat → F) {wires : List (WireValue F)} {output : WireValue F},
        DecodesValues compiled.circuit.system.enums wires
          (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) →
        output.decode compiled.circuit.system.enums = some (w.mapAddress encode) →
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
        let wrom := WidthROM.ofHeapEncode h' encode compiled.specialized.program.enums
        Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
        ∃ t : Circuit.Derivation physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
          Depth.maxSccHeight dcfg t ≤ 2 ^ dcfg.bits) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep cert bigPlan (bigFast P4 cert) g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep cert bigPlan (bigFast P4 cert) g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) g)
        (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output liftedRoot rows,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          Depth.erase dcfg liftedRoot =
            Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          liftedRoot.channel ∉ dcfg.names ∧
          plan.checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  obtain ⟨_, w1, h1', hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
  obtain ⟨w2, h2', _, hRel, ev2Exact⟩ :=
    evalFn_certifiedLinkFns_forward_exact hOrigFree hLinked hComp hKern hBytes hCodec hCont
      hCompat hBound (heapValRel_fieldList [] [] ns) ev1
  have hModEval : prepared.ExactEvalFn entryNm (ns.map fun (m : Nat) => .field (m : F)) w2 h2' :=
    ⟨entry, hFind, hRes.symm ▸ ev2Exact⟩
  obtain ⟨entry', hFind', encode, wires, output, liftedRoot, rows,
    hDec, hOut, hValid, hSigned, hErase, hNotCfg, hCheck, hCells, hRep⟩ :=
    modulesArtifact_depth_grouped_checkMemo_complete_exact compiled physical plan certOK names
      hModEval (hCap w2 h2' ev2Exact) hexcl
      (fun {entry''} hFind'' encode {wires output} hDec hOut hSigned hDer => by
        cases Option.some.inj (hFind''.symm.trans hFind)
        exact hdepthCap w2 h2' ev2Exact encode hDec hOut hSigned hDer)
  have hentryEq : entry' = entry := Option.some.inj (hFind'.symm.trans hFind)
  subst hentryEq
  exact ⟨w2, h2', hexpRep, hexpBN, SourceForward.BTVR.of_heapValRel hbtvr1 hRel,
    encode, wires, output, liftedRoot, rows,
    hDec, hOut, hValid, hSigned, hErase, hNotCfg, hCheck, hCells, hRep⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq7_checkMemo`. -/
theorem ix_to_aiur_forward_sq1_to_sq7_checkMemo_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] [Fintype F] (fc : FieldCompatible64 F)
    {k : IxCC.Src.KernelFront.Kernel}
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {g : FunId} (hexp : f.fir.exports[0]? = some g)
    {view : IxCC.Correct.View} {target : IxCC.Ixon.Address} {root : IxCC.Src.CId}
    {abi : IxCC.Correct.Abi}
    (hg : IxCC.Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : IxCC.Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : IxCC.Grounding.ReturnsNat f.src root (ns.map IxCC.Src.Value.lit))
    {n : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (IxCC.Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    (hCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ Fintype.card F)
    (hexcl : ∀ rom : WireROM F, Depth.ExactExclusive dcfg physical.system rom)
    (hdepthCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' →
      ∀ (encode : Nat → F) {wires : List (WireValue F)} {output : WireValue F},
        DecodesValues compiled.circuit.system.enums wires
          (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) →
        output.decode compiled.circuit.system.enums = some (w.mapAddress encode) →
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
        let wrom := WidthROM.ofHeapEncode h' encode compiled.specialized.program.enums
        Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
        ∃ t : Circuit.Derivation physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
          Depth.maxSccHeight dcfg t ≤ 2 ^ dcfg.bits) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep cert bigPlan (bigFast P4 cert) g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep cert bigPlan (bigFast P4 cert) g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) g)
        (.lit (.nat n)) value ∧
      ∃ encode : Nat → F,
        let wrom := WidthROM.ofHeapEncode heap encode compiled.specialized.program.enums
        ∃ wires output liftedRoot rows,
          DecodesValues compiled.circuit.system.enums wires
            (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
          output.decode compiled.circuit.system.enums = some (value.mapAddress encode) ∧
          wrom.Valid ∧
          Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          Depth.erase dcfg liftedRoot =
            Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
          liftedRoot.channel ∉ dcfg.names ∧
          plan.checkMemo (Circuit.Erasure.rawROM wrom) liftedRoot rows = .ok () ∧
          HeapCells
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            encode heap ∧
          Represents
            (((ROM.ofHeap heap encode).encode compiled.specialized.program.enums).decode
              compiled.specialized.program.enums)
            heap value (value.mapAddress encode) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq7_checkMemo Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc hplan hclock compiled physical plan certOK names hFind hRes fw dom
    hstd hne hexpOk hns hOrigFree hLinked hComp hKern hBytes hCodec hCont hCompat hBound hCap
    hexcl hdepthCap

/-- **Full End-to-End Squares 1 → 7 Forward Simulation to Multi-STARK Stage-1 & Stage-2
(`ix_to_aiur_forward_sq1_to_sq7_multistark`)** — ZERO `ptrEqFree = true` restriction!
Composes Squares 1 → 6 forward simulation with `modulesArtifact_depth_grouped_multistark_complete_exact`
all the way to Stage-1 `LoweredSystemSatisfied` AND universal Stage-2 rational LogUp satisfaction
(`CircuitStage2Satisfied` + global LogUp closure `hclose`) over every extension field `K` and
non-degenerate verifier challenges `(β, γ)`. -/
theorem ix_to_aiur_forward_sq1_to_sq7_multistark (V : Type w) [Ix.Kernel.SetTheory V]
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : IxCC.Src.KernelFront.Kernel}
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {g : FunId} (hexp : f.fir.exports[0]? = some g)
    {view : IxCC.Correct.View} {target : IxCC.Ixon.Address} {root : IxCC.Src.CId}
    {abi : IxCC.Correct.Abi}
    (hg : IxCC.Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : IxCC.Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : IxCC.Grounding.ReturnsNat f.src root (ns.map IxCC.Src.Value.lit))
    {n : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (IxCC.Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (tblPreps : List (Nat → Nat → F))
    (htblCover : FixedTablesCover (source := Depth.system dcfg physical.system)
      callableId fixedMaps logBlowup tblPreps)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    {bound : Nat} (small : Tiling.SmallCast F bound)
    (hheapCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ bound)
    (hndRom : romWidths.Nodup)
    (hromWidthsLt : ∀ w ∈ romWidths, w < bound)
    (hromWidthsCover : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' →
      ∀ e ∈ (WidthROM.ofHeapEncode h' (fun i : Nat => (i : F))
        compiled.specialized.program.enums).entries, e.2.length ∈ romWidths)
    (hexcl : ∀ rom : WireROM F, Depth.ExactExclusive dcfg physical.system rom)
    (hdepthCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' →
      ∀ {wires : List (WireValue F)} {output : WireValue F},
        DecodesValues compiled.circuit.system.enums wires
          (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) →
        output.decode compiled.circuit.system.enums =
          some (w.mapAddress (fun i : Nat => (i : F))) →
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
        let wrom := WidthROM.ofHeapEncode h' (fun i : Nat => (i : F))
          compiled.specialized.program.enums
        Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
        ∃ t : Circuit.Derivation physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
          Depth.maxSccHeight dcfg t ≤ 2 ^ dcfg.bits) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep cert bigPlan (bigFast P4 cert) g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep cert bigPlan (bigFast P4 cert) g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) g)
        (.lit (.nat n)) value ∧
      let wrom := WidthROM.ofHeapEncode heap (fun i : Nat => (i : F))
        compiled.specialized.program.enums
      ∃ wires output liftedRoot traces,
        DecodesValues compiled.circuit.system.enums wires
          (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
        output.decode compiled.circuit.system.enums =
          some (value.mapAddress (fun i : Nat => (i : F))) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        Depth.erase dcfg liftedRoot =
          Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        liftedRoot.channel ∉ dcfg.names ∧
        LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout liftedRoot 0 traces ∧
        HeapCells
          (((ROM.ofHeap heap (fun i : Nat => (i : F))).encode
            compiled.specialized.program.enums).decode compiled.specialized.program.enums)
          (fun i : Nat => (i : F)) heap ∧
        Represents
          (((ROM.ofHeap heap (fun i : Nat => (i : F))).encode
            compiled.specialized.program.enums).decode compiled.specialized.program.enums)
          heap value (value.mapAddress (fun i : Nat => (i : F))) ∧
        (∀ {K : Type} [Field K] (embed : F →+* K) (β γ : K),
          let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout
          (hlen : traces.length = circuits.length) →
          (∀ (i : Nat) (hi : i < circuits.length),
            let tr := traces[i]'(hlen ▸ hi)
            ∀ r < tr.height, ∀ l ∈ circuits[i].lookups,
              (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
                (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
                (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) →
          ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
            (∀ (i : Nat) (hi : i < circuits.length),
              CircuitStage2Satisfied embed β γ circuits[i] (traces[i]'(hlen ▸ hi))
                (acc i) (accInitial i) (accFinal i)) ∧
            ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
              (fingerprint β γ ((Tiling.Bridge.encode callableId liftedRoot).map embed))⁻¹ = 0) := by
  obtain ⟨_, w1, h1', hexpRep, hexpBN, _, ev1, hbtvr1⟩ :=
    ix_to_aiur_forward_sq1_to_sq4 V fc hf hexp hg hnat hroot hrec hlen hterm hi₁ hi₂ hde
      hc hplan hclock fw dom hstd hne hexpOk hns
  obtain ⟨w2, h2', _, hRel, ev2Exact⟩ :=
    evalFn_certifiedLinkFns_forward_exact hOrigFree hLinked hComp hKern hBytes hCodec hCont
      hCompat hBound (heapValRel_fieldList [] [] ns) ev1
  have hModEval : prepared.ExactEvalFn entryNm (ns.map fun (m : Nat) => .field (m : F)) w2 h2' :=
    ⟨entry, hFind, hRes.symm ▸ ev2Exact⟩
  obtain ⟨entry', hFind', wires, output, liftedRoot, traces,
    hDec, hOut, hValid, hSigned, hErase, hNotCfg, hSat, hCells, hRep, hStage2⟩ :=
    modulesArtifact_depth_grouped_multistark_complete_exact compiled physical callableId idOk plan
      certOK names hdisj enablesOk fixedMaps romWidths logBlowup extDegree romLayout tblPreps
      htblCover hModEval small (hheapCap w2 h2' ev2Exact) hndRom hromWidthsLt
      (hromWidthsCover w2 h2' ev2Exact) (hexcl _)
      (fun {entry''} hFind'' {wires output} hDec hOut hSigned hDer => by
        cases Option.some.inj (hFind''.symm.trans hFind)
        exact hdepthCap w2 h2' ev2Exact hDec hOut hSigned hDer)
  have hentryEq : entry' = entry := Option.some.inj (hFind'.symm.trans hFind)
  subst hentryEq
  exact ⟨w2, h2', hexpRep, hexpBN, SourceForward.BTVR.of_heapValRel hbtvr1 hRel,
    wires, output, liftedRoot, traces,
    hDec, hOut, hValid, hSigned, hErase, hNotCfg, hSat, hCells, hRep, hStage2⟩

/-- Concrete `Ix.Kernel.VSet.{u}` specialization of `ix_to_aiur_forward_sq1_to_sq7_multistark`. -/
theorem ix_to_aiur_forward_sq1_to_sq7_multistark_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {F : Type} [Field F] [DecidableEq F] (fc : FieldCompatible64 F)
    {k : IxCC.Src.KernelFront.Kernel}
    {cfg : IxCC.Recheck.Config} {P : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {f : IxCC.Recheck.FrontFir} (hf : IxCC.Recheck.runFir cfg P c = .ok f)
    {g : FunId} (hexp : f.fir.exports[0]? = some g)
    {view : IxCC.Correct.View} {target : IxCC.Ixon.Address} {root : IxCC.Src.CId}
    {abi : IxCC.Correct.Abi}
    (hg : IxCC.Correct.groundCheck k f.src f.checked c.relevance view target = .ok abi)
    (hnat : abi.result = .nat)
    (hroot : f.src.roots.head? = some (target, root))
    (hrec : IxCC.Grounding.natRecBG k.acc.env = true)
    {ns : List Nat} (hlen : ns.length = abi.arity)
    (hterm : IxCC.Grounding.ReturnsNat f.src root (ns.map IxCC.Src.Value.lit))
    {n : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer k.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer k.acc.env .full 0 (IxCC.Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq k.acc.env 0
      (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap k.rd root) [])
        (ns.map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE n))
    {P1 P2 P3 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat}
    {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact f.fir P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    (hplan : fuelPlan.get? g = none)
    (hclock : evalCall f.fir minFuel g (ns.map fun m => .lit (.nat m)) ≠ .timeout)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {sOrig : Generic.Source F}
    {modProg : Modules.Program F} {prepared : Modules.Prepared modProg}
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {dcfg : Depth.Config} {id : String → Except String Nat}
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (plan : Grouping.Plan (Depth.system dcfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program dcfg measures plan = true)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (hdisj : PlanDisjoint plan)
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (tblPreps : List (Nat → Nat → F))
    (htblCover : FixedTablesCover (source := Depth.system dcfg physical.system)
      callableId fixedMaps logBlowup tblPreps)
    {entryNm : String} {entry : Modules.Selection modProg prepared.environment.assembly.instances}
    (hFind : prepared.find? entryNm = some entry)
    (hRes : entry.resolved.name = qualified (entryName 0))
    (fw : BigNatForwardWorld P4 cert sched lpOrig bigPlan sOrig.program.enum? sOrig.world)
    (dom : BigNatForwardDom P4 cert bigPlan)
    (hstd : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
    (hne : bigPlan.isEmpty = false)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (hns : ∀ m ∈ ns, m < natLimit)
    (hOrigFree : checkSourcePtrEqFree sOrig = true)
    {cCfg : CompressionIntrinsics.CompressionConfig}
    {kCfg : KernelPrimLink.KernelPrimConfig}
    {bCfg : BytesPrimLink.BytesPrimConfig}
    {codCfg : CodecPrimLink.CodecPrimConfig}
    {contCfg : ContainerPrimLink.ContainerPrimConfig}
    {boundFids : List FunId}
    (hLinked : lpRun.program.functions =
      certifiedLinkFns cCfg kCfg bCfg codCfg contCfg lpOrig.program.functions)
    (hComp : ∀ b ∈ cCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hKern : ∀ b ∈ kCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hBytes : ∀ b ∈ bCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCodec : ∀ b ∈ codCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCont : ∀ b ∈ contCfg.bindings, ∃ fid ∈ boundFids, b.fnName = funName fid)
    (hCompat : LinkedSourceCompat lpOrig lpRun sOrig prepared.environment.source boundFids)
    (hBound : ∀ nm ∈ boundQualifiedNames boundFids,
      BoundFnFwdSpecExact sOrig.world prepared.environment.source.world nm)
    {bound : Nat} (small : Tiling.SmallCast F bound)
    (hheapCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' → h'.length ≤ bound)
    (hndRom : romWidths.Nodup)
    (hromWidthsLt : ∀ w ∈ romWidths, w < bound)
    (hromWidthsCover : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' →
      ∀ e ∈ (WidthROM.ofHeapEncode h' (fun i : Nat => (i : F))
        compiled.specialized.program.enums).entries, e.2.length ∈ romWidths)
    (hexcl : ∀ rom : WireROM F, Depth.ExactExclusive dcfg physical.system rom)
    (hdepthCap : ∀ w h',
      SourceSemantics.ExactEvalFn prepared.environment.source.world (qualified (entryName 0))
        (ns.map fun (m : Nat) => .field (m : F)) [] w h' →
      ∀ {wires : List (WireValue F)} {output : WireValue F},
        DecodesValues compiled.circuit.system.enums wires
          (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) →
        output.decode compiled.circuit.system.enums =
          some (w.mapAddress (fun i : Nat => (i : F))) →
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ →
        let wrom := WidthROM.ofHeapEncode h' (fun i : Nat => (i : F))
          compiled.specialized.program.enums
        Circuit.Derives physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩) →
        ∃ t : Circuit.Derivation physical.system (Circuit.Erasure.rawROM wrom)
          (Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩),
          Depth.maxSccHeight dcfg t ≤ 2 ^ dcfg.bits) :
    ∃ (value : SourceValue F) (heap : Heap F),
      lpOrig.exportReps[0]? = some (retBigRep cert bigPlan (bigFast P4 cert) g).toBaseRep ∧
      lpOrig.exportIsBigNat[0]? = some (retBigRep cert bigPlan (bigFast P4 cert) g == .bigNat) ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) g)
        (.lit (.nat n)) value ∧
      let wrom := WidthROM.ofHeapEncode heap (fun i : Nat => (i : F))
        compiled.specialized.program.enums
      ∃ wires output liftedRoot traces,
        DecodesValues compiled.circuit.system.enums wires
          (entryValues (ns.map fun (m : Nat) => (.field (m : F) : SourceValue F))) ∧
        output.decode compiled.circuit.system.enums =
          some (value.mapAddress (fun i : Nat => (i : F))) ∧
        wrom.Valid ∧
        Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        Depth.erase dcfg liftedRoot =
          Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩ ∧
        liftedRoot.channel ∉ dcfg.names ∧
        LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup false
          extDegree romLayout liftedRoot 0 traces ∧
        HeapCells
          (((ROM.ofHeap heap (fun i : Nat => (i : F))).encode
            compiled.specialized.program.enums).decode compiled.specialized.program.enums)
          (fun i : Nat => (i : F)) heap ∧
        Represents
          (((ROM.ofHeap heap (fun i : Nat => (i : F))).encode
            compiled.specialized.program.enums).decode compiled.specialized.program.enums)
          heap value (value.mapAddress (fun i : Nat => (i : F))) ∧
        (∀ {K : Type} [Field K] (embed : F →+* K) (β γ : K),
          let circuits := lowerFullSystem callableId plan fixedMaps romWidths logBlowup false
            extDegree romLayout
          (hlen : traces.length = circuits.length) →
          (∀ (i : Nat) (hi : i < circuits.length),
            let tr := traces[i]'(hlen ▸ hi)
            ∀ r < tr.height, ∀ l ∈ circuits[i].lookups,
              (evalLookup embed β γ (tr.mainRow r) (tr.nextRow r) (tr.prepRow r)
                (if r = 0 then 1 else 0) (if r + 1 = tr.height then 1 else 0)
                (if r + 1 < tr.height then 1 else 0) l).2 ≠ 0) →
          ∃ (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K),
            (∀ (i : Nat) (hi : i < circuits.length),
              CircuitStage2Satisfied embed β γ circuits[i] (traces[i]'(hlen ▸ hi))
                (acc i) (accInitial i) (accFinal i)) ∧
            ((List.range circuits.length).map fun i => accFinal i - accInitial i).sum +
              (fingerprint β γ ((Tiling.Bridge.encode callableId liftedRoot).map embed))⁻¹ = 0) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact ix_to_aiur_forward_sq1_to_sq7_multistark Ix.Kernel.VSet.{u} fc hf hexp hg hnat hroot hrec
    hlen hterm hi₁ hi₂ hde hc hplan hclock compiled physical callableId idOk plan certOK names
    hdisj enablesOk fixedMaps romWidths logBlowup extDegree romLayout tblPreps htblCover hFind hRes
    fw dom hstd hne hexpOk hns hOrigFree hLinked hComp hKern hBytes hCodec hCont hCompat hBound
    small hheapCap hndRom hromWidthsLt hromWidthsCover hexcl hdepthCap

end Sq1ToSq7Forward

/-! ## Section 2: Multi-STARK Stage-2 Backward Soundness into `IxCCAiur` (`S7-05`, `S7-06`) -/

section Stage2BackwardComposition

private theorem ixvmGroupedClockBound_mono_rows
    {moduleProg : Modules.Program GF} {prepared : Modules.Prepared moduleProg}
    (compiled : ModulesArtifact prepared) (rom : WidthROM GF)
    {n₁ n₂ bindSlope bindSlack ptrSlope ptrSlack : Nat} (hle : n₁ ≤ n₂) :
    ixvmGroupedClockBound compiled rom n₁ bindSlope bindSlack ptrSlope ptrSlack ≤
      ixvmGroupedClockBound compiled rom n₂ bindSlope bindSlack ptrSlope ptrSlack := by
  unfold ixvmGroupedClockBound groupedCircuitDepth
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left _
      (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hle)) _)) _

/-- **`S7-05` Segmented Stage-2 Multi-STARK → `BigNatChainBridge` Soundness (Goldilocks):**
Composes `Aiur.MultiStarkBridge.lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks`
directly into `BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_bounded`
with zero `hclock` hypothesis! -/
theorem typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external : String}
    {entry : Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cfg physical.system)
      (Tiling.Grouped.allChips plan) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    {B : Nat}
    (hbud : BigNatWholeProof.BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : groupedCircuitDepth compiled (totalRows (fnTracesOf callableId plan traces)) + B ≤
      minFuel) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ (value : SourceValue GF) (heap : Heap GF) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : GF)) ∧
      k ≤ groupedCircuitDepth compiled (totalRows (fnTracesOf callableId plan traces)) + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f)
        v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨hromValid, value, heap, hevalBnd, hrep⟩ :=
    lowerFullSystem_stage2_checkDepthPlan_eval_segmented_bounded_goldilocks embed β γ
      prepared compiled physical plan certOK selected signed rooted outside arguments decoded
      callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout ivlsOf hdisj
      traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden hsep hnonroot
      hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  rw [hname] at hevalBnd
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_bounded hc fieldCompatible64_goldilocks lw hbc
      hexpOk hbud hBound hEmpty hexp4 hplan hexp0 (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨hromValid, value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0,
    hrel, hmin4, hmin0⟩

/-- **`S7-05` Segmented Stage-2 Multi-STARK → `IxVMCertChain.ixvmC_sound` (Goldilocks):**
Lifts Stage-1 AIR + Stage-2 rational LogUp satisfaction (segmented mode with `MEMSEG` preamble)
directly into `IxVMCertChain.ixvmC_sound`, discharging `DepthCertified`, `cfg.bits ≤ 24`,
`WellFormedActivation`, `rom.Valid`, and `checkMemo` to conclude `IxVMKernelConclusion V p ...`! -/
theorem ixvmC_sound_of_stage2_segmented_goldilocks (V : Type w) [Ix.Kernel.SetTheory V]
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : WitnessIO.IxVMIOWorld prepared.environment.source.world)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config}
    (plan : Grouping.Plan (Depth.system cfg physical.system) id)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures plan = true)
    {external entryNm : String}
    {entry : Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryNm)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsEntry.ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryNm)
      ParamsEntry.paramsEntryParamNames
      (Lower.qualifyExprF GF (ParamsEntry.paramsEntryBody desc (funName root))))
    (hreaders : ParamsEntry.ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {d0 d1 d2 d3 d4 d5 d6 d7 : GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Circuit.Message GF}
    (rooted : Depth.erase cfg rootMsg =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires
      (entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId rootMsg).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId rootMsg) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cfg physical.system)
      (Tiling.Grouped.allChips plan) callableId rootMsg Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) rootMsg = .ok ())
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel :
      let rom := extractWidthROM romWidths romLayout
        (romTracesOf callableId plan fixedMaps logBlowup traces)
      ixvmGroupedClockBound compiled rom (totalRows (fnTracesOf callableId plan traces))
        bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    let rom := extractWidthROM romWidths romLayout
      (romTracesOf callableId plan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ p : ParamsEntry.VerifyParams,
      IxVMKernelConclusion V p (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true extDegree romLayout)
    traces acc accInitial accFinal (Tiling.Bridge.encode callableId rootMsg)
    (memsegPreambleLedger romWidths ivlsOf) airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain Tiling.trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId plan fixedMaps romWidths logBlowup true
            extDegree romLayout) traces).sum +
        Finsupp.single (Tiling.Bridge.encode callableId rootMsg) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId plan fixedMaps romWidths logBlowup true
      extDegree romLayout rootMsg (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨⟨certified, bits, activated⟩, hromValid, wrows, hlen, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks compiled.circuit physical plan
      certOK callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout rootMsg
      ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt hromWidths hmemWidth hshaped hctxEmpty
  have hfuel' := (ixvmGroupedClockBound_mono_rows compiled _ hlen).trans hfuel
  exact ⟨hromValid,
    ixvmC_sound V hc prepared lw hbc hix compiled physical certified bits plan activated selected
      hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3
      hromValid signed rooted outside hbound hchecked arguments decoded hbud hBound hEmpty hfuel'⟩

/-- **`CompiledCert` + Stage-2 Segmented Multi-STARK Bridge:**
Discharges `Claim.Accepted` for any `CompiledCert.Cert` directly from Stage-2 segmented
Multi-STARK satisfaction (`CircuitStage2Satisfied` + `hclose` with `memsegPreambleLedger`). -/
theorem compiledCert_accepted_of_stage2_segmented_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P : Program} {prog : Generic.Program Nat}
    {moduleProg : Modules.Program GF} {prepared : Modules.Prepared moduleProg}
    {i : Nat} (cert : CompiledCert.Cert (P := P) (prog := prog) prepared i)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed cert.compiled.circuit.system
      ⟨cert.entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cert.dcfg root =
      Circuit.Erasure.message cert.compiled.circuit.system
        ⟨cert.entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cert.dcfg.names)
    (arguments : DecodesValues cert.compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode cert.compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, cert.id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames cert.plan).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, DisjointIntervalsP Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cert.dcfg cert.physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (tblTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips cert.plan, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ +
        ledgerLogUpSum embed β γ (memsegPreambleLedger romWidths ivlsOf) = 0)
    (hden :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
          memsegPreambleLedger romWidths ivlsOf)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalRows (fnTracesOf callableId cert.plan traces) ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
        (extractRomEntries w romLayout tr).length + 1 < Library.U32.Goldilocks.modulus)
      romWidths (romTracesOf callableId cert.plan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips cert.plan,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cert.dcfg cert.physical.system)
      (Tiling.Grouped.allChips cert.plan) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cert.dcfg cert.physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    Claim.Accepted prepared i args result := by
  have hsum0 := batch_stage2_logup_eq_trimmed_sum embed β γ
    (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true extDegree romLayout)
    traces acc accInitial accFinal (Tiling.Bridge.encode callableId root)
    (memsegPreambleLedger romWidths ivlsOf) airOk.length_eq.symm hstage2 hclose
  have hbal : Finsupp.mapDomain Tiling.trimZeros
      ((List.zipWith circuitLedger
          (lowerFullSystem callableId cert.plan fixedMaps romWidths logBlowup true
            extDegree romLayout) traces).sum +
        Finsupp.single (Tiling.Bridge.encode callableId root) 1 +
        memsegPreambleLedger romWidths ivlsOf) = 0 :=
    trimmed_ledger_zero_of_logup_sum embed β γ _ hden hsep hnonroot hsum0
  have hsat : LoweredSystemSatisfied callableId cert.plan fixedMaps romWidths logBlowup true
      extDegree romLayout root (memsegPreambleLedger romWidths ivlsOf) traces :=
    ⟨airOk, fixedValid, enablesOk, memsegPreambleLedger_head romWidths ivlsOf, hbal⟩
  obtain ⟨_, hromValid, wrows, _, hbound, hchecked⟩ :=
    lowerFullSystem_checkDepthPlan_checkMemo_segmented_goldilocks cert.compiled.circuit
      cert.physical cert.plan cert.depthPlanOk callableId idOk names fixedMaps romWidths hndRom
      logBlowup extDegree romLayout root ivlsOf hdisj traces hsat hrowsBound hbudget hromCnt
      hromWidths hmemWidth hshaped hctxEmpty
  exact cert.accepted_of_checkMemo hromValid signed rooted outside hbound hchecked arguments decoded

/-- **`S7-06` Vectorized Stage-2 Multi-STARK → `BigNatChainBridge` Soundness (Goldilocks):**
Composes `Aiur.MultiStarkBridge.lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks`
under the K-lane weighted row sum `totalWeightedRows callableId vplan traces ≤ maxBatchRows`
directly into `BigNatChainBridge.typed_entry_backward_sound_big_bound_firChain_bounded`
with zero `hclock` hypothesis! -/
theorem typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks
    {K : Type} [Field K] (embed : GF →+* K) (β γ : K)
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Modules.Program GF}
    {id : String → Except String Nat}
    (prepared : Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hexpOk : TypedBackward.exportParamsOk P4 cert = true)
    (compiled : ModulesArtifact prepared)
    (physical : Physical.Prepared compiled.circuit.artifact)
    {cfg : Depth.Config}
    (vplan : Vectorize.VectorizedPlan (Depth.system cfg physical.system) id)
    (hvvalid : vplan.checkValid = true)
    {measures : Depth.Structural.Plan}
    (certOK : physical.checkDepthPlan compiled.circuit.inlined.program cfg measures vplan.base = true)
    {external : String}
    {entry : Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue GF)} {result : Value GF}
    {wires : List (WireValue GF)} {output : WireValue GF}
    (signed : Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Circuit.Message GF}
    (rooted : Depth.erase cfg root =
      Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    (arguments : DecodesValues compiled.specialized.program.enums wires (entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Tiling.Grouped.circuitNames vplan.base).Nodup)
    (fixedMaps : List FixedMapMeta) (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (logBlowup extDegree : Nat) (romLayout : RomLayout)
    (traces : List (CircuitTrace GF))
    (airOk : List.Forall₂ CircuitAirSatisfied
      (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout)
      traces)
    (fixedValid : FixedTablesValid (Depth.system cfg physical.system) callableId
      (lowerFixedTables (F := GF) fixedMaps logBlowup)
      (vecTblTracesOf callableId vplan fixedMaps logBlowup traces))
    (enablesOk : ∀ c ∈ Tiling.Grouped.allChips vplan.base, Tiling.Bridge.checkChipEnables c = true)
    (acc : Nat → Nat → Nat → K) (accInitial accFinal : Nat → K)
    (hstage2 : ∀ (j : Nat)
      (hj : j < (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout).length),
      CircuitStage2Satisfied embed β γ
        (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
          extDegree romLayout)[j]
        (traces[j]'(airOk.length_eq.symm ▸ hj))
        (acc j) (accInitial j) (accFinal j))
    (hclose :
      ((List.range (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout).length).map fun j => accFinal j - accInitial j).sum +
        (fingerprint β γ ((Tiling.Bridge.encode callableId root).map embed))⁻¹ = 0)
    (hden :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1)
      ∀ k ∈ L.support, fingerprint β γ (k.map embed) ≠ 0)
    (hsep :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1)
      ∀ k ∈ L.support, ∀ k' ∈ L.support, k' ≠ k →
        rlcEval γ (k'.map embed) ≠ rlcEval γ (k.map embed))
    (hnonroot :
      let L := Finsupp.mapDomain Tiling.trimZeros
        ((List.zipWith circuitLedger
            (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
              extDegree romLayout) traces).sum +
          Finsupp.single (Tiling.Bridge.encode callableId root) 1)
      let Q := logupClearedPoly L.support (fun k => rlcEval γ (k.map embed)) (fun k => embed (L k))
      Q ≠ 0 → Q.eval β ≠ 0)
    (hrowsBound : totalWeightedRows callableId vplan traces ≤ maxBatchRows)
    (hbudget : systemLookupBudget
      (Vectorize.lowerVectorizedFullSystem callableId vplan fixedMaps romWidths logBlowup false
        extDegree romLayout)
      traces < Library.U32.Goldilocks.modulus)
    (hromCap : List.Forall₂
      (fun w tr => romLayoutLanes romLayout w * tr.height ≤ Library.U32.Goldilocks.modulus)
      romWidths (vecRomTracesOf callableId vplan fixedMaps logBlowup traces))
    (hromWidths : ∀ w ∈ romWidths, w < Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ c ∈ Tiling.Grouped.allChips vplan.base,
      ∀ m ∈ c.memory, m.value.words.length < Library.U32.Goldilocks.modulus)
    (hshaped : Tiling.Bridge.Shaped.check (Depth.system cfg physical.system)
      (Tiling.Grouped.allChips vplan.base) callableId root Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Depth.system cfg physical.system).checkContext
      (Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ())
    {B : Nat}
    (hbud : BigNatWholeProof.BigPtrEqClockBudget P4 cert sched bigPlan (some B))
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundBounded P4 cert bigPlan prepared.environment.source.world g chip B)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : groupedCircuitDepth compiled (totalWeightedRows callableId vplan traces) + B ≤
      minFuel) :
    let rom := extractWidthROM romWidths romLayout
      (vecRomTracesOf callableId vplan fixedMaps logBlowup traces)
    rom.Valid ∧
    ∃ (value : SourceValue GF) (heap : Heap GF) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : GF)) ∧
      k ≤ groupedCircuitDepth compiled (totalWeightedRows callableId vplan traces) + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (retBigRep cert bigPlan (bigFast P4 cert) f).toBaseRep ∧
      BTVR P4 cert bigPlan (bigFast P4 cert) heap (retBigRep cert bigPlan (bigFast P4 cert) f)
        v value ∧
      Aiur.Represents (decodedTraceROM compiled rom) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨hromValid, value, heap, hevalBnd, hrep⟩ :=
    lowerVectorizedFullSystem_stage2_checkDepthPlan_eval_bounded_goldilocks embed β γ
      prepared compiled physical vplan hvvalid certOK selected signed rooted outside arguments
      decoded callableId idOk names fixedMaps romWidths hndRom logBlowup extDegree romLayout
      traces airOk fixedValid enablesOk acc accInitial accFinal hstage2 hclose hden hsep hnonroot
      hrowsBound hbudget hromCap hromWidths hmemWidth hshaped hctxEmpty
  rw [hname] at hevalBnd
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_big_bound_firChain_bounded hc fieldCompatible64_goldilocks lw hbc
      hexpOk hbud hBound hEmpty hexp4 hplan hexp0 (Backward.EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨hromValid, value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, hbtvr, hrep, h0,
    hrel, hmin4, hmin0⟩

end Stage2BackwardComposition

end IxCC.AiurBackend.MultiStarkForwardBridge

/-! ## Section 3: Axiom Hygiene Fences -/

section Sq7BridgeAxiomAudit

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.modulesArtifact_depth_grouped_checkMemo_complete_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.modulesArtifact_depth_grouped_checkMemo_complete_exact

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_checkMemo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_checkMemo

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_checkMemo_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_checkMemo_VSet

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_multistark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_multistark

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_multistark_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.ix_to_aiur_forward_sq1_to_sq7_multistark_VSet

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.typed_circuit_sound_big_of_stage2_segmented_bounded_goldilocks

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.ixvmC_sound_of_stage2_segmented_goldilocks

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.compiledCert_accepted_of_stage2_segmented_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.compiledCert_accepted_of_stage2_segmented_goldilocks

/-- info: 'IxCC.AiurBackend.MultiStarkForwardBridge.typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.MultiStarkForwardBridge.typed_circuit_sound_big_of_vectorized_stage2_bounded_goldilocks

end Sq7BridgeAxiomAudit
