import IxCCAiur.IxVM.CompiledVerifyBridge
import IxCCAiur.IxVM.CompiledChain
import IxCCAiur.Translate.PureVerifyBridge

/-! # End-to-End Composition for Certified Compiled IxVM (`IxCCAiur.IxVM.CompiledEndToEnd`)

Composes BOTH:
1. **Whole-Entry `CertifiedIxVMLinked` Track** (`CompiledVerifyBridge`), and
2. **Direct Driver-Certified Cutover Track** (`Driver.frontCertified` + `Driver.linkTypedWithEnv` +
   `(CertifiedBuild.evaluateCertifiedCutoverChecks ...).strictOk = true` +
   `Translate.checkTranslatorBinding` + `hRunTrans`)

directly into the real `--params-entry` 8-scalar-field ABI (`CompiledChain.rootChecksFields8B`,
`ixvmClaimLength = 10`), `.ixa`/VK pinning, `ModulesArtifact`, `IxVMCompiledConclusion` (covering
`Check`, `CheckEnv`, `Eval`, `Binding`, `Contains`, validator 10/11 `eval_root` assumption trees,
and sharded `ShardedLeafContract`), `IxVMTwoRunConclusion`, and CertiFRI random-oracle extraction:

- **Closes H-1 (ABI unification):** targets `--params-entry`'s exact `(d0..d7 : Field) -> ()` ABI
  with zero `hEntryTransfer`.
- **Closes C-2 (eliminates `hDepth`):** extracts `(rom, rows)` with `rom.entries.length ≤ 2^39` and
  `rows.length ≤ 2^39` directly from `ProgramBridge.memoFacts_of_fieldPlainBase` and passes them
  through `BigNatChainBridge.prepared_depth_grouped_activated_heap_sound_bounded_cells` +
  `CompiledVerifyBridge.romValDepthBound_decodedTraceROM_le_static` (100% static compile-time fuel
  check, zero trace-dependent `rom`, zero universal `hDepth`).
- **Auto-discharges `hbud`:** discharges `BigPtrEqClockBudgetRelative` automatically from
  `CertifiedBuild.checkActivePtrEqCtorBounded` / `CertifiedCutoverReport.strictOk = true`.

Standard axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledEndToEnd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.Stark (System)
open CertiFri.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.BigNatBoundChain
open IxCCAiur.IxVM.CompiledVerifyBridge
  (CertifiedIxVMLinked Fields8 toPureVerifyParams staticRomValDepthBound
   romValDepthBound_decodedTraceROM_le_static)
open IxCCAiur.IxVM.CompiledChain

universe w

/-! ## Section 1: Zero-Cast Trace-to-`EvalFnBounded` + `HeapInROM` Bridge -/

private theorem evalFnBounded_cells_of_compiledCertOf_aux
    {moduleProg : Aiur.Modules.Program Fp}
    (prepared : Aiur.Modules.Prepared moduleProg)
    {entries : List String} {entry : String}
    (hE : entries = prepared.entries)
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some sel)
    (hsel : sel.resolved.name = entry)
    {id : String → Except String Nat}
    {specialized : Aiur.Generic.Specialized prepared.environment.source entries}
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (depthCert : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {rom : Aiur.WidthROM Fp} (hvalid : rom.Valid)
    {args : List (SourceValue Fp)} {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Aiur.Circuit.Erasure.Signed compiled.system ⟨entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.system ⟨entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Fp)} (hrows : rows.length ≤ 2 ^ 39)
    (checked : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode specialized.program.enums = some result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        ((rows.length * compiled.inlined.program.functions.length) *
          (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth)
        entry args [] value heap ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.system rom).decode
        specialized.program.enums) heap value result ∧
      Aiur.HeapInROM ((Aiur.Circuit.Erasure.typedROM compiled.system rom).decode
        specialized.program.enums) heap ∧
      ((Aiur.Circuit.Erasure.typedROM compiled.system rom).decode
        specialized.program.enums).Valid := by
  cases hE
  let mArt : Aiur.Optimized.ModulesArtifact prepared := ⟨specialized, compiled⟩
  rw [← hsel] at signed rooted
  obtain ⟨value, heap, heval, hrep, hcells, hromValid⟩ :=
    IxCC.AiurBackend.BigNatChainBridge.prepared_depth_grouped_activated_heap_sound_bounded_cells
      prepared mArt physical depthCert bits plan activated selected hvalid signed rooted outside
      hrows Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  rw [hsel] at heval
  exact ⟨value, heap, heval, hrep, hcells, hromValid⟩

/-- Lift an accepted grouped depth-checked trace of a `CompiledCertOf` over a single-entry
`Aiur.Modules.Prepared` directly to `EvalFnBounded`, `Represents`, `HeapInROM`, and decoded-ROM
validity (preserving `depthCallBound cert rows.length`, never discarding trace bounds). -/
theorem evalFnBounded_cells_of_compiledCertOf
    {moduleProg : Aiur.Modules.Program Fp}
    (prepared : Aiur.Modules.Prepared moduleProg)
    {entry : String} (hentries : prepared.entries = [entry])
    {external : String}
    {sel : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some sel)
    (hsel : sel.resolved.name = entry)
    {id : String → Except String Nat}
    (cert : CompiledCertOf prepared.environment.source entry id)
    {rom : Aiur.WidthROM Fp} (hvalid : rom.Valid)
    {args : List (SourceValue Fp)} {result : Aiur.Value Fp}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Aiur.Circuit.Erasure.Signed cert.compiled.system ⟨entry, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message Fp}
    (rooted : Aiur.Optimized.Depth.erase cert.cfg rootMsg =
      Aiur.Circuit.Erasure.message cert.compiled.system ⟨entry, wires, output⟩)
    (outside : rootMsg.channel ∉ cert.cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Fp)} (hrows : rows.length ≤ 2 ^ 39)
    (checked : cert.plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues cert.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode cert.specialized.program.enums = some result) :
    ∃ value heap,
      Aiur.Generic.OpenSource.EvalFnBounded prepared.environment.source.world
        (depthCallBound cert rows.length) entry args [] value heap ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM cert.compiled.system rom).decode
        cert.specialized.program.enums) heap value result ∧
      Aiur.HeapInROM ((Aiur.Circuit.Erasure.typedROM cert.compiled.system rom).decode
        cert.specialized.program.enums) heap ∧
      ((Aiur.Circuit.Erasure.typedROM cert.compiled.system rom).decode
        cert.specialized.program.enums).Valid :=
  evalFnBounded_cells_of_compiledCertOf_aux prepared hentries.symm selected hsel cert.compiled
    cert.prepared cert.depthCertified cert.bitsLe24 cert.plan cert.wellFormedActivation hvalid
    signed rooted outside hrows checked arguments decoded

private theorem depthCallBound_mono {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    {n m : Nat} (h : n ≤ m) :
    depthCallBound cert n ≤ depthCallBound cert m := by
  unfold depthCallBound
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)) _

/-- Discharge the static compile-time fuel inequality from `CertifiedBuild.checkStaticHfuel55`. -/
theorem staticFuel_of_checkStaticHfuel55
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    {minFuel bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hStatic55 : IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55 false minFuel
      cert.compiled.inlined.program.functions.length
      cert.compiled.inlined.maxExpandDepth
      0 bindSlope bindSlack ptrSlope ptrSlack
      (staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39)) = true) :
    (bindSlope + 1) * depthCallBound cert (2 ^ 39) +
      Nat.max bindSlack
        (ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
          ptrSlack) ≤
      minFuel :=
  IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55_grouped_sound hStatic55 (Nat.le_refl (2 ^ 39))

/-! ## Section 2: `CertifiedIxVMLinked` Track (Zero `hDepth`, Zero `hbud`, Zero `hEntryTransfer`) -/

/-- Any whole-entry `CertifiedIxVMLinked` on a single-entry `prepared` discharges
`CompiledChain.VerifiedIxVMTrace` directly from a purely static compile-time fuel bound
(ZERO universal `hDepth`, ZERO manual `hbud`, ZERO trace-dependent `rom`). -/
theorem verifiedIxVMTrace_of_certified
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {external : String}
    {sel : Aiur.Modules.Selection c.linked.program c.linked.prepared.environment.assembly.instances}
    (selected : c.linked.prepared.find? external = some sel)
    (hsel : sel.resolved.name = c.publicEntry)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    (hStaticFuel :
      (c.bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max c.bindSlack
          (c.ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            c.ptrSlack) ≤
        c.minFuel) :
    VerifiedIxVMTrace c.linked.prepared.environment.source c.publicEntry cert := by
  intro d8 rom rows wires output rootMsg hvalid hromLen hrowsLen hsigned hrooted houtside hmemo
    hargs hdec
  obtain ⟨value, heap, hevalB, hrep, hcells, hromValid⟩ :=
    evalFnBounded_cells_of_compiledCertOf c.linked.prepared hentries selected hsel cert hvalid
      hsigned hrooted houtside hrowsLen hmemo hargs hdec
  have hvalUnit : value = .tuple [] := IxCC.AiurBackend.IxVMCertChain.represents_tuple_nil_eq hrep
  subst hvalUnit
  have hfuel :
      (c.bindSlope + 1) * depthCallBound cert rows.length +
        Nat.max c.bindSlack
          (c.ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            c.ptrSlack) ≤
        c.minFuel :=
    Nat.le_trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (depthCallBound_mono cert hrowsLen)) _)
      hStaticFuel
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_evalFnBounded_rom hromLen hromValid hcells hevalB hfuel
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-- **Single-Run End-to-End Certified `--params-entry` Compiled IxVM Soundness (ZERO `hDepth`,
ZERO `hbud`, ZERO `hEntryTransfer`):**
composes `CertifiedIxVMLinked`, `.ixa`/VK pinning (`rootChecksFields8B`, `ixvmClaimLength = 10`),
and CertiFRI random-oracle extraction directly into `IxVMCompiledConclusion V d`. -/
theorem compiled_ixvm_certified_single_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {external : String}
    {sel : Aiur.Modules.Selection c.linked.program c.linked.prepared.environment.assembly.instances}
    (selected : c.linked.prepared.find? external = some sel)
    (hsel : sel.resolved.name = c.publicEntry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
    (hStaticFuel :
      (c.bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max c.bindSlack
          (c.ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            c.ptrSlack) ≤
        c.minFuel)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_params_entry_single_run_soundness V
    (verifiedIxVMTrace_of_certified c hentries selected hsel cert hStaticFuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Two-Run End-to-End Certified `--params-entry` Compiled IxVM Soundness (ZERO `hDepth`,
ZERO `hbud`, ZERO `hEntryTransfer`):**
composes `CertifiedIxVMLinked`, `ModulesBridge` (`Nonempty (ModulesArtifact c.linked.prepared)`),
`.ixa`/VK pinning (`rootChecksFields8B`, `ixvmClaimLength = 10`), and CertiFRI random-oracle
two-run composition directly into `IxVMTwoRunConclusion V dA dB`. -/
theorem compiled_ixvm_certified_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedIxVMLinked front idx)
    (hentries : c.linked.prepared.entries = [c.publicEntry])
    {external : String}
    {sel : Aiur.Modules.Selection c.linked.program c.linked.prepared.environment.assembly.instances}
    (selected : c.linked.prepared.find? external = some sel)
    (hsel : sel.resolved.name = c.publicEntry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
    (hStaticFuel :
      (c.bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max c.bindSlack
          (c.ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            c.ptrSlack) ≤
        c.minFuel)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact c.linked.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_params_entry_modules_two_run_soundness V c.linked.prepared hentries
    (verifiedIxVMTrace_of_certified c hentries selected hsel cert hStaticFuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-! ## Section 3: Direct Driver-Certified Cutover Track (`PureVerifyBridge` → `CompiledChain`) -/

private theorem list_ofFn_fin8 (d : Digest8) :
    List.ofFn d = [d 0, d 1, d 2, d 3, d 4, d 5, d 6, d 7] := by
  simp [List.ofFn_succ]

private theorem verifiedIxVMTrace_of_driverCertified_aux (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : IxCC.AiurBackend.Driver.FrontOptions} {fr : IxCC.AiurBackend.Driver.Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {compression : IxCC.AiurBackend.Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : IxCC.AiurBackend.Driver.TypedLinked}
    (hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks
      l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : IxCC.AiurBackend.Translate.PureVerifyCIds}
    (hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx
      manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {entries : List String} (hE : entries = l.prepared.entries)
    {id : String → Except String Nat}
    {specialized : Aiur.Generic.Specialized l.prepared.environment.source entries}
    (compiled : Aiur.Optimized.GenericArtifact specialized)
    (physical : Aiur.Optimized.Physical.Prepared compiled.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (depthCert : Aiur.Optimized.Physical.Prepared.DepthCertified compiled physical cfg)
    (bits : cfg.bits ≤ 24)
    (plan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : plan.WellFormedActivation)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack : Nat}
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative
        { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStaticFuel :
      let firLow : IxCC.Fir.Program := { l.firWork with exports := [] }
      let ptrSlope := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      let ptrSlack := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      (bindSlope + 1) *
          ((2 ^ 39 * compiled.inlined.program.functions.length) *
            (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth) +
        Nat.max bindSlack
          (ptrSlope * staticRomValDepthBound specialized.program.enums compiled.system (2 ^ 39) +
            ptrSlack) ≤
        fuelEraseMin)
    (d8 : Digest8) (rom : Aiur.WidthROM Fp) (rows : List (Aiur.Circuit.WeightedRow Fp))
    (wires : List (Aiur.WireValue Fp)) (output : Aiur.WireValue Fp)
    (rootMsg : Aiur.Circuit.Message Fp)
    (hvalid : rom.Valid) (hromLen : rom.entries.length ≤ 2 ^ 39) (hrowsLen : rows.length ≤ 2 ^ 39)
    (hsigned : Aiur.Circuit.Erasure.Signed compiled.system ⟨l.entry, wires, output⟩)
    (hrooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.system ⟨l.entry, wires, output⟩)
    (houtside : rootMsg.channel ∉ cfg.names)
    (hmemo : plan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (hargs : Aiur.DecodesValues specialized.program.enums wires (Aiur.entryValues (fields8Args d8)))
    (hdec : output.decode specialized.program.enums = some (.tuple [])) :
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      let d := digestWordsOfDigest8 d8
      IxCCAiur.IxVM.PartitionGlue.ParamsByteListOk p ∧
      IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 := by
  cases hE
  have hStrict := IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_strict_implies_hyps
    l fuelEraseMin false rootIdx (some fr) hGate
  have hCut := hStrict.cutover
  have hbud := hStrict.ptrEqClockBudget
  have hFront := IxCC.AiurBackend.Driver.frontCertified_runFir hFrontDrv
  obtain ⟨_, lpOrig, hRaw, hlow⟩ := IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_low hLinkDrv
  obtain ⟨⟨_rootAddr, hRoot⟩, cids, hCIds, hEqC⟩ :=
    IxCC.AiurBackend.Translate.checkTranslatorBinding_sound hBind
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨spec, hAliasSpec, hSpecEntry, entry, selected, hEntryEq⟩ := hCut.aliasSelected
  obtain ⟨hFirEq, _⟩ := hCut.frontHyps fr rfl desc hDesc
  obtain ⟨root, _fd, hexp0Get, hexp0Mem, hfun, hsz, hplan⟩ := hCut.rootInfo
  obtain ⟨lpRaw, hRaw', hUnfChk⟩ := hCut.unfusedHyps
  rw [hRaw, Option.some.injEq] at hRaw'
  subst hRaw'
  have lw : BigLoweredWorld { l.firWork with exports := [] } l.lowered.cert
      l.resolvedSched lpOrig l.bigNatPlan l.prepared.environment.source.world
      (bindings.map Prod.fst) := by
    rw [hBindFids]
    exact IxCC.AiurBackend.CertifiedBuild.bigLoweredWorld_of_checkUnfused
      IxCC.AiurBackend.TypedGadgets.fieldCompatible64_goldilocks
      hlow l.prepared.environment.source hUnfChk
  have hc : IxCC.AiurBackend.FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead
      l.firPoly l.firWork l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [hCut.constFoldEq]
    exact hCut.firChain
  obtain ⟨_hdescM, _hcleanB, hbcLow, hdescLow, hcleanLow, hreaders, hentry, hAliasAll⟩ :=
    hCut.paramsHyps desc hDesc root hexp0Get
  have hcleanLow' : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean
      { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan desc root = true := hcleanLow
  have hAlias : IxCC.AiurBackend.Gadgets.WorldHasFn l.prepared.environment.source.world
      entry.resolved.name IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames
      (.call (IxCC.AiurBackend.Lower.qualified
          (l.paramsEntryName?.getD (IxCC.AiurBackend.Lower.entryName 0)))
        (some [])
        (IxCC.AiurBackend.ParamsEntry.paramsEntryParamNames.map
          (Aiur.Generic.Expr.var (α := Fp)))) := by
    rw [hEntryEq, ← hSpecEntry]
    exact hAliasAll spec hAliasSpec
  have hCD3 := IxCC.AiurBackend.Translate.cd3RootAgreement_of_certifiedCutoverHyps
    hCut hDesc hRoot hCIds (by rw [hEqC]; exact hRunTrans)
  have hexpFront : fr.levels.fir.exports[rootIdx]? = some root := by
    rw [hFirEq]
    exact hexp0Get
  have hEmpty : l.bigNatPlan.isEmpty = true → bindings = [] := fun he => by
    have hNil := hCut.emptyBindings he
    rw [← hBindFids] at hNil
    cases bindings with
    | nil => rfl
    | cons _ _ => cases hNil
  let mArt : Aiur.Optimized.ModulesArtifact l.prepared := ⟨specialized, compiled⟩
  have hArgs8 : Aiur.DecodesValues mArt.specialized.program.enums wires
      (Aiur.entryValues ([d8 0, d8 1, d8 2, d8 3, d8 4, d8 5, d8 6, d8 7].map Aiur.Value.field)) := by
    simpa [mArt, fields8Args, list_ofFn_fin8] using hargs
  have hfuel : IxCC.AiurBackend.IxVMCertChain.ixvmGroupedClockBound mArt rom rows.length
      bindSlope bindSlack
      (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan)
      (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
        l.lowered.cert l.resolvedSched l.bigNatPlan) ≤ fuelEraseMin := by
    unfold IxCC.AiurBackend.IxVMCertChain.ixvmGroupedClockBound
      IxCC.AiurBackend.BigNatChainBridge.groupedCircuitDepth
      IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM
    have hDLe :
        (rows.length * compiled.inlined.program.functions.length) *
            (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth ≤
          (2 ^ 39 * compiled.inlined.program.functions.length) *
            (compiled.inlined.maxExpandDepth + 1) + compiled.inlined.maxExpandDepth :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hrowsLen)) _
    have hRLe := romValDepthBound_decodedTraceROM_le_static specialized.program.enums
      compiled.system hromLen
    have hMaxLe :
        Nat.max bindSlack
          (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
              l.lowered.cert l.resolvedSched l.bigNatPlan *
            IxCC.AiurBackend.BigNatChainBridge.romValDepthBound
              ((Aiur.Circuit.Erasure.typedROM compiled.system rom).decode specialized.program.enums) +
           IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
              l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        Nat.max bindSlack
          (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope { l.firWork with exports := [] }
              l.lowered.cert l.resolvedSched l.bigNatPlan *
            staticRomValDepthBound specialized.program.enums compiled.system (2 ^ 39) +
           IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack { l.firWork with exports := [] }
              l.lowered.cert l.resolvedSched l.bigNatPlan) :=
      Nat.max_le.mpr ⟨Nat.le_max_left _ _,
        Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hRLe) _) (Nat.le_max_right _ _)⟩
    exact Nat.le_trans
      (Nat.add_le_add (Nat.mul_le_mul_left (bindSlope + 1) hDLe) hMaxLe)
      hStaticFuel
  rw [← hEntryEq] at hsigned hrooted
  obtain ⟨p, hConc⟩ :=
    IxCC.AiurBackend.Translate.ixvmC_sound_alias V hc l.prepared lw hbcLow hCut.ixvmIOWorld
      mArt physical depthCert bits plan activated selected hAlias hfun hsz hplan hexp0Mem
      desc hdescLow hcleanLow' hentry hreaders hFront hFirEq hRoot hexpFront hCD3 hvalid hsigned
      hrooted houtside hrowsLen hmemo hArgs8 hdec hbud hBound hEmpty hfuel
  exact ⟨IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p,
    IxCC.AiurBackend.IxVMCertChain.paramsByteListOk_toPureVerifyParams p,
    hConc.2.2.2.2.1⟩

/-- **Direct Driver-Certified Cutover to `VerifiedIxVMTrace` Bridge:**
discharges `VerifiedIxVMTrace` directly from `Driver.frontCertified`, `Driver.linkTypedWithEnv`,
`(CertifiedBuild.evaluateCertifiedCutoverChecks ...).strictOk = true` (discharging all 42 cutover
checks AND `BigPtrEqClockBudgetRelative` / `hbud` automatically), `checkTranslatorBinding`,
`hRunTrans`, `hBound`, and a purely static compile-time fuel inequality (`staticRomValDepthBound`,
zero `hDepth`, zero trace-dependent `rom`). -/
theorem verifiedIxVMTrace_of_driverCertified (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : IxCC.AiurBackend.Driver.FrontOptions} {fr : IxCC.AiurBackend.Driver.Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {compression : IxCC.AiurBackend.Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : IxCC.AiurBackend.Driver.TypedLinked}
    (hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks
      l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : IxCC.AiurBackend.Translate.PureVerifyCIds}
    (hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx
      manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    (hentries : l.prepared.entries = [l.entry])
    {id : String → Except String Nat}
    (cert : CompiledCertOf l.prepared.environment.source l.entry id)
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack : Nat}
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative
        { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStaticFuel :
      let firLow : IxCC.Fir.Program := { l.firWork with exports := [] }
      let ptrSlope := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      let ptrSlack := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      (bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max bindSlack
          (ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            ptrSlack) ≤
        fuelEraseMin) :
    VerifiedIxVMTrace l.prepared.environment.source l.entry cert :=
  fun d8 rom rows wires output rootMsg hvalid hromLen hrowsLen hsigned hrooted houtside hmemo
      hargs hdec =>
    verifiedIxVMTrace_of_driverCertified_aux V hFrontDrv hLinkDrv hGate hBind hRunTrans
      hentries.symm cert.compiled cert.prepared cert.depthCertified cert.bitsLe24 cert.plan
      cert.wellFormedActivation hBindFids hBound hStaticFuel d8 rom rows wires output rootMsg
      hvalid hromLen hrowsLen hsigned hrooted houtside hmemo hargs hdec

/-- **Single-Run End-to-End Driver-Certified `--params-entry` Compiled IxVM Soundness:**
composes `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `CertifiedCutoverReport.strictOk` +
`checkTranslatorBinding` + `hRunTrans` + `buildExportedOf` + `rootChecksFields8B` +
`checkCompiledIxVMKeyPin` + CertiFRI random-oracle extraction directly into
`IxVMCompiledConclusion V d` (covering `Check`, `CheckEnv`, `Eval`, `Binding`, `Contains`,
validator 10/11 `eval_root` assumption trees, and sharded `ShardedLeafContract`) with
ZERO `hDepth`, ZERO `hbud`, ZERO `hEntryTransfer`, and ZERO trace-dependent `rom`. -/
theorem compiled_ixvm_driver_certified_single_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : IxCC.AiurBackend.Driver.FrontOptions} {fr : IxCC.AiurBackend.Driver.Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {compression : IxCC.AiurBackend.Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : IxCC.AiurBackend.Driver.TypedLinked}
    (hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks
      l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : IxCC.AiurBackend.Translate.PureVerifyCIds}
    (hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx
      manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    (hentries : l.prepared.entries = [l.entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack : Nat}
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative
        { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStaticFuel :
      let firLow : IxCC.Fir.Program := { l.firWork with exports := [] }
      let ptrSlope := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      let ptrSlack := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      (bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max bindSlack
          (ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            ptrSlack) ≤
        fuelEraseMin)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_params_entry_single_run_soundness V
    (verifiedIxVMTrace_of_driverCertified V hFrontDrv hLinkDrv hGate hBind hRunTrans hentries
      cert hBindFids hBound hStaticFuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Two-Run End-to-End Driver-Certified `--params-entry` Compiled IxVM Soundness (with
`ModulesArtifact` + `.ixa` + VK Pinning):**
composes `Driver.frontCertified` + `Driver.linkTypedWithEnv` + `CertifiedCutoverReport.strictOk` +
`checkTranslatorBinding` + `hRunTrans` + `ModulesBridge` + `.ixa`/VK pinning (`rootChecksFields8B`,
`ixvmClaimLength = 10`) + CertiFRI random-oracle two-run composition directly into
`IxVMTwoRunConclusion V dA dB` (ZERO `hDepth`, ZERO `hbud`, ZERO `hEntryTransfer`). -/
theorem compiled_ixvm_driver_certified_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : IxCC.AiurBackend.Driver.FrontOptions} {fr : IxCC.AiurBackend.Driver.Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : IxCC.AiurBackend.Schedule.CircuitSchedule}
    {compression : IxCC.AiurBackend.Driver.CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : IxCC.AiurBackend.Driver.TypedLinked}
    (hLinkDrv : IxCC.AiurBackend.Driver.linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hGate : (IxCC.AiurBackend.CertifiedBuild.evaluateCertifiedCutoverChecks
      l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : IxCC.AiurBackend.Translate.PureVerifyCIds}
    (hBind : IxCC.AiurBackend.Translate.checkTranslatorBinding fr.levels fr.input.env rootIdx
      manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [IxCC.AiurBackend.Translate.encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    (hentries : l.prepared.entries = [l.entry])
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
    {bindings : List (IxCC.Fir.FunId × String)}
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    {bindSlope bindSlack : Nat}
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      IxCC.AiurBackend.BigNatChainBridge.BigBoundSoundRelative
        { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStaticFuel :
      let firLow : IxCC.Fir.Program := { l.firWork with exports := [] }
      let ptrSlope := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      let ptrSlack := IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      (bindSlope + 1) * depthCallBound cert (2 ^ 39) +
        Nat.max bindSlack
          (ptrSlope * staticRomValDepthBound cert.specialized.program.enums cert.compiled.system (2 ^ 39) +
            ptrSlack) ≤
        fuelEraseMin)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf l.prepared.environment.source l.entry groups = .ok ⟨id, cert⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields8B cert (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest8,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_params_entry_modules_two_run_soundness V l.prepared hentries
    (verifiedIxVMTrace_of_driverCertified V hFrontDrv hLinkDrv hGate hBind hRunTrans hentries
      cert hBindFids hBound hStaticFuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-! ## Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.evalFnBounded_cells_of_compiledCertOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalFnBounded_cells_of_compiledCertOf

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMTrace_of_certified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMTrace_of_certified

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_certified_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_certified_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMTrace_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMTrace_of_driverCertified

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_driver_certified_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_certified_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledEndToEnd.compiled_ixvm_driver_certified_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_certified_two_run_soundness

end IxCCAiur.IxVM.CompiledEndToEnd
