import Ix.Cert.MultiStark.CallableId
import Aiur.Optimized.Depth.Grouped
import Aiur.Optimized.EndToEnd
import Aiur.Trace.Export

set_option autoImplicit false

/-! # Certified compilations of a Goldilocks Aiur program at one entry, and their keys

For a checked source `source : Generic.Source Fp` and an entry function `entry`:

* `CompiledCertOf source entry id` is a compilation of `source` specialized for `[entry]`
  (`Generic.Specialized`, `GenericArtifact`, `Physical.Prepared`, a depth configuration) with a
  grouping plan over the depth system, certified by the two runnable checkers
  `checkPlanCertificate` and `Physical.Prepared.checkDepthPlan`. Its fields are those of
  `IxVM_A.CompiledCert`, which fixes `source := IxVM_A.source` and `entry := IxVM_A.entry` and also
  carries artifact pins.
* `buildExportedOf source entry groups` builds one with the exporter's grouping plan
  (`exportSelection`, `singletonC2Profitable`, `Grouping.preparePlan`), as
  `FormalKey.buildExported` does for IxVM, failing closed unless both checkers pass.
* `formalKeyOfCertOf cert ex entryIdx` is the verifying key of the batch backend for
  `cert.plan` (`keyOfPlan`), with the callable numbering of the depth bytecode of the execution
  export `ex`, failing closed unless `entry` has number `entryIdx` and the key commits to fixed
  traces.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Circuit Aiur.Execution Aiur.Optimized Aiur.Optimized.Depth
open Aiur.Optimized.Grouping Aiur.MultiStarkSpec
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Cryptix.CertiFRI.P3.Wire (Key)

/-- The modulus of the Goldilocks field the programs are compiled over. -/
abbrev modulus : Nat := Aiur.Library.U32.Goldilocks.modulus

/-- **A certified compilation of `source` at `[entry]`**: the specialization, the optimized
artifact, its physical deduplication, a depth configuration with the measures of its depth
pass, and a grouping plan of the depth system, both checkers accepting. -/
structure CompiledCertOf (source : Generic.Source Fp) (entry : String)
    (id : String → Except String Nat) where
  specialized : Generic.Specialized source [entry]
  compiled : Optimized.GenericArtifact specialized
  prepared : Physical.Prepared compiled.artifact
  cfg : Depth.Config
  measures : Depth.Structural.Plan
  singles : List (Chip Fp)
  groups : List (Grouping.Packed Fp id)
  planCertChecked :
    checkPlanCertificate (Depth.system cfg prepared.system) singles groups = true
  depthPlanChecked :
    prepared.checkDepthPlan compiled.inlined.program cfg measures
      (⟨singles, groups, checkPlanCertificate_sound planCertChecked⟩ :
        Grouping.Plan (Depth.system cfg prepared.system) id) = true

namespace CompiledCertOf

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}

/-- The certified grouped plan over `Depth.system cert.cfg cert.prepared.system`. -/
def plan (cert : CompiledCertOf source entry id) :
    Grouping.Plan (Depth.system cert.cfg cert.prepared.system) id :=
  ⟨cert.singles, cert.groups, checkPlanCertificate_sound cert.planCertChecked⟩

/-- The depth certificate, the gap-word bound and well-formed activation, from
`checkDepthPlan_sound`. -/
theorem safety (cert : CompiledCertOf source entry id) :
    Physical.Prepared.DepthCertified cert.compiled cert.prepared cert.cfg ∧
      cert.cfg.bits ≤ 24 ∧ cert.plan.WellFormedActivation :=
  Physical.Prepared.checkDepthPlan_sound cert.depthPlanChecked

theorem depthCertified (cert : CompiledCertOf source entry id) :
    Physical.Prepared.DepthCertified cert.compiled cert.prepared cert.cfg :=
  cert.safety.1

theorem bitsLe24 (cert : CompiledCertOf source entry id) : cert.cfg.bits ≤ 24 :=
  cert.safety.2.1

theorem wellFormedActivation (cert : CompiledCertOf source entry id) :
    cert.plan.WellFormedActivation :=
  cert.safety.2.2

end CompiledCertOf

/-- Construct the depth and grouping certificate using the bytecode from an execution export. -/
def buildFromExport (source : Generic.Source Fp) (entry : String)
    (groups : List (String × List String)) (exported : Execution.Export Fp) :
    Except String (Σ id : String → Except String Nat, CompiledCertOf source entry id) := do
  let specialized ← Generic.specialize source [entry]
  let compiled ← specialized.compileOptimized {}
  let prepared ← Physical.prepare compiled.artifact
  let (cfg, measures) ← Trace.depthConfig modulus compiled.inlined.program prepared
  let bytecode := Trace.depthBytecode cfg exported.bytecode
  let system := Depth.system cfg prepared.system
  let id : String → Except String Nat := buildIdOf bytecode
  let selected := exportSelection system prepared.representative compiled.artifact.entries groups
  let packedOpt ← selected.mapM fun (name, chips) => do
    let res ← Grouping.compile name id chips (maxDegree := compiled.artifact.config.maxDegree)
    match chips, res with
    | [c], res =>
      if singletonC2Profitable c res.layout then
        return some (⟨[c], res⟩ : Grouping.Packed Fp id)
      else
        return none
    | cs, res => return some (⟨cs, res⟩ : Grouping.Packed Fp id)
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap fun p => p)
  if hPlan : checkPlanCertificate system plan.singles plan.groups = true then
    if hDepth : prepared.checkDepthPlan compiled.inlined.program cfg measures
        (⟨plan.singles, plan.groups, checkPlanCertificate_sound hPlan⟩ :
          Grouping.Plan system id) = true then
      return ⟨id, {
        specialized, compiled, prepared, cfg, measures
        singles := plan.singles
        groups := plan.groups
        planCertChecked := hPlan
        depthPlanChecked := hDepth }⟩
    else
      throw "buildExportedOf: Physical.Prepared.checkDepthPlan failed"
  else
    throw "buildExportedOf: checkPlanCertificate failed"

/-- **A certificate of `source` at `entry` with the exporter's grouping plan**: the groups
`exportSelection` chooses, each compiled with the artifact's degree bound, one-chip groups kept
only when `singletonC2Profitable`, the remaining chips single. Fails closed unless
`checkPlanCertificate` and `Physical.Prepared.checkDepthPlan` pass. -/
def buildExportedOf (source : Generic.Source Fp) (entry : String)
    (groups : List (String × List String)) :
    Except String (Σ id : String → Except String Nat, CompiledCertOf source entry id) := do
  let exported ← source.exportExecution [entry]
  buildFromExport source entry groups exported

/-- The bytecode a certificate numbers callables by: the depth bytecode of the execution
export `ex`. -/
def certBytecodeOf {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Execution.Export Fp) : Bytecode Fp :=
  Trace.depthBytecode cert.cfg ex.bytecode

/-- **The verifying key of a compiled certificate**, failing closed unless `entry` has callable
number `entryIdx`, `keyOfPlan` succeeds, and the key commits to fixed traces. -/
def formalKeyOfCertOf {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Execution.Export Fp) (entryIdx : Nat) : Except String Key :=
  let bc := certBytecodeOf cert ex
  if callableIndexOf bc entry = entryIdx then
    match keyOfPlan bc (callableIndexOf bc) cert.plan with
    | .ok key =>
      if key.preprocessedCommit.isSome then .ok key
      else .error "the key commits to no fixed traces"
    | .error e => .error e
  else .error s!"{entry} is not callable {entryIdx}"

/-- What `formalKeyOfCertOf` checks: the entry number, the key `keyOfPlan` computes, and its
commitment to fixed traces. -/
theorem formalKeyOfCertOf_ok {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) :
    callableIndexOf (certBytecodeOf cert ex) entry = entryIdx ∧
      keyOfPlan (certBytecodeOf cert ex) (callableIndexOf (certBytecodeOf cert ex)) cert.plan =
        .ok key ∧
      key.preprocessedCommit.isSome = true := by
  unfold formalKeyOfCertOf at hk
  dsimp only at hk
  split at hk
  · rename_i hentry
    split at hk
    · rename_i k hkp
      split at hk
      · rename_i hc
        cases hk
        exact ⟨hentry, hkp, hc⟩
      · cases hk
    · cases hk
  · cases hk

/-- The circuit inputs `formalKeyOfCertOf` keys (`planInputs`). -/
def certInputsOf {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Execution.Export Fp) : Except String (List (CircuitInput Fp)) :=
  let bc := certBytecodeOf cert ex
  planInputs bc (callableIndexOf bc) cert.plan

/-- The callable numbering of a certificate built by `buildFromExport` is `buildIdOf` of the
depth bytecode of the supplied execution export. -/
theorem buildFromExport_id {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    (h : buildFromExport source entry groups ex = .ok ⟨id, cert⟩) :
    id = buildIdOf (certBytecodeOf cert ex) := by
  unfold buildFromExport at h
  simp only [bind, Except.bind] at h
  repeat (split at h <;> (try (cases h; done)))
  cases h; rfl

/-- The callable numbering of a certificate built by `buildExportedOf` is `buildIdOf` of the
depth bytecode of the execution export. -/
theorem buildExportedOf_id {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    (h : buildExportedOf source entry groups = .ok ⟨id, cert⟩) :
    ∃ ex, source.exportExecution [entry] = .ok ex ∧ id = buildIdOf (certBytecodeOf cert ex) := by
  unfold buildExportedOf at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i ex hex
  exact ⟨ex, hex, buildFromExport_id h⟩

/-! ## Per-chip quotient-aware degree-budget certificates -/

/-- Compilation options for per-chip quotient-aware degree-budget builds
(`Aiur.Trace.compileAndReplayParProgram`). Retains historical v6 `logBlowup = 2`,
`extDegree = v6ExtDegree` (`ExtVal3`) defaults for backwards-compatible `.ixa` pin replay;
use `PerChipConfig.v7` / `PerChipConfig.v7Zk` and `PerChipConfig.isV7` (or
`buildFromExportPerChipV7` / `buildExportedOfPerChipV7`) for Protocol v7 (`lb = 3`, `ExtVal5`). -/
structure PerChipConfig where
  config : Optimized.Config := {}
  perChipDegreeBudget : Bool := true
  logBlowup : Nat := 2
  extDegree : Nat := Optimized.DegreeBudget.v6ExtDegree
  isZk : Bool := false
  deriving Repr, BEq

namespace PerChipConfig

/-- Protocol v7 transparent (`Fp^5`, `logBlowup = 3`, `isZk = false`) per-chip configuration. -/
def v7 (config : Optimized.Config := {}) (perChipDegreeBudget : Bool := true) : PerChipConfig :=
  { config
    perChipDegreeBudget
    logBlowup := 3
    extDegree := Optimized.DegreeBudget.v7ExtDegree
    isZk := false }

/-- Protocol v7 zero-knowledge (`Fp^5`, `logBlowup = 3`, `isZk = true`) per-chip configuration. -/
def v7Zk (config : Optimized.Config := {}) (perChipDegreeBudget : Bool := true) : PerChipConfig :=
  { config
    perChipDegreeBudget
    logBlowup := 3
    extDegree := Optimized.DegreeBudget.v7ExtDegree
    isZk := true }

/-- Executable check that a `PerChipConfig` targets Protocol v7 (`ExtVal5` and `logBlowup ≥ 3`). -/
def isV7 (pCfg : PerChipConfig) : Bool :=
  pCfg.extDegree == Optimized.DegreeBudget.v7ExtDegree && decide (3 ≤ pCfg.logBlowup)

theorem v7_isV7 (config : Optimized.Config) (perChipDegreeBudget : Bool) :
    (PerChipConfig.v7 config perChipDegreeBudget).isV7 = true := rfl

theorem v7Zk_isV7 (config : Optimized.Config) (perChipDegreeBudget : Bool) :
    (PerChipConfig.v7Zk config perChipDegreeBudget).isV7 = true := rfl

/-- Negative control: the historical v6 default `PerChipConfig` (`logBlowup = 2`, `ExtVal3`)
is explicitly rejected by `PerChipConfig.isV7`. -/
theorem default_not_isV7 : ({} : PerChipConfig).isV7 = false := rfl

end PerChipConfig

/-- **A per-chip degree-budget certified compilation of `source` at `[entry]`**: pairs a
`CompiledCertOf source entry id` (whose `compiled : GenericArtifact` carries per-chip
`ArtifactValid` up to `maxChosenDegree`) with the exact per-chip population `replays` emitted
by `Aiur.Trace.compileAndReplayParProgram` so canonical `.ixa` serialization matches the
shipped per-chip build bit-for-bit. -/
structure CompiledCertOfPerChip (source : Generic.Source Fp) (entry : String)
    (id : String → Except String Nat) where
  cert : CompiledCertOf source entry id
  replays : List (Except String (Trace.Replay Fp))
  maxChosenDegree : Nat

namespace CompiledCertOfPerChip

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}

/-- The certified grouped plan over `Depth.system pc.cert.cfg pc.cert.prepared.system`. -/
def plan (pc : CompiledCertOfPerChip source entry id) :
    Grouping.Plan (Depth.system pc.cert.cfg pc.cert.prepared.system) id :=
  pc.cert.plan

/-- The depth certificate, the gap-word bound, and well-formed activation. -/
theorem safety (pc : CompiledCertOfPerChip source entry id) :
    Physical.Prepared.DepthCertified pc.cert.compiled pc.cert.prepared pc.cert.cfg ∧
      pc.cert.cfg.bits ≤ 24 ∧ pc.plan.WellFormedActivation :=
  pc.cert.safety

theorem depthCertified (pc : CompiledCertOfPerChip source entry id) :
    Physical.Prepared.DepthCertified pc.cert.compiled pc.cert.prepared pc.cert.cfg :=
  pc.cert.depthCertified

theorem bitsLe24 (pc : CompiledCertOfPerChip source entry id) : pc.cert.cfg.bits ≤ 24 :=
  pc.cert.bitsLe24

theorem wellFormedActivation (pc : CompiledCertOfPerChip source entry id) :
    pc.plan.WellFormedActivation :=
  pc.cert.wellFormedActivation

end CompiledCertOfPerChip

/-- The bytecode a per-chip certificate numbers callables by: the depth bytecode of `ex`. -/
def certBytecodeOfPerChip {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (pc : CompiledCertOfPerChip source entry id)
    (ex : Execution.Export Fp) : Bytecode Fp :=
  certBytecodeOf pc.cert ex

/-- **The verifying key of a per-chip compiled certificate**, failing closed unless `entry` has
callable number `entryIdx`, `keyOfPlan` succeeds, and the key commits to fixed traces. -/
def formalKeyOfCertPerChip {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (pc : CompiledCertOfPerChip source entry id)
    (ex : Execution.Export Fp) (entryIdx : Nat) : Except String Key :=
  formalKeyOfCertOf pc.cert ex entryIdx

theorem formalKeyOfCertPerChip_ok {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key) :
    callableIndexOf (certBytecodeOfPerChip pc ex) entry = entryIdx ∧
      keyOfPlan (certBytecodeOfPerChip pc ex) (callableIndexOf (certBytecodeOfPerChip pc ex))
        pc.plan = .ok key ∧
      key.preprocessedCommit.isSome = true :=
  formalKeyOfCertOf_ok hk

/-- The circuit inputs `formalKeyOfCertPerChip` keys (`planInputs`). -/
def certInputsOfPerChip {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (pc : CompiledCertOfPerChip source entry id)
    (ex : Execution.Export Fp) : Except String (List (CircuitInput Fp)) :=
  certInputsOf pc.cert ex

/-- Construct a `CompiledCertOf` from an already-certified `GenericArtifact` (such as one
produced by `Aiur.Trace.compileAndReplayParProgram` or `compileAndReplayParCertified`), a
grouping plan, and an execution export `exported` (either `source.exportExecution [entry]` or
`Modules.Prepared.exportExecutionFromInlined`), compiling groups in parallel at
`compiled.artifact.config.maxDegree`. -/
def buildFromCompiled {source : Generic.Source Fp} {entry : String}
    (specialized : Generic.Specialized source [entry])
    (compiled : Optimized.GenericArtifact specialized)
    (groups : List (String × List String)) (exported : Execution.Export Fp) :
    Except String (Σ id : String → Except String Nat, CompiledCertOf source entry id) := do
  let prepared ← Physical.prepare compiled.artifact
  let (cfg, measures) ← Trace.depthConfig modulus compiled.inlined.program prepared
  let bytecode := Trace.depthBytecode cfg exported.bytecode
  let system := Depth.system cfg prepared.system
  let id : String → Except String Nat := buildIdOf bytecode
  let selected := exportSelection system prepared.representative compiled.artifact.entries groups
  let packedOpt ← Optimized.parMapM (fun (name, chips) => do
    let res ← Grouping.compile name id chips (maxDegree := compiled.artifact.config.maxDegree)
    match chips, res with
    | [c], res =>
      if singletonC2Profitable c res.layout then
        return some (⟨[c], res⟩ : Grouping.Packed Fp id)
      else
        return none
    | cs, res => return some (⟨cs, res⟩ : Grouping.Packed Fp id)) selected
  let plan ← Grouping.preparePlan system id (packedOpt.filterMap fun p => p)
  if hPlan : checkPlanCertificate system plan.singles plan.groups = true then
    if hDepth : prepared.checkDepthPlan compiled.inlined.program cfg measures
        (⟨plan.singles, plan.groups, checkPlanCertificate_sound hPlan⟩ :
          Grouping.Plan system id) = true then
      return ⟨id, {
        specialized, compiled, prepared, cfg, measures
        singles := plan.singles
        groups := plan.groups
        planCertChecked := hPlan
        depthPlanChecked := hDepth }⟩
    else
      throw "buildFromCompiled: Physical.Prepared.checkDepthPlan failed"
  else
    throw "buildFromCompiled: checkPlanCertificate failed"

/-- The callable numbering of a certificate built by `buildFromCompiled` is `buildIdOf` of the
depth bytecode of the supplied execution export. -/
theorem buildFromCompiled_id {source : Generic.Source Fp} {entry : String}
    {specialized : Generic.Specialized source [entry]}
    {compiled : Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    (h : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩) :
    id = buildIdOf (certBytecodeOf cert ex) := by
  unfold buildFromCompiled at h
  simp only [bind, Except.bind] at h
  repeat (split at h <;> (try (cases h; done)))
  cases h; rfl

/-- Construct a per-chip quotient-aware degree-budget certificate and its exact per-chip
population replays from `source`, `entry`, `groups`, and an execution export `exported`
(either `source.exportExecution [entry]` or `Modules.Prepared.exportExecutionFromInlined`),
using `Aiur.Trace.compileAndReplayParProgram` and `compileAndReplayParProgram_valid`. -/
def buildFromExportPerChip (source : Generic.Source Fp) (entry : String)
    (groups : List (String × List String)) (exported : Execution.Export Fp)
    (pCfg : PerChipConfig := {}) :
    Except String (Σ id : String → Except String Nat, CompiledCertOfPerChip source entry id) := do
  let specialized ← Generic.specialize source [entry]
  let inlined ← Inlining.prepareChecked specialized.program specialized.valid.1
    specialized.inlineNames [entry]
  match hcp : Trace.compileAndReplayParProgram inlined.program inlined.valid.1 [entry]
      pCfg.config pCfg.perChipDegreeBudget pCfg.logBlowup pCfg.extDegree pCfg.isZk with
  | .error err => throw err
  | .ok cp =>
    let hvalid := (Trace.compileAndReplayParProgram_valid hcp).2
    let compiled : Optimized.GenericArtifact specialized :=
      ⟨inlined, cp.artifact, cp.artifact.config, hvalid⟩
    let ⟨id, cert⟩ ← buildFromCompiled specialized compiled groups exported
    return ⟨id, { cert, replays := cp.replays, maxChosenDegree := cp.maxChosenDegree }⟩

/-- The callable numbering of a per-chip certificate built by `buildFromExportPerChip` is
`buildIdOf` of the depth bytecode of the supplied execution export. -/
theorem buildFromExportPerChip_id {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    (h : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩) :
    id = buildIdOf (certBytecodeOf pc.cert ex) := by
  unfold buildFromExportPerChip at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i specialized _ inlined _ cp hcp res hbc
  rcases res with ⟨id', cert'⟩
  cases h
  exact buildFromCompiled_id hbc

/-- **A per-chip degree-budget certificate of `source` at `entry` with the exporter's grouping
plan**: compiles via `Aiur.Trace.compileAndReplayParProgram` under `pCfg`, preserves exact
per-chip population replays, groups via `exportSelection` and `singletonC2Profitable`, and
fails closed unless `checkPlanCertificate` and `Physical.Prepared.checkDepthPlan` pass. -/
def buildExportedOfPerChip (source : Generic.Source Fp) (entry : String)
    (groups : List (String × List String)) (pCfg : PerChipConfig := {}) :
    Except String (Σ id : String → Except String Nat, CompiledCertOfPerChip source entry id) := do
  let exported ← source.exportExecution [entry]
  buildFromExportPerChip source entry groups exported pCfg

/-- The callable numbering of a per-chip certificate built by `buildExportedOfPerChip` is
`buildIdOf` of the depth bytecode of the execution export. -/
theorem buildExportedOfPerChip_id {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    (h : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩) :
    ∃ ex, source.exportExecution [entry] = .ok ex ∧ id = buildIdOf (certBytecodeOf pc.cert ex) := by
  unfold buildExportedOfPerChip at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  rename_i ex hex
  exact ⟨ex, hex, buildFromExportPerChip_id h⟩

/-- Protocol v7 counterpart of `buildFromExportPerChip`: defaults to `PerChipConfig.v7`
(`logBlowup = 3`, `ExtVal5`) and fails closed unless `pCfg.isV7 = true`, preventing silent
fallback to historical `ExtVal3` / `logBlowup = 2` configs on v7 builds. -/
def buildFromExportPerChipV7 (source : Generic.Source Fp) (entry : String)
    (groups : List (String × List String)) (exported : Execution.Export Fp)
    (pCfg : PerChipConfig := PerChipConfig.v7) :
    Except String (Σ id : String → Except String Nat, CompiledCertOfPerChip source entry id) :=
  if pCfg.isV7 then
    buildFromExportPerChip source entry groups exported pCfg
  else
    .error s!"buildFromExportPerChipV7: expected Protocol v7 PerChipConfig (extDegree={Optimized.DegreeBudget.v7ExtDegree}, logBlowup>=3), got extDegree={pCfg.extDegree}, logBlowup={pCfg.logBlowup}"

theorem buildFromExportPerChipV7_spec {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    (h : buildFromExportPerChipV7 source entry groups ex pCfg = .ok ⟨id, pc⟩) :
    pCfg.isV7 = true ∧
      buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩ ∧
      id = buildIdOf (certBytecodeOf pc.cert ex) := by
  unfold buildFromExportPerChipV7 at h
  split at h
  · rename_i hv7
    exact ⟨hv7, h, buildFromExportPerChip_id h⟩
  · cases h

/-- Protocol v7 counterpart of `buildExportedOfPerChip`: defaults to `PerChipConfig.v7`
(`logBlowup = 3`, `ExtVal5`) and fails closed unless `pCfg.isV7 = true`. -/
def buildExportedOfPerChipV7 (source : Generic.Source Fp) (entry : String)
    (groups : List (String × List String)) (pCfg : PerChipConfig := PerChipConfig.v7) :
    Except String (Σ id : String → Except String Nat, CompiledCertOfPerChip source entry id) :=
  if pCfg.isV7 then
    buildExportedOfPerChip source entry groups pCfg
  else
    .error s!"buildExportedOfPerChipV7: expected Protocol v7 PerChipConfig (extDegree={Optimized.DegreeBudget.v7ExtDegree}, logBlowup>=3), got extDegree={pCfg.extDegree}, logBlowup={pCfg.logBlowup}"

theorem buildExportedOfPerChipV7_spec {source : Generic.Source Fp} {entry : String}
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    (h : buildExportedOfPerChipV7 source entry groups pCfg = .ok ⟨id, pc⟩) :
    pCfg.isV7 = true ∧
      buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩ ∧
      ∃ ex, source.exportExecution [entry] = .ok ex ∧ id = buildIdOf (certBytecodeOf pc.cert ex) := by
  unfold buildExportedOfPerChipV7 at h
  split at h
  · rename_i hv7
    exact ⟨hv7, h, buildExportedOfPerChip_id h⟩
  · cases h

/-! ## Certified Vectorized Compilations (`CompiledVectorizedCertOf`) -/

/-- **A certified horizontally vectorized compilation of `source` at `[entry]`**:
overlays certified `K`-lane vectorized ungrouped single chips (`entries`, `2 ≤ K ≤ 16`)
onto a certified grouped `CompiledCertOf source entry id`, failing closed unless
`VectorizedPlan.checkValidLanesCapped = true`. -/
structure CompiledVectorizedCertOf (source : Generic.Source Fp) (entry : String)
    (id : String → Except String Nat) where
  base : CompiledCertOf source entry id
  entries : List (Optimized.Vectorize.VectorizedSingle Fp)
  vplanChecked :
    (⟨base.plan, entries⟩ :
      Optimized.Vectorize.VectorizedPlan (Depth.system base.cfg base.prepared.system)
        id).checkValidLanesCapped = true

namespace CompiledVectorizedCertOf

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}

/-- The certified vectorized plan over `Depth.system vcert.base.cfg vcert.base.prepared.system`. -/
def vplan (vcert : CompiledVectorizedCertOf source entry id) :
    Optimized.Vectorize.VectorizedPlan (Depth.system vcert.base.cfg vcert.base.prepared.system) id :=
  ⟨vcert.base.plan, vcert.entries⟩

theorem validLanesCapped (vcert : CompiledVectorizedCertOf source entry id) :
    vcert.vplan.checkValidLanesCapped = true :=
  vcert.vplanChecked

theorem valid (vcert : CompiledVectorizedCertOf source entry id) :
    vcert.vplan.checkValid = true :=
  (Optimized.Vectorize.VectorizedPlan.checkValidLanesCapped_sound vcert.vplanChecked).1

/-- Build a `CompiledVectorizedCertOf` from a `CompiledCertOf` and explicit `(chipName, lanes)`
vectorization specifications, failing closed unless `VectorizedPlan.build` and
`checkValidLanesCapped` succeed. -/
def ofSpecs (cert : CompiledCertOf source entry id) (specs : List (String × Nat)) :
    Except String (CompiledVectorizedCertOf source entry id) := do
  let vp ← Optimized.Vectorize.VectorizedPlan.build cert.plan specs
  if h : (⟨cert.plan, vp.entries⟩ :
      Optimized.Vectorize.VectorizedPlan (Depth.system cert.cfg cert.prepared.system)
        id).checkValidLanesCapped = true then
    return { base := cert, entries := vp.entries, vplanChecked := h }
  else
    throw "CompiledVectorizedCertOf.ofSpecs: VectorizedPlan.checkValidLanesCapped failed"

end CompiledVectorizedCertOf

/-- **The verifying key of a compiled vectorized certificate**, failing closed unless `entry`
has callable number `entryIdx`, `keyOfVectorizedPlan` succeeds, and the key commits to fixed
traces. -/
def formalKeyOfVectorizedCertOf {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (vcert : CompiledVectorizedCertOf source entry id)
    (ex : Execution.Export Fp) (entryIdx : Nat) : Except String Key :=
  let bc := certBytecodeOf vcert.base ex
  if callableIndexOf bc entry = entryIdx then
    match keyOfVectorizedPlan bc (callableIndexOf bc) vcert.vplan with
    | .ok key =>
      if key.preprocessedCommit.isSome then .ok key
      else .error "the key commits to no fixed traces"
    | .error e => .error e
  else .error s!"{entry} is not callable {entryIdx}"

theorem formalKeyOfVectorizedCertOf_ok {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {vcert : CompiledVectorizedCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : Nat} {key : Key}
    (hk : formalKeyOfVectorizedCertOf vcert ex entryIdx = .ok key) :
    callableIndexOf (certBytecodeOf vcert.base ex) entry = entryIdx ∧
      keyOfVectorizedPlan (certBytecodeOf vcert.base ex)
        (callableIndexOf (certBytecodeOf vcert.base ex)) vcert.vplan = .ok key ∧
      key.preprocessedCommit.isSome = true := by
  unfold formalKeyOfVectorizedCertOf at hk
  dsimp only at hk
  split at hk
  · rename_i hentry
    split at hk
    · rename_i k hkp
      split at hk
      · rename_i hc
        cases hk
        exact ⟨hentry, hkp, hc⟩
      · cases hk
    · cases hk
  · cases hk

/-- The circuit inputs `formalKeyOfVectorizedCertOf` keys (`vectorizedPlanInputs`). -/
def vectorizedCertInputsOf {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (vcert : CompiledVectorizedCertOf source entry id)
    (ex : Execution.Export Fp) : Except String (List (CircuitInput Fp)) :=
  let bc := certBytecodeOf vcert.base ex
  vectorizedPlanInputs bc (callableIndexOf bc) vcert.vplan

/-- info: 'Ix.Cert.ProgramBridge.buildFromExportPerChipV7_spec' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildFromExportPerChipV7_spec

/-- info: 'Ix.Cert.ProgramBridge.buildExportedOfPerChipV7_spec' depends on axioms: [propext,
  Classical.choice,
  Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms buildExportedOfPerChipV7_spec

end Ix.Cert.ProgramBridge
