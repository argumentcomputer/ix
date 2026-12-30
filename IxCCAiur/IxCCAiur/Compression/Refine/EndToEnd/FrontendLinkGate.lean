import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxVM.PinChecks
import IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsCheck
import Ix.Cert.ProgramBridge.CompiledPackageChecks

/-! # The frontend per-chip link gate, as Lean functions

Frontend unfused per-chip counterpart of `IxCC.AiurBackend.ShippedLinkGate` for the four
`VerifyParams`-ABI frontend circuits (`verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`,
`verifyElabIxonLitePure`):

- `Config`: the per-circuit configuration (`rootName`, `rootAddr`, `fuelEraseMin`, `rowCap`,
  `bindSlope`, `bindSlack`, `ptrSlope`, `ptrSlack`, `profileRows`, `pCfg`);
- `front`, `link`: the certified front (`Driver.frontCertified`) and unfused certified link
  (`Driver.linkTypedWithEnv` with `inlineFuse := false`, `constFold := false`,
  `streamElim := false`, `certifiedLink := true`, `paramsEntry := true`);
- `checks`: the gate's runnable Boolean checks on a linked frontend program, its per-chip build,
  its verifying key, and its committed pins, each with a human-readable label;
- `ok`: their conjunction, the gate's verdict.

`FrontendLinkGateSound.lean` proves that `ok = true` discharges all Boolean hypotheses of the
per-chip `IxCCAiur.Frontend.CompiledDriverBridge` headlines (and the 124-bit
`verifyElabIxonLitePure` per-chip headline). This module imports only executable gate dependencies
so a CLI gate can import it directly without pulling in the soundness proof stack. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.FrontendLinkGate

/-! ## Canonical frontend root names and build configuration -/

/-- Canonical root name for `verifyParsePure`. -/
def parseRootName : String := "IxCCAiur.Frontend.verifyParsePure"

/-- Canonical root name for `verifyElabPure`. -/
def elabRootName : String := "IxCCAiur.Frontend.verifyElabPure"

/-- Canonical root name for `verifyElabStxPure`. -/
def elabStxRootName : String := "IxCCAiur.Frontend.verifyElabStxPure"

/-- Canonical root name for `verifyElabIxonLitePure`. -/
def elabIxonLiteRootName : String := "IxCCAiur.Frontend.verifyElabIxonLitePure"

/-- Link compression options shared across the four `VerifyParams`-ABI frontend circuits. -/
def compression : Driver.CompressionOptions :=
  { linkBlake3 := true, witnessIO := true, entryName := some "IxVM::verify_claim" }

/-- Default per-chip degree-budget build configuration matching `ShippedLinkGate.perChipConfig`. -/
def defaultPerChipConfig (ci : Driver.CertifiedFrontInputs) : Ix.Cert.ProgramBridge.PerChipConfig :=
  { config := ci.sched.aiurConfig
    perChipDegreeBudget := true
    logBlowup := 2
    extDegree := Aiur.Optimized.DegreeBudget.v6ExtDegree
    isZk := false }

/-- Entry index of the compiled frontend verifying key (`0`). -/
def entryIdx : Nat := 0

/-- Configuration of one unfused per-chip frontend link gate run. -/
structure Config where
  /-- Expected Lean root constant name (e.g. `elabIxonLiteRootName`). -/
  rootName : String
  /-- Expected Ixon content address of the root constant (`--expected-root-address`). -/
  rootAddr : IxCC.Ixon.Address
  /-- Fuel-erase floor passed to `Driver.linkTypedWithEnv` (at least `FuelErase.minFuel55Bound`). -/
  fuelEraseMin : Nat := FuelErase.minFuel55Bound
  /-- Verifier-enforced batch row cap (`rowCap ≤ 2^39`). -/
  rowCap : Nat := 2 ^ 39
  /-- Linear clock-bound slope of the linked intrinsic bindings (`BigBoundHookBelow`). -/
  bindSlope : Nat
  /-- Linear clock-bound slack of the linked intrinsic bindings (`BigBoundHookBelow`). -/
  bindSlack : Nat
  /-- Expected `activePtrEqSlope` of the linked program. -/
  ptrSlope : Nat
  /-- Expected `activePtrEqSlack` of the linked program. -/
  ptrSlack : Nat
  /-- Row profile passed to `Driver.linkTypedWithEnv` (`--profile-rows`, untrusted advice). -/
  profileRows : Std.HashMap String Nat := {}
  /-- Per-chip degree-budget build configuration passed to `buildExportedOfPerChip`. -/
  pCfg : Ix.Cert.ProgramBridge.PerChipConfig

/-! ## The frontend front and unfused link -/

/-- Certified auto-hints front for `cfg.rootName` on closure bytes, with front inputs `ci`
(`Driver.certifiedFrontInputs (some sched) { dictSpecFirst := true }`). -/
def front (cfg : Config) (bytes : ByteArray)
    (ci : Driver.CertifiedFrontInputs) : Except String Driver.Front :=
  Driver.frontAutoCertified bytes [cfg.rootName] ci.limits ci.noInlineAddrs ci.frontOpts

/-- Unfused certified frontend link on the front `fr`: `inlineFuse := false`, `constFold := false`,
`streamElim := false`, `certifiedLink := true`, `paramsEntry := true`, parameterized by
`cfg.fuelEraseMin` and `cfg.profileRows`. -/
def link (cfg : Config) (ci : Driver.CertifiedFrontInputs) (fr : Driver.Front) :
    Except String Driver.TypedLinked :=
  Driver.linkTypedWithEnv (some fr.input.env) fr.levels.src fr.levels.fir 0 ci.sched
    (inlineFuse := false) (partialEval := false) (fieldLower := false)
    (compression := compression) (fuelErase := true) (fuelEraseMin := cfg.fuelEraseMin)
    (deadFieldErase := true) (constFold := false) (partialEvalTargeted := false)
    (certifiedLink := true) (paramsEntry := true) (streamElim := false)
    (profileRows := cfg.profileRows)

/-! ## Fixed-source encoding and pins -/

/-- Canonical little-endian `u64` encoding of a fixed-table source (matching
`ShippedLinkGate.encodeFixedSource` and `IxCCAiur.Main`). -/
def encodeFixedSource (s : Ix.Cert.MultiStark.FixedTables.Source) : ByteArray := Id.run do
  let push (b : ByteArray) (n : Nat) : ByteArray :=
    (List.range 8).foldl (init := b) fun acc i => acc.push (UInt8.ofNat ((n >>> (8 * i)) % 256))
  let mut b := push ByteArray.empty s.tables.size
  for t in s.tables do
    b := push b t.size
    b := push b (t.getD 0 #[]).size
    for row in t do
      for cell in row do
        b := push b cell
  b := push b s.maps.size
  for (i, o) in s.maps do
    b := push b i
    b := push b o
  return b

/-- Canonical fixed-source bytes of a per-chip frontend build. -/
def sourceBytes {source : Aiur.Generic.Source Ix.Cert.MultiStark.Fp} {entry : String}
    {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip source entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) : ByteArray :=
  encodeFixedSource
    (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
      (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex))

/-- Committed package, digest pins, and optional certified-bindings allowlist compared against a
frontend per-chip link. -/
structure Pins where
  /-- Optional certified-bindings allowlist (`none` for theorem-only form, `some al` for
  driver form). -/
  allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist := none
  /-- Serialized `.ixa` package bytes. -/
  packageBytes : ByteArray
  /-- Pinned 32-byte BLAKE3 digest of `packageBytes`. -/
  pkgDigest : ByteArray
  /-- Pinned 32-byte BLAKE3 digest of `encodeKey key`. -/
  vkDigest : ByteArray

/-! ## The checks and verdict -/

/-- **The frontend link gate's checks** on configuration `cfg`, front `fr`, unfused link `l`,
per-chip build `pc` with execution export `ex`, verifying key `key`, and committed pins `pins`. -/
def checks (cfg : Config) (fr : Driver.Front) (l : Driver.TypedLinked)
    {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) (key : Cryptix.CertiFRI.P3.Wire.Key)
    (pins : Pins) : List (String × Bool) :=
  let fir := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let plan := l.bigNatPlan
  let ptrSlope := CertifiedBuild.activePtrEqSlope fir cert l.resolvedSched plan
  let ptrSlack := CertifiedBuild.activePtrEqSlack fir cert l.resolvedSched plan
  let vkBytes := Cryptix.CertiFRI.P3.Wire.encodeKey key
  let bc := Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex
  let fixedSrc := Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val bc
  let sys? := key.toPinnedSystem
  let fnCount := pc.cert.compiled.inlined.program.functions.length
  let maxExpand := pc.cert.compiled.inlined.maxExpandDepth
  let rom := IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
    pc.cert.specialized.program.enums ptrSlope cfg.rowCap
  [ ("front: no temporary roots (userFir = levels.fir)", fr.origRootCount.isNone),
    ("hGate: mandatoryOk (unfused, at the pinned root address)",
      (CertifiedBuild.evaluateCertifiedCutoverChecks l cfg.fuelEraseMin false 0
        (some fr) pins.allowlist? cfg.rootName false false false false
        (some cfg.rootAddr)).mandatoryOk),
    ("dead-jp-erase: 0 join points erased", l.deadJpsErased == 0),
    ("hPtrEq: checkActivePtrEqCtorBounded",
      CertifiedBuild.checkActivePtrEqCtorBounded fir cert l.resolvedSched plan),
    (s!"ptrSlope: activePtrEqSlope = {cfg.ptrSlope} (got {ptrSlope})", ptrSlope == cfg.ptrSlope),
    (s!"ptrSlack: activePtrEqSlack = {cfg.ptrSlack} (got {ptrSlack})", ptrSlack == cfg.ptrSlack),
    ("hsys: toPinnedSystem", sys?.isSome),
    ("hdec: decodeKey (encodeKey key) re-encodes to the same bytes",
      match Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes with
      | some k => (Cryptix.CertiFRI.P3.Wire.encodeKey k).data == vkBytes.data
      | none => false),
    ("hkey: Pinned.keyOk", Ix.Cert.MultiStark.Pinned.keyOk key),
    ("hbase: Pinned.keyedBaseOk", Ix.Cert.MultiStark.Pinned.keyedBaseOk key),
    ("hplain: Pinned.keyedPlainOk", Ix.Cert.MultiStark.Pinned.keyedPlainOk key),
    ("hfixed: Pinned.noFixedOk = false", !Ix.Cert.MultiStark.Pinned.noFixedOk key),
    ("hroot: rootChecksFields8B",
      IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert
        (Ix.Cert.IxVMBridge.callableIndexFast bc) entryIdx),
    ("package bytes = encoding of this link's per-chip certificate",
      Ix.Cert.ProgramBridge.checkCompiledIxVMPackageBytesPerChip pc ex pins.packageBytes),
    ("hpin: checkCompiledIxVMKeyPinPerChip",
      Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex pins.packageBytes vkBytes
        (sourceBytes pc ex) pins.pkgDigest pins.vkDigest),
    ("hT: fixedTraceOk (fixedTraceOkExec, equal by fixedTraceOkExec_eq)",
      match sys? with
      | some sys => Ix.Cert.MultiStark.FixedTables.fixedTraceOkExec sys
          (Ix.Cert.MultiStark.FixedTables.fixedTrace sys fixedSrc.fixedTables)
      | none => false),
    ("hDepthCap: groupedCallDepth ≤ natLimit",
      decide (CertifiedBuild.groupedCallDepthVal cfg.rowCap fnCount maxExpand ≤ Lower.natLimit)),
    ("hHfuel: checkStaticHfuelParametric",
      CertifiedBuild.checkStaticHfuelParametric false cfg.rowCap cfg.fuelEraseMin
        fnCount maxExpand cfg.bindSlope cfg.bindSlack ptrSlope ptrSlack rom 0),
    ("hBound: FrontendBindings.checkFrontendLinked",
      IxCC.AiurBackend.FrontendBindings.checkFrontendLinked l),
    ("hBoundSlopeSlack: (63 ≤ bindSlope ∧ 73 ≤ bindSlack) ∨ 136 ≤ bindSlack",
      decide ((63 ≤ cfg.bindSlope ∧ 73 ≤ cfg.bindSlack) ∨ 136 ≤ cfg.bindSlack)),
    ("hbl, hqn, hqpow: logBlowup 2, numQueries ≥ 128, queryPowBits 20",
      key.params.logBlowup == 2 && decide (128 ≤ key.params.numQueries) &&
        key.params.queryPowBits == 20) ]

/-- All checks of a list hold. -/
def allHold (cs : List (String × Bool)) : Bool := cs.all (·.2)

/-- **The frontend gate's verdict**: every check of `checks` holds. -/
def ok (cfg : Config) (fr : Driver.Front) (l : Driver.TypedLinked)
    {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) (key : Cryptix.CertiFRI.P3.Wire.Key)
    (pins : Pins) : Bool :=
  allHold (checks cfg fr l pc ex key pins)

end IxCC.AiurBackend.FrontendLinkGate
