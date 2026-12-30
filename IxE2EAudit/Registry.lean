import IxE2EAudit.Core
import Ix.Ledger.AcceptPaths

set_option autoImplicit false

/-! # Closed `.release` Capstone Registry (`IxE2EAudit.Registry`)

Central registry of all **16** audited `.release` capstone theorems across `ix-ck`, `ix-cc`,
`ix-cc-argument`, `ix-nn`, and `ix` — **16/16 `.strictProved`** with ZERO `.plannedSlot`,
ZERO `.baselineRatchet`, and ZERO waivers!

Kept lightweight (declaring `Name` constants rather than importing heavy proof trees) so
the `e2e-statement-lock` CLI binary stays small, links without Rust FFI, and inspects
the live compiled `.olean` kernel environment via `Lean.importModules`. -/

namespace IxE2EAudit.Registry

open Lean
open Ix.Audit.E2ELock

/-- Pinned specification digests from `IxCK.Kernel.Audit.StatementLock` (canonical
`ClosureManifest.constBytes` + inductive constructors hashed via `sha256Hex`). -/
def kernelCoreSpecPins : Array SpecHashPin := #[
  { declName := `Ix.Kernel.SetTheory
    expectedSha256 := "64f1f403aeeeb702a6de556695b7a9f0c192fc2d2d03f078bb1a923d82c7a5a8" },
  { declName := `Ix.Kernel.Denotes
    expectedSha256 := "2eb7c894b5cc8bc5429b63b0d288abc7916efca7e0f0fe5d41744e9bdf0bafd3" },
  { declName := `Ix.Kernel.Model
    expectedSha256 := "bf83dabc14cd1efb8e84ae665d176161b2c19ad915999dd5be230398f8ee2f0a" },
  { declName := `Ix.Kernel.Consistent
    expectedSha256 := "c789eb80a7aaa034d681d6b2bbf65dcb1e0b2d4ae3697fd6bbdfe23753687075" }
]

/-- Canonical `ClosureManifest.sha256Hex` verifier & V10 spec pins (detects any silent
weakening or AST drift in the pinned verifiers or V10 policy/QROM definitions). -/
def checkDeclsPin : SpecHashPin :=
  { declName := `Ix.Kernel.Cached.checkDecls
    expectedSha256 := "fcf32858c15ce23b5fa46324f10afb42476ad59191eabdecf099a4409f1285ed" }

def checkBytesStrictPin : SpecHashPin :=
  { declName := `Ix.Kernel.Admission.checkBytesStrict
    expectedSha256 := "6457d1353eba5c0b1fe4fcb70b54ba61e07c67b36f174fba744b7b382bacbdc5" }

def verifyCellsGroundedPin : SpecHashPin :=
  { declName := `IxCC.Exe.Cert.verifyCellsExeBytesGrounded
    expectedSha256 := "6c20b8af816906a6b45f27eb970e03e8771f2e363fd62905419b47312ce2a416" }

def verifyCellsGroundedBytesPin : SpecHashPin :=
  { declName := `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes
    expectedSha256 := "f4c5d44e65d287039e8bd19e3c9a9b7755b107193951fe45cecf279124ac5cf4" }

def verifyCellsGroundedBytesV4Pin : SpecHashPin :=
  { declName := `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4
    expectedSha256 := "aa26079353e7133a5ae15ba826af03e18b9ceac751ec3329f2965cf800464cef" }

def ep1BridgeCellsVerifyPin : SpecHashPin :=
  { declName := `IxCC.Correct.Ep1Bridge.Cells.verify
    expectedSha256 := "f1cf6b21e333fe0bfd74886a9e9617b2290d8fca8d4ea0e0238b051f17694760" }

def v10BundleSpecPins : Array SpecHashPin := #[
  { declName := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    expectedSha256 := "cb6f45df67594d7563d9aabb465f9c34176c7ecd4fd7e968a5705043222178aa" },
  { declName := `IxCC.Argument.V10.ExeArgPolicy.Satisfied
    expectedSha256 := "4b7e7fcaa4489d7855a0d546ee22b3528f7bb79faf13ac7fc056546f14482e25" }
]

def v10QromSpecPin : SpecHashPin :=
  { declName := `IxCC.Argument.V10.Qrom128HashOnly
    expectedSha256 := "0c7663bb3c8309c081d33808a88da2f9a8050d03d483d6ca5404d1bd3bd90871" }

def verifyCellsCoreGroundedPin : SpecHashPin :=
  { declName := `IxCC.Argument.V10.verifyCellsCoreGrounded
    expectedSha256 := "2fdf86ad0e26e854dc6844d0bc4456be73d65fb582c9253ca1d59a6e089bc107" }

def compileAndFinalizePin : SpecHashPin :=
  { declName := `Ix.CompileM.compileAndFinalize
    expectedSha256 := "62f4dd8f9511b041b84ddd323e07fe52bb68edebb56623f741eae4cf3f841c14" }

def verifyElabV1SpecPins : Array SpecHashPin := #[
  { declName := `Ix.Frontend.VerifyElabV1.verifyPairedElabV1
    expectedSha256 := "4ffc6663a0abe1de14c4d302b482df006329116e3c1fa1adbea216bdbfcef007" },
  { declName := `Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1
    expectedSha256 := "de8a7fc3c48b03190f94e1b80b06cab4cfd1edc72621881f7ecde06c001cff3b" },
  { declName := `Ix.Frontend.VerifyElabV1.validatePairedContextV1
    expectedSha256 := "0c72234d4212106732b90d7ef6561c25116de9c8e5e24548bee9ca467a2e0c35" }
]

def v7OuterQromSpecPins : Array SpecHashPin := #[
  { declName := `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
    expectedSha256 := "40402ac61cd333c629f36d9443191b88c247b179b08fad38f8f70b6226104383" },
  { declName := `Ix.Cert.MultiStark.OuterZkCompiled.V7ZkRomHvzkGuarantee
    expectedSha256 := "9aef521f970bcf5025275d6c80c8bdbe35c8b13e89ae718acf087e5d4d1ccd54" },
  { declName := `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk
    expectedSha256 := "5a5ae0fd8127b5ab4a94c360ecacf1555aa212dd956df6ea3085141948c6333a" }
]

def ixnnE909SpecPins : Array SpecHashPin := #[
  { declName := `IxCC.Recheck.BinaryCert.FpContract
    expectedSha256 := "6b0df18d87e4d0acb8d16a8f61c476cc94b87a2d16ceb1d9c296d9eea89b63c0" },
  { declName := `IxNN.ElfEmit.ixnnModelClaimRoot
    expectedSha256 := "4c3f0c04d51d037c067e19bf657e30bb21c264d76fb91af5e1d93754b94b54dc" }
]

/-- All 16 `.release` capstone audit policies — **16/16 `.strictProved`**! -/
def releasePolicies : Array PremisePolicy := #[
  -- =========================================================================
  -- 1. `IxCK` Certified Kernel Core (`R61`, `R62`, `R63`, `R67`) — STRICT PROVED
  -- =========================================================================
  { id := "R61-R62-model_exists"
    ledgerIds := #["R61", "R62"]
    thmName := `Ix.Kernel.model_exists
    verifyFn := `Ix.Kernel.Cached.checkDecls
    returnShape := .exceptOk
    pinnedArgs := #[
      { argIndex := 1, allowedConsts := #[`Ix.Kernel.CheckMode.verified] },
      { argIndex := 4, allowedConsts := #[`IxE2EAudit.NonVacuity.defaultKernelFoldConfig] }
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `Ix.Kernel.Mode,
      `Ix.Kernel.Role,
      `Ix.Kernel.Evidence,
      `Ix.Kernel.Key,
      `Ix.Kernel.Expr,
      `Ix.Kernel.Declaration,
      `Ix.Kernel.Env
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    requiredAnchors := #[`Ix.Kernel.Model]
    requireNonVac := `IxE2EAudit.NonVacuity.checkDecls_nonvacuous
    nonVacKind := .positiveAccept
    specHashPins := kernelCoreSpecPins.push checkDeclsPin
    phase := .strictProved },

  { id := "R61-R62-model_exists_cfg"
    ledgerIds := #["R61", "R62"]
    thmName := `Ix.Kernel.model_exists_cfg
    verifyFn := `Ix.Kernel.Cached.checkDecls
    returnShape := .exceptOk
    pinnedArgs := #[
      { argIndex := 1, allowedConsts := #[`Ix.Kernel.CheckMode.verified] }
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `Ix.Kernel.Mode,
      `Ix.Kernel.Role,
      `Ix.Kernel.Evidence,
      `Ix.Kernel.Key,
      `Ix.Kernel.Expr,
      `Ix.Kernel.Declaration,
      `Ix.Kernel.Cached.FoldConfig,
      `Ix.Kernel.Env
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    requiredAnchors := #[`Ix.Kernel.Model]
    requireNonVac := `IxE2EAudit.NonVacuity.checkDecls_cfg_nonvacuous
    nonVacKind := .positiveAccept
    specHashPins := kernelCoreSpecPins.push checkDeclsPin
    phase := .strictProved },

  { id := "R63-R67-checkBytesStrict_no_empty_type"
    ledgerIds := #["R63", "R67"]
    thmName := `Ix.Kernel.Admission.checkBytesStrict_no_empty_type
    verifyFn := `Ix.Kernel.Admission.checkBytesStrict
    returnShape := .exceptOk
    allowTypeCarrier := true
    allowPureDataArrows := true
    allowedDataTypes := #[
      `Ix.Kernel.Admission.RolePins,
      `ByteArray,
      `Address,
      `Ix.Kernel.Admission.Binding,
      `Ix.Kernel.Admission.Limits,
      `Ix.Kernel.ConstRef,
      `Ix.Kernel.ReducibilityHint,
      `Ix.Kernel.Env,
      `Ix.Kernel.Mode
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[`Ix.Kernel.Denotes]
    requiredAnchors := #[`Ix.Kernel.Model, `Ix.Kernel.Denotes]
    requireNonVac := `IxE2EAudit.NonVacuity.checkBytesStrict_companion_witness
    nonVacKind := .pendingPositiveWitness "checkBytesStrict unfolds committed preludeFor; rejection witness verified in-kernel while full positive-accept witness awaits fast committed-prelude proof"
    specHashPins := kernelCoreSpecPins.push checkBytesStrictPin
    phase := .strictProved },

  { id := "R63-R67-checkBytesStrict_has_model"
    ledgerIds := #["R63", "R67"]
    thmName := `Ix.Kernel.Admission.checkBytesStrict_has_model
    verifyFn := `Ix.Kernel.Admission.checkBytesStrict
    returnShape := .exceptOk
    allowTypeCarrier := true
    allowPureDataArrows := true
    allowedDataTypes := #[
      `Ix.Kernel.Admission.RolePins,
      `ByteArray,
      `Address,
      `Ix.Kernel.Admission.Binding,
      `Ix.Kernel.Admission.Limits,
      `Ix.Kernel.ConstRef,
      `Ix.Kernel.ReducibilityHint,
      `Ix.Kernel.Env,
      `Ix.Kernel.Mode
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    requiredAnchors := #[`Ix.Kernel.Model]
    requireNonVac := `IxE2EAudit.NonVacuity.checkBytesStrict_companion_witness
    nonVacKind := .pendingPositiveWitness "checkBytesStrict unfolds committed preludeFor; rejection witness verified in-kernel while full positive-accept witness awaits fast committed-prelude proof"
    specHashPins := kernelCoreSpecPins.push checkBytesStrictPin
    phase := .strictProved },

  -- =========================================================================
  -- 2. `IxCC` Mode 0x03 & 0x04 Grounded ELF Capstones (`R72`, `R73`, `R75`) — STRICT PROVED
  -- =========================================================================
  { id := "R72-R75-cellsGrounded_shipped"
    ledgerIds := #["R72", "R75"]
    thmName := `IxCC.Correct.cellsGrounded_shipped_sound_unconditional
    verifyFn := `IxCC.Exe.Cert.verifyCellsExeBytesGrounded
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `IxCC.Exe.Cert.modeCellsGrounded,
      `IxCC.Exe.Cert.cellsGroundedPolicy
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `ByteArray,
      `Ix.Kernel.Admission.Limits,
      `IxCC.Rt.Rc.Array.ListLayout,
      `IxCC.Exe.Cert.VerifiedCellsExeGrounded
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.Ixon.Address.blake3Pure,
      `IxCC.X86.Exe.Process.ArgsOk,
      `IxCC.Correct.LoadedFile,
      `IxCC.Correct.FileTrace,
      `IxCC.Correct.FileRun,
      `IxCC.Correct.exitStatus,
      `Not.IxCC.Correct.Writable
    ]
    requiredAnchors := #[`IxCC.Correct.Admits, `IxCC.Correct.Tier2]
    requireNonVac := `IxE2EAudit.NonVacuity.cellsGrounded_companion_witness
    nonVacKind := .pendingPositiveWitness "live Mode-0x03 ELF acceptance verified by PC06 (`verifyConcreteE909Conjunct3NonVacuity`); pure-kernel ByteArray acceptance witness not yet constructed"
    specHashPins := kernelCoreSpecPins.push verifyCellsGroundedPin
    phase := .strictProved },

  { id := "R73-R75-cellsGrounded_stdin"
    ledgerIds := #["R73", "R75"]
    thmName := `IxCC.Correct.correctCellsGroundedShippedStdin_unconditional
    verifyFn := `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `IxCC.Exe.Cert.modeCellsGrounded,
      `IxCC.Exe.Cert.cellsGroundedPolicy
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `ByteArray,
      `Ix.Kernel.Admission.Limits,
      `IxCC.Rt.Rc.Array.ListLayout,
      `IxCC.Exe.Cert.VerifiedCellsExeGroundedBytes
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.X86.Exe.Process.ArgsOk,
      `IxCC.Correct.LoadedFile,
      `IxCC.Correct.FileTrace,
      `IxCC.Correct.FileRun,
      `IxCC.Correct.exitStatus,
      `Not.IxCC.Correct.Writable
    ]
    requiredAnchors := #[`IxCC.Correct.Tier1Stdin, `IxCC.Correct.Tier2]
    requireNonVac := `IxE2EAudit.NonVacuity.cellsGroundedStdin_companion_witness
    nonVacKind := .pendingPositiveWitness "compiled Mode-0x03 --stdin ELF pure-kernel acceptance witness not yet constructed"
    specHashPins := kernelCoreSpecPins.push verifyCellsGroundedBytesPin
    phase := .strictProved },

  { id := "R73-V4-cellsGrounded_stdin_v4"
    ledgerIds := #["R73", "R75"]
    thmName := `IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional
    verifyFn := `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `IxCC.Exe.Cert.cellsGroundedPolicy
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `ByteArray,
      `Ix.Kernel.Admission.Limits,
      `IxCC.Rt.Rc.Array.ListLayout,
      `IxCC.Exe.Cert.VerifiedCellsExeGroundedBytesV4
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.X86.Exe.Process.ArgsOk,
      `IxCC.Correct.LoadedFile,
      `IxCC.Correct.FileTrace,
      `IxCC.Correct.FileRun,
      `IxCC.Correct.exitStatus,
      `Not.IxCC.Correct.Writable
    ]
    requiredAnchors := #[`IxCC.Correct.Tier1Stdin, `IxCC.Correct.Tier2]
    requireNonVac := `IxE2EAudit.NonVacuity.cellsGroundedStdinV4_companion_witness
    nonVacKind := .pendingPositiveWitness "compiled Mode-0x04 --stdin ELF pure-kernel acceptance witness not yet constructed"
    specHashPins := kernelCoreSpecPins.push verifyCellsGroundedBytesV4Pin
    phase := .strictProved },

  { id := "R79-R80-ep1Bridge_cells_verify"
    ledgerIds := #["R79", "R80"]
    thmName := `IxCC.Correct.Ep1Bridge.Cells.verify_sound
    verifyFn := `IxCC.Correct.Ep1Bridge.Cells.verify
    returnShape := .optionSome
    pinnedBodyConsts := #[
      `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `IxCC.Correct.Ep1Bridge.Pins,
      `ByteArray,
      `Ix.Kernel.Admission.Limits,
      `IxCC.Correct.Ep1Bridge.Cells.Checked
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.X86.Exe.Process.ArgsOk,
      `IxCC.Correct.LoadedFile,
      `IxCC.Correct.FileTrace,
      `IxCC.Correct.FileRun,
      `IxCC.Correct.exitStatus,
      `IxCC.Correct.stdout,
      `Not.IxCC.Correct.Writable
    ]
    requiredAnchors := #[`IxCC.Correct.Tier2, `Ix.Kernel.Denotes]
    requireNonVac := `IxE2EAudit.NonVacuity.ep1BridgeCells_companion_witness
    nonVacKind := .pendingPositiveWitness "compiled EP1 Route-D ELF + theorem-closure pure-kernel acceptance witness not yet constructed"
    specHashPins := kernelCoreSpecPins.push ep1BridgeCellsVerifyPin
    phase := .strictProved },

  -- =========================================================================
  -- 3. `IxCCArgument` `Ix 1.0` Argument-Carrying Executable Capstones (`E9 09`) — STRICT PROVED
  -- =========================================================================
  { id := "V10ExeArgument-BundleSpec"
    ledgerIds := #["R72", "R79", "R80"]
    thmName := `IxCC.Argument.V10.verifyV10ExeArgumentBundle_ok_spec
    verifyFn := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1,
      `Ix.Cert.V7.V7Header.decode,
      `IxCC.CompileClaimV1.ofClaimBytes,
      `IxCC.Argument.V10.verifyV7StarkPayload,
      `Cryptix.CertiFRI.Stark.verifyTensor
    ]
    allowTypeCarrier := false
    allowedDataTypes := #[
      `ByteArray,
      `Nat,
      `IxCC.Argument.V10.ExeArgPolicy,
      `IxCC.Recheck.BinaryCert.CtArtifact,
      `IxCC.Argument.V10.VerifiedV10Bundle
    ]
    allowedInsts := #[]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.Recheck.BinaryCert.UnifiedPayloadV1.ctVerified,
      `IxCC.Argument.V10.ExeArgPolicy.requireSeccomp,
      `IxCC.Argument.V10.ExeArgPolicy.requireCt,
      `IxCC.Argument.V10.ExeArgPolicy.requireZk
    ]
    requiredAnchors := #[`IxCC.Argument.V10.verifyV7StarkPayload, `IxCC.Argument.V10.ExeArgPolicy.Satisfied]
    requireNonVac := `IxE2EAudit.NonVacuity.v10_exe_argument_bundle_nonvacuous
    nonVacKind := .pendingPositiveWitness "in-kernel accepting CertiFRI v7 Multi-STARK proof witness for verifyV10ExeArgumentBundle not yet constructed"
    specHashPins := v10BundleSpecPins
    phase := .strictProved },

  { id := "V10ExeArgument-Capstone"
    ledgerIds := #["R72", "R79", "R80"]
    thmName := `IxCC.Argument.V10.v10_exe_argument_capstone
    verifyFn := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1,
      `Ix.Cert.V7.V7Header.decode,
      `IxCC.CompileClaimV1.ofClaimBytes,
      `IxCC.Argument.V10.verifyV7StarkPayload,
      `Cryptix.CertiFRI.Stark.verifyTensor
    ]
    allowTypeCarrier := false
    allowedDataTypes := #[
      `ByteArray,
      `Nat,
      `IxCC.Argument.V10.ExeArgPolicy,
      `IxCC.Recheck.BinaryCert.CtArtifact,
      `IxCC.Argument.V10.VerifiedV10Bundle
    ]
    allowedInsts := #[]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.Recheck.BinaryCert.UnifiedPayloadV1.ctVerified,
      `IxCC.Argument.V10.ExeArgPolicy.requireSeccomp,
      `IxCC.Argument.V10.ExeArgPolicy.requireCt,
      `IxCC.Argument.V10.ExeArgPolicy.requireZk
    ]
    requiredAnchors := #[`IxCC.Argument.V10.verifyV7StarkPayload, `IxCC.Argument.V10.ExeArgPolicy.Satisfied]
    requireNonVac := `IxE2EAudit.NonVacuity.v10_exe_argument_capstone_nonvacuous
    nonVacKind := .pendingPositiveWitness "verifyCellsCoreGrounded positively witnessed on live E9 09 ELF in PC06 (`v10_conjunct3_e909_nonvacuous`); in-kernel accepting CertiFRI v7 Multi-STARK proof witness for verifyV10ExeArgumentBundle not yet constructed"
    specHashPins := ((kernelCoreSpecPins ++ v10BundleSpecPins).push v10QromSpecPin).push verifyCellsCoreGroundedPin
    phase := .strictProved },

  -- =========================================================================
  -- 4. Wave 5B.2 Closure Capstones (`R56`, `R24`/`R26`, `R27`/`R28`/`R30`/`R79`/`R80`) — STRICT PROVED
  -- =========================================================================
  { id := "W5B2-R56-compileWritten_sound_live"
    ledgerIds := #["R56"]
    thmName := `Ix.Cert.compileWritten_sound_live
    verifyFn := `Ix.CompileM.compileAndFinalize
    returnShape := .ioExceptOkProdDone
    pinnedArgs := #[
      { argIndex := 3, allowedConsts := #[``Bool.false] },
      { argIndex := 7, allowedConsts := #[``Bool.true] },
      { argIndex := 9, allowedConsts := #[`Ix.CompileM.BinderDataMode.inline] }
    ]
    pinnedBodyConsts := #[
      `Ix.CompileM.compileCertified,
      `Ix.CompileM.validateFinalized,
      `Ix.CompileM.LiveChecks.checkDecodedRoundTrip,
      `Ixon.serEnvWithCircuitMeta
    ]
    allowTypeCarrier := true
    allowPureDataArrows := true
    allowedDataTypes := #[
      `Lean.Environment,
      `Lean.Name,
      `Lean.ConstantInfo,
      `Nat,
      `String,
      `Bool,
      `ByteArray,
      `Unit,
      `PUnit,
      `EIO,
      `IO.Error,
      `IO.RealWorld,
      `ST.Internal.Void,
      `EST.Out,
      `Except,
      `Ixon.Env,
      `Ix.Compile.BinderData.Report,
      `Ix.CompileM.ModeChecker,
      `Ix.Kernel.Admission.Limits,
      `Ix.CompileM.CertifiedOut,
      `Ixon.CircuitMeta,
      `Ix.Name
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[
      `Ix.Cert.AliasFiberCollapsed,
      `Std.HashMap.get?,
      `Std.HashMap.contains,
      `Std.HashMap.isEmpty,
      `Ix.Cert.recordAt,
      `Ne.Ix.Cert.ownerOf,
      `Array.contains,
      `Ix.Cert.GroundEdge,
      `GetElem?.getElem?,
      `Option.isSome,
      `Ix.LeanIngress.ingressName,
      `Ix.RoleEvidence.quotientBundle,
      `Ix.LeanIngress.QRepAt,
      `Ix.LeanIngress.BundleOnly,
      `Ix.LeanIngress.evAddr,
      `Ix.Cert.readingAt,
      `Ne.Ix.Cert.quotientKey,
      `Ix.Kernel.Key.isCompilerTrust,
      `Ixon.Env.roleBinding,
      `Ix.CompileM.CertifiedOut.annotated,
      `Ixon.CircuitGuessMeta.compAddr
    ]
    requiredAnchors := #[`Ix.Cert.WrittenBytesSpecAt, `Ix.Cert.EnvWireEq, `Ix.Cert.IxonCommutesCovering]
    requireNonVac := `IxE2EAudit.NonVacuity.compileWritten_companion_witness
    nonVacKind := .pendingPositiveWitness "live compileAndFinalize execution verified by PC06; IO/Lean.Environment primitives are opaque to pure-kernel reduction"
    specHashPins := kernelCoreSpecPins.push compileAndFinalizePin
    phase := .strictProved },

  { id := "W5B2-R26-elab_proof_e2e"
    ledgerIds := #["R24", "R26"]
    thmName := `Ix.Cert.Frontend.verifyElabProof_e2e_sound
    verifyFn := `Ix.Frontend.VerifyElabV1.verifyPairedElabV1
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1,
      `Ix.Frontend.VerifyElabV1.validatePairedContextV1,
      `Ix.Frontend.VerifyElabV1.validateImportBundleV1,
      `Ix.Frontend.Circuit.IxonLiteV6.compileClosedEnvV6,
      `Ix.Frontend.ImportManifest.checkDefense4ModuleSyntax,
      `Ix.Frontend.ImportManifest.checkDefense5NoSorryUnsafePartial
    ]
    allowTypeCarrier := false
    allowedDataTypes := #[
      `ByteArray,
      `UInt8,
      `Ix.Name,
      `AddressV1,
      `Ixon.Univ,
      `Ix.Frontend.VerifyElabV1.ImportBundleV1,
      `Ix.Frontend.ImportManifest.SurfaceMatchArm,
      `Ix.Frontend.VerifyElabV1.PairedElabLinkV1
    ]
    allowedInsts := #[]
    allowedHyps := #[]
    allowedConclHyps := #[
      `Ix.ClaimV1.ElabClaimV1.importsAddr,
      `Ix.ClaimV1.ElabClaimV1.syntaxAddr,
      `Ix.ClaimV1.ClaimContextV1.axioms,
      `Ix.Frontend.VerifyElabV1.VerifiedElabV1.roleTableDigest?,
      `Option.none,
      `Option.some
    ]
    requiredAnchors := #[`Ix.Cert.Frontend.StandaloneElabSpec, `Ix.Cert.Frontend.PairedContextValid]
    requireNonVac := `IxE2EAudit.NonVacuity.verifyElabProof_companion_witness
    nonVacKind := .pendingPositiveWitness "live verifyPairedElabV1 acceptance verified by Tests/Ix/ElabPollackTests.lean; partial parser/elaborator definitions are opaque to pure-kernel reduction"
    specHashPins := verifyElabV1SpecPins
    phase := .strictProved },

  { id := "W5B2-R28-R30-v7_outer_qrom128"
    ledgerIds := #["R27", "R28", "R30", "R79", "R80"]
    thmName := `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_accept_guards
    verifyFn := `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `Ix.Cert.Whir.BoundVerifier.defaultBoundHop4Backend,
      `Ix.Cert.Whir.PinnedAggrV7Program.ofVkDigest64?,
      `Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes,
      `Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4Transparent,
      `Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4Zk
    ]
    allowTypeCarrier := false
    allowedDataTypes := #[
      `ByteArray,
      `Ix.Cert.Whir.WhirEnvelopeHeaderV2
    ]
    allowedInsts := #[]
    allowedHyps := #[]
    allowedConclHyps := #[
      `Ix.Cert.Whir.WhirEnvelopeHeaderV2.zk
    ]
    requiredAnchors := #[
      `Ix.Cert.Whir.WhirEnvelopeHeaderV2.decode,
      `Ix.Cert.Whir.isPinnedAggrV7Vk64,
      `Ix.Cert.MultiStark.V7PureVerifier.v7ClaimDigest64OfBytes,
      `Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4TransparentForWhirVerWith,
      `Cryptix.CertiWHIR.Hop4Air.verifyBoundHop4ZkForWhirVerWith
    ]
    requireNonVac := `IxE2EAudit.NonVacuity.v7_outer_qrom128_companion_witness
    nonVacKind := .pendingPositiveWitness "in-kernel accepting Option D2 CertiWHIR v2 (F9 04 / F9 05) proof witness for verifyBoundWhirEnvelopeV2Bytes not yet constructed (strict cap, pinned-VK binding, and fixedRootVkOk verified in-kernel)"
    specHashPins := v7OuterQromSpecPins
    phase := .strictProved },

  -- =========================================================================
  -- 5. Wave 5D `IxNN` `E9 09` (`fpContract = 0x01`) Capstones — STRICT PROVED
  -- =========================================================================
  { id := "W5D-IxNN-E909-BatchThreadChunkInvariant"
    ledgerIds := #["R72", "R79"]
    thmName := `IxNN.Cert.batchThreadChunkInvariant_e909_capstone
    verifyFn := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1,
      `Ix.Cert.V7.V7Header.decode,
      `IxCC.CompileClaimV1.ofClaimBytes,
      `IxCC.Argument.V10.verifyV7StarkPayload,
      `Cryptix.CertiFRI.Stark.verifyTensor
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `ByteArray,
      `Nat,
      `IxCC.Argument.V10.ExeArgPolicy,
      `IxCC.Recheck.BinaryCert.CtArtifact,
      `IxCC.Argument.V10.VerifiedV10Bundle
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.Argument.V10.ExeArgPolicy.requireSeccomp,
      `IxCC.Argument.V10.ExeArgPolicy.requireCt,
      `IxCC.Argument.V10.ExeArgPolicy.requireZk,
      `IxCC.Recheck.BinaryCert.UnifiedPayloadV1.fpContract,
      `IxCC.Argument.V10.verifyCellsCoreGrounded,
      `IxNN.WeightsShapeOk,
      `IxCC.Sys.Thread.ParSystem.TerminatesIn,
      `IxCC.Sys.Thread.ParSystem.Completes,
      `IxCC.X86.Spec.TsoReadOnly.AllDrained,
      `IxCC.Sys.Thread.MemAgreeOn,
      `Forall
    ]
    allowConclDomainCarriers := true
    allowDisconnectedConclForalls := true
    requiredAnchors := #[`IxCC.Argument.V10.verifyV7StarkPayload, `IxCC.Argument.V10.verifyCellsCoreGrounded]
    requireNonVac := `IxE2EAudit.NonVacuity.ixnn_batchThreadChunkInvariant_nonvacuous
    nonVacKind := .pendingPositiveWitness "in-kernel accepting CertiFRI v7 Multi-STARK proof witness for verifyV10ExeArgumentBundle not yet constructed (concrete 2-config forwardConfigured witness verified in-kernel)"
    specHashPins := (kernelCoreSpecPins ++ v10BundleSpecPins ++ ixnnE909SpecPins).push verifyCellsCoreGroundedPin
    phase := .strictProved },

  { id := "W5D-IxNN-E909-WholeNetFiniteNoNaN"
    ledgerIds := #["R72", "R79"]
    thmName := `IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone
    verifyFn := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1,
      `Ix.Cert.V7.V7Header.decode,
      `IxCC.CompileClaimV1.ofClaimBytes,
      `IxCC.Argument.V10.verifyV7StarkPayload,
      `Cryptix.CertiFRI.Stark.verifyTensor
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `ByteArray,
      `Nat,
      `IxCC.Argument.V10.ExeArgPolicy,
      `IxCC.Recheck.BinaryCert.CtArtifact,
      `IxCC.Argument.V10.VerifiedV10Bundle
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.Argument.V10.ExeArgPolicy.requireSeccomp,
      `IxCC.Argument.V10.ExeArgPolicy.requireCt,
      `IxCC.Argument.V10.ExeArgPolicy.requireZk,
      `IxCC.Recheck.BinaryCert.UnifiedPayloadV1.fpContract,
      `IxCC.Argument.V10.verifyCellsCoreGrounded,
      `IxNN.WeightsShapeOk,
      `IxNN.CommittedWeightsValid,
      `IxNN.FiniteBudget
    ]
    allowDisconnectedConclForalls := true
    requiredAnchors := #[`IxCC.Argument.V10.verifyV7StarkPayload, `IxCC.Argument.V10.verifyCellsCoreGrounded]
    requireNonVac := `IxE2EAudit.NonVacuity.ixnn_wholeNetFiniteNoNaN_nonvacuous
    nonVacKind := .pendingPositiveWitness "in-kernel accepting CertiFRI v7 Multi-STARK proof witness for verifyV10ExeArgumentBundle not yet constructed (concrete elfMiniWeights finiteness witness verified in-kernel)"
    specHashPins := (kernelCoreSpecPins ++ v10BundleSpecPins ++ ixnnE909SpecPins).push verifyCellsCoreGroundedPin
    phase := .strictProved },

  { id := "W5D-IxNN-E909-MachineRefinesSpec"
    ledgerIds := #["R72", "R79"]
    thmName := `IxNN.Cert.machineRefinesSpec_e909_capstone
    verifyFn := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    returnShape := .exceptOk
    pinnedBodyConsts := #[
      `IxCC.Recheck.BinaryCert.verifyUnifiedCertAgainstElfV1,
      `Ix.Cert.V7.V7Header.decode,
      `IxCC.CompileClaimV1.ofClaimBytes,
      `IxCC.Argument.V10.verifyV7StarkPayload,
      `Cryptix.CertiFRI.Stark.verifyTensor
    ]
    allowTypeCarrier := true
    allowedDataTypes := #[
      `ByteArray,
      `Nat,
      `IxCC.Argument.V10.ExeArgPolicy,
      `IxCC.Recheck.BinaryCert.CtArtifact,
      `IxCC.Argument.V10.VerifiedV10Bundle
    ]
    allowedInsts := #[`Ix.Kernel.SetTheory]
    allowedHyps := #[]
    allowedConclHyps := #[
      `IxCC.Argument.V10.ExeArgPolicy.requireSeccomp,
      `IxCC.Argument.V10.ExeArgPolicy.requireCt,
      `IxCC.Argument.V10.ExeArgPolicy.requireZk,
      `IxCC.Recheck.BinaryCert.UnifiedPayloadV1.fpContract,
      `IxCC.Argument.V10.verifyCellsCoreGrounded,
      `IxCC.X86.ByteEval.FpState.mxcsr,
      `IxCC.X86.ByteEval.run,
      `Fin.val,
      `IxCC.X86.Exe.Shell.Valid,
      `IxCC.X86.Exe.ThreadShell.mxcsrInitSymbol,
      `IxCC.X86.ELFRead.slice,
      `IxCC.X86.ByteEval.State.rip,
      `IxCC.X86.Memory.rangeAllowed,
      `IxCC.X86.Memory.read64?,
      `IxCC.X86.Memory.write64?,
      `IxCC.X86.Memory.read?,
      `IxCC.X86.Memory.write?,
      `IxCC.X86.ELF.checkTextNoDeniedControl,
      `IxCC.X86.Ct.absHasSecret,
      `IxCC.X86.Spec.zen5Erratum1625Safe,
      `IxCC.X86.Spec.isPageCrossing
    ]
    allowDisconnectedConclForalls := true
    requiredAnchors := #[`IxCC.Argument.V10.verifyV7StarkPayload, `IxCC.Argument.V10.verifyCellsCoreGrounded]
    requireNonVac := `IxE2EAudit.NonVacuity.ixnn_machineRefinesSpec_nonvacuous
    nonVacKind := .pendingPositiveWitness "in-kernel accepting CertiFRI v7 Multi-STARK proof witness for verifyV10ExeArgumentBundle not yet constructed (concrete ixnnWorkerText / f32_fma_tree16_zmm witnesses verified in-kernel)"
    specHashPins := (kernelCoreSpecPins ++ v10BundleSpecPins ++ ixnnE909SpecPins).push verifyCellsCoreGroundedPin
    phase := .strictProved }
]

/-- Specification & verifier declarations whose canonical SHA-256 digests can be queried via
`e2e-statement-lock --print-spec-hashes`. -/
def trackedSpecDecls : Array Name := #[
  `Ix.Kernel.SetTheory,
  `Ix.Kernel.Denotes,
  `Ix.Kernel.Model,
  `Ix.Kernel.Consistent,
  `Ix.Kernel.Cached.checkDecls,
  `Ix.Kernel.Admission.checkBytesStrict,
  `IxCC.Exe.Cert.verifyCellsExeBytesGrounded,
  `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes,
  `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4,
  `IxCC.Correct.Ep1Bridge.Cells.verify,
  `IxCC.Argument.V10.verifyV10ExeArgumentBundle,
  `IxCC.Argument.V10.ExeArgPolicy.Satisfied,
  `IxCC.Argument.V10.Qrom128HashOnly,
  `IxCC.Argument.V10.verifyCellsCoreGrounded,
  `Ix.CompileM.compileAndFinalize,
  `Ix.Frontend.VerifyElabV1.verifyPairedElabV1,
  `Ix.Frontend.VerifyElabV1.verifyStandaloneElabV1,
  `Ix.Frontend.VerifyElabV1.validatePairedContextV1,
  `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes,
  `Ix.Cert.MultiStark.OuterZkCompiled.V7ZkRomHvzkGuarantee,
  `Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk,
  `IxCC.Recheck.BinaryCert.FpContract,
  `IxNN.ElfEmit.ixnnModelClaimRoot
]

end IxE2EAudit.Registry
