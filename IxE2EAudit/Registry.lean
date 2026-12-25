import IxE2EAudit.Core
import Ix.Ledger.AcceptPaths

set_option autoImplicit false

/-! # Extensible `.release` Capstone Registry (`IxE2EAudit.Registry`)

Central registry of all audited `.release` capstone theorems across `ix-ck`, `ix-cc`,
`ix-cc-argument`, and `ix`, plus extensible planned slots ready for:
- Wave 5B.2 soundness-hypothesis closure (`RelativizedQrom`, `V7`, `R26` `--elab-proof`,
  `R56` `compileWritten_sound_live`, `FixedRootCircuit`), and
- Wave 5D `IxNN` `E9 09` deterministic IEEE-754 / batch-invariant NN capstones
  (`BatchThreadChunkInvariant`, `WholeNetFiniteNoNaN`, `MachineRefinesSpec`).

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
    expectedSha256 := "9e8b90cabf62677b18ccb139e698231029a879a392326f89a33809b997bacfb5" }

def verifyCellsGroundedBytesPin : SpecHashPin :=
  { declName := `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes
    expectedSha256 := "241be04b1844eb0971113cebdbfd1fa3579ee3c60369c8c9f9a320bdf58faf4e" }

def verifyCellsGroundedBytesV4Pin : SpecHashPin :=
  { declName := `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4
    expectedSha256 := "9587f8270a90ec1a3709dc2246b266cd4428c5779bfb0f7794378f2b9332e81e" }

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

/-- All active + planned `.release` capstone audit policies. -/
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
    requireNonVac := `IxE2EAudit.NonVacuity.checkBytesStrict_companion_witness
    nonVacKind := .companionTheorem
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
    requireNonVac := `IxE2EAudit.NonVacuity.checkBytesStrict_companion_witness
    nonVacKind := .companionTheorem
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
    requireNonVac := `IxE2EAudit.NonVacuity.cellsGrounded_companion_witness
    nonVacKind := .companionTheorem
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
    requireNonVac := `IxE2EAudit.NonVacuity.cellsGroundedStdin_companion_witness
    nonVacKind := .companionTheorem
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
    requireNonVac := `IxE2EAudit.NonVacuity.cellsGroundedStdinV4_companion_witness
    nonVacKind := .companionTheorem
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
    requireNonVac := `IxE2EAudit.NonVacuity.ep1BridgeCells_companion_witness
    nonVacKind := .companionTheorem
    specHashPins := kernelCoreSpecPins.push ep1BridgeCellsVerifyPin
    phase := .strictProved },

  -- =========================================================================
  -- 3. `IxCCArgument` `Ix 1.0` Argument-Carrying Executable Capstones (`E9 09`)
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
    requireNonVac := `IxE2EAudit.NonVacuity.v10_exe_argument_bundle_nonvacuous
    nonVacKind := .companionTheorem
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
    requireNonVac := `IxE2EAudit.NonVacuity.v10_exe_argument_bundle_nonvacuous
    nonVacKind := .companionTheorem
    specHashPins := (kernelCoreSpecPins ++ v10BundleSpecPins).push v10QromSpecPin
    phase := .baselineRatchet
      (expectedPendingSymbols := #[`IxCC.Argument.V10.V7KnowledgeSound128])
      (expectedExtraDataBinders := 20)
      (expectedExtraPropHyps := #[
        `IxCC.Argument.V10.V7KnowledgeSound128,
        `IxCC.X86.Spec.StateRel,
        `IxCC.X86.Spec.SiliconBoundary.holds,
        `IxCC.X86.Spec.AdmittedTrace,
        `IxCC.Sys.Thread.ParSystem.TerminatesIn,
        `IxCC.Sys.Thread.ParSystem.Completes,
        `IxCC.X86.Spec.TsoReadOnly.AllDrained,
        `Forall
      ])
      (allowExtraCarriers := true)
      (note := "Wave 5B.1 baseline: awaits Wave 5B.2 Track I.C RelativizedQrom instantiation of V7KnowledgeSound128") },

  -- =========================================================================
  -- 4. Extensible Planned Slots: Wave 5B.2 Closure & Wave 5D `IxNN` `E9 09` Capstones
  -- =========================================================================
  { id := "W5B2-R56-compileWritten_sound_live"
    ledgerIds := #["R56"]
    thmName := `Ix.Cert.CompileWritten.compileWritten_sound_live
    verifyFn := `Ix.CompileM.compileAndFinalize
    returnShape := .exceptOk
    phase := .plannedSlot "Wave 5B.2 (Track II)"
      "Live compileAndFinalize premise closure + §1–§6 EnvRoundTrip" },

  { id := "W5B2-R26-elab_proof_e2e"
    ledgerIds := #["R24", "R26"]
    thmName := `Ix.Cert.Frontend.verifyElabProof_e2e_sound
    verifyFn := `Ix.Cli.VerifyCmd.verifyPairedElabProof
    returnShape := .exceptOk
    phase := .plannedSlot "Wave 5B.2 (Track III)"
      "Provable surface elaboration (ClaimV1.elab + Mathlib.ixe importsAddr + ConstantV6 parity)" },

  { id := "W5B2-R28-R30-v7_outer_qrom128"
    ledgerIds := #["R27", "R28", "R30", "R79", "R80"]
    thmName := `Ix.Cert.Aggr.RelativizedQrom.verifyEp1ClaimTiling2_v7_qrom128_sound
    verifyFn := `Ix.Cert.MultiStark.OuterCompiled.verifyEp1ClaimTiling2V7Pinned
    returnShape := .boolTrue
    phase := .plannedSlot "Wave 5B.2 (Track I)"
      "Zhandry CompressedOracle QROM multi-hop lift + FixedRootCircuit + 5-profile Mode 0x03 ELFs" },

  { id := "W5D-IxNN-E909-BatchThreadChunkInvariant"
    ledgerIds := #["R72", "R79"]
    thmName := `IxNN.Cert.batchThreadChunkInvariant_e909_capstone
    verifyFn := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    returnShape := .exceptOk
    phase := .plannedSlot "Wave 5D (Pillar 4 IxNN)"
      "IxNN E9 09 (fpContract=0x01) BatchThreadChunkInvariant via forkJoin_eq_seq + tso_readOnly_eq_seq" },

  { id := "W5D-IxNN-E909-WholeNetFiniteNoNaN"
    ledgerIds := #["R72", "R79"]
    thmName := `IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone
    verifyFn := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    returnShape := .exceptOk
    phase := .plannedSlot "Wave 5D (Pillar 4 IxNN)"
      "IxNN E9 09 (fpContract=0x01) WholeNetFiniteNoNaN over 0xE9 14 TensorBlobV1" },

  { id := "W5D-IxNN-E909-MachineRefinesSpec"
    ledgerIds := #["R72", "R79"]
    thmName := `IxNN.Cert.machineRefinesSpec_e909_capstone
    verifyFn := `IxCC.Argument.V10.verifyV10ExeArgumentBundle
    returnShape := .exceptOk
    phase := .plannedSlot "Wave 5D (Pillar 4 IxNN)"
      "IxNN E9 09 (fpContract=0x01) MachineRefinesSpec (SSE2/AVX2/AVX-512/FMA3 + ldmxcsr 0x1F80)" }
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
  `IxCC.Argument.V10.Qrom128HashOnly
]

end IxE2EAudit.Registry
