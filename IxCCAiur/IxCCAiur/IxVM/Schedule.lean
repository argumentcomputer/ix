import Ix.Compile.CircuitContract
import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.Entry

/-! # Sidecar `Ix.Circuit` Schedule Annotations (`IxCCAiur.IxVM.Schedule`)

Applies scoped `Ix.Circuit` scheduling directives (`@[circuit_inline]`,
`@[circuit_noinline]`, `@[circuit_group "..."]`, `@[circuit_intrinsic "..."]`)
post-hoc to `IxCCAiur.IxVM.{Wire, IxonWire, ClaimVerify, Entry}` and the
unmodified `Ix.Kernel` pure knot without editing any `IxCK/**` file or
mutating any elaborated `Lean.ConstantInfo` / Ixon content address.

## Compilation
This file imports `Ix.Compile.CircuitContract` (root `ix` package) and is
therefore compiled from the root workspace (NOT inside `IxCCAiur`'s Lake
`roots`) with `IxCCAiur/.lake/build/lib/lean` prepended to `LEAN_PATH`:

```sh
lake -d IxCCAiur build IxCCAiur
LEAN_PATH=IxCCAiur/.lake/build/lib/lean:$LEAN_PATH \
  lake exe ix compile --no-build IxCCAiur/IxCCAiur/IxVM/Schedule.lean \
  --consts IxCCAiur.IxVM.Entry.entryCheckSlice \
  --out /tmp/ixvm-m1.ixe \
  --circuit-schedule-out /tmp/ixvm-m1.schedule.json
```

Comparing the emitted `.ixe` root address against compiling
`IxCCAiur/IxCCAiur/IxVM/Entry.lean` directly verifies **0 Ixon content-address
mutation**. -/

set_option autoImplicit false

open scoped Ix.Circuit

/-! ## Wire & Entrypoint Scheduling Directives -/

attribute [circuit_inline]
  IxCCAiur.IxVM.Entry.sliceFuel
  IxCCAiur.IxVM.Entry.polyIdType
  IxCCAiur.IxVM.Entry.polyIdVal
  IxCCAiur.IxVM.Entry.polyIdBadVal
  IxCCAiur.IxVM.Wire.parseU8
  IxCCAiur.IxVM.Wire.packWordLE
  IxCCAiur.IxVM.Wire.popWordLE
  IxCCAiur.IxVM.Wire.digestWordsEq
  IxCCAiur.IxVM.Wire.parseOptAddr
  IxCCAiur.IxVM.IxonWire.validDefAssertsCode
  IxCCAiur.IxVM.IxonWire.validAllModeCode
  IxCCAiur.IxVM.IxonWire.parseTagN0Small
  IxCCAiur.IxVM.ClaimVerify.natBit
  IxCCAiur.IxVM.ClaimVerify.boolEqDirect
  IxCCAiur.IxVM.ClaimVerify.wDefKindTag
  IxCCAiur.IxVM.ClaimVerify.wDefKindEq
  IxCCAiur.IxVM.ClaimVerify.wDefSafetyTag
  IxCCAiur.IxVM.ClaimVerify.wDefSafetyEq
  IxCCAiur.IxVM.ClaimVerify.quotKindTag
  IxCCAiur.IxVM.ClaimVerify.quotKindEq
  IxCCAiur.IxVM.ClaimVerify.checkOptNatEq
  IxCCAiur.IxVM.ClaimVerify.checkOptBoolEq
  IxCCAiur.IxVM.ClaimVerify.checkOptDefKindEq
  IxCCAiur.IxVM.ClaimVerify.checkOptDefSafetyEq
  IxCCAiur.IxVM.ClaimVerify.checkOptQuotKindEq
  IxCCAiur.IxVM.ClaimVerify.checkOptAddrEq
  IxCCAiur.IxVM.ClaimVerify.isCheckValidator
  IxCCAiur.IxVM.ClaimVerify.checkTrailingRest

attribute [circuit_noinline]
  IxCCAiur.IxVM.Entry.entryCheckSlice
  IxCCAiur.IxVM.Entry.entryCheckCoreSlice
  IxCCAiur.IxVM.Entry.verifyClaim
  IxCCAiur.IxVM.Entry.verifyContains
  IxCCAiur.IxVM.Entry.verifyReveal
  IxCCAiur.IxVM.Wire.ioReadClaim
  IxCCAiur.IxVM.Wire.ioReadChannel
  IxCCAiur.IxVM.Wire.ioReadTag
  IxCCAiur.IxVM.Wire.ioReadStream
  IxCCAiur.IxVM.Wire.blake3Hash
  IxCCAiur.IxVM.Wire.blake3HashWords
  IxCCAiur.IxVM.Wire.parseClaimHeader
  IxCCAiur.IxVM.Wire.finishClaimHeader
  IxCCAiur.IxVM.Wire.parseAddrBytes
  IxCCAiur.IxVM.Wire.parseBytesNAux
  IxCCAiur.IxVM.Wire.byteListEq
  IxCCAiur.IxVM.IxonWire.byteListInList
  IxCCAiur.IxVM.IxonWire.parseWConstantExact
  IxCCAiur.IxVM.IxonWire.serWExpr
  IxCCAiur.IxVM.IxonWire.serWBinderBlocks
  IxCCAiur.IxVM.ClaimVerify.parseATreeBodyCircuit
  IxCCAiur.IxVM.ClaimVerify.loadAssumptionTreeCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyContainsCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyRevealCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealConstantCircuit

/-! ## C5 `IxVMIO` & `Blake3` Intrinsic Bindings (Zero Ixon Address Mutation) -/

attribute [circuit_intrinsic "ixvm.io.read_claim"]
  IxCCAiur.IxVM.Wire.ioReadClaim

attribute [circuit_intrinsic "ixvm.io.read_channel"]
  IxCCAiur.IxVM.Wire.ioReadChannel

attribute [circuit_intrinsic "ixvm.io.read_tag"]
  IxCCAiur.IxVM.Wire.ioReadTag

attribute [circuit_intrinsic "ixvm.io.read_stream"]
  IxCCAiur.IxVM.Wire.ioReadStream

attribute [circuit_intrinsic "blake3.hash"]
  IxCCAiur.IxVM.Wire.blake3Hash

attribute [circuit_intrinsic "blake3.hash_words"]
  IxCCAiur.IxVM.Wire.blake3HashWords

/-! ## Unmodified `Ix.Kernel` Pure-Knot Inlining Directives

Inlining the open-recursion record constructors (`fueledOps`, `pureFns`,
`coreKnot`) and thin wrapper entry points eliminates higher-order record
dispatchers during ANF defunctionalization while leaving `IxCK/**`
100% untouched. -/

attribute [circuit_inline]
  Except.bind
  Except.pure
  Except.map
  Bind.bind
  Pure.pure
  Ix.Kernel.liftFueled
  Ix.Kernel.fueledOps
  Ix.Kernel.pureFns
  Ix.Kernel.coreKnot
  Ix.Kernel.whnfCore
  Ix.Kernel.whnf
  Ix.Kernel.inferTypeCore
  Ix.Kernel.inferTypeIO
  Ix.Kernel.isDefEqCore
  Ix.Kernel.annotateCore
  Ix.Kernel.ensureSortCore

/-! ## Chip Grouping Presets (Zero Ixon Address Mutation, Zero `IxCK/**` Edits)

Packs cold/shared sub-circuits into balanced function groups (matching the
hand-written `IxVM` grouping strategy) while keeping top-level entrypoints
singleton (`IxVM::verify_claim`). -/

attribute [circuit_group "ixvm_wire"]
  IxCCAiur.IxVM.Wire.parseClaimHeader
  IxCCAiur.IxVM.Wire.finishClaimHeader
  IxCCAiur.IxVM.Wire.parseAddrBytes
  IxCCAiur.IxVM.Wire.parseBytesNAux
  IxCCAiur.IxVM.Wire.parseTagN0
  IxCCAiur.IxVM.Wire.parseTagN2
  IxCCAiur.IxVM.Wire.parseTagN4
  IxCCAiur.IxVM.Wire.parseTagNWide
  IxCCAiur.IxVM.Wire.byteListEq
  IxCCAiur.IxVM.IxonWire.byteListInList

attribute [circuit_group "ixvm_ixon_dec"]
  IxCCAiur.IxVM.IxonWire.parseWConstantExact
  IxCCAiur.IxVM.IxonWire.parseWConstInfo
  IxCCAiur.IxVM.IxonWire.parseWConstFlag13
  IxCCAiur.IxVM.IxonWire.parseWExprFuel
  IxCCAiur.IxVM.IxonWire.parseWExprListFuel
  IxCCAiur.IxVM.IxonWire.parseWUnivFuel
  IxCCAiur.IxVM.IxonWire.parseWUnivList
  IxCCAiur.IxVM.IxonWire.parseWDef
  IxCCAiur.IxVM.IxonWire.parseWRec
  IxCCAiur.IxVM.IxonWire.parseWAxiom
  IxCCAiur.IxVM.IxonWire.parseWQuot
  IxCCAiur.IxVM.IxonWire.parseWInd
  IxCCAiur.IxVM.IxonWire.parseWCtor
  IxCCAiur.IxVM.IxonWire.parseWMutConsts
  IxCCAiur.IxVM.IxonWire.parseWBinderBlockList
  IxCCAiur.IxVM.IxonWire.parseWBinderNodeList
  IxCCAiur.IxVM.IxonWire.parseWBinderNode

attribute [circuit_group "ixvm_ixon_ser"]
  IxCCAiur.IxVM.IxonWire.serWExpr
  IxCCAiur.IxVM.IxonWire.prependWExprFuel
  IxCCAiur.IxVM.IxonWire.prependWExprListFuel
  IxCCAiur.IxVM.IxonWire.serWBinderBlocks
  IxCCAiur.IxVM.IxonWire.prependWBinderBlocks
  IxCCAiur.IxVM.IxonWire.prependWBinderBlock
  IxCCAiur.IxVM.IxonWire.prependWBinderNodeList
  IxCCAiur.IxVM.IxonWire.prependWBinderNode
  IxCCAiur.IxVM.IxonWire.serWProjConstant
  IxCCAiur.IxVM.IxonWire.prependTagNSmall
  IxCCAiur.IxVM.IxonWire.prependTagN0
  IxCCAiur.IxVM.IxonWire.prependTagN4

attribute [circuit_group "ixvm_atree"]
  IxCCAiur.IxVM.ClaimVerify.parseATreeBodyCircuit
  IxCCAiur.IxVM.ClaimVerify.loadAssumptionTreeCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyContainsCircuit

attribute [circuit_group "ixvm_reveal"]
  IxCCAiur.IxVM.ClaimVerify.verifyRevealCircuit
  IxCCAiur.IxVM.ClaimVerify.parseRevealInfo
  IxCCAiur.IxVM.ClaimVerify.parseRevealInfoDefn
  IxCCAiur.IxVM.ClaimVerify.parseRevealInfoRecr
  IxCCAiur.IxVM.ClaimVerify.parseRevealInfoAxio
  IxCCAiur.IxVM.ClaimVerify.parseRevealInfoQuot
  IxCCAiur.IxVM.ClaimVerify.parseRevealInfoCPrj
  IxCCAiur.IxVM.ClaimVerify.parseRevealInfoPrj
  IxCCAiur.IxVM.ClaimVerify.parseRevealInfoMuts
  IxCCAiur.IxVM.ClaimVerify.parseRevealCtorOne
  IxCCAiur.IxVM.ClaimVerify.parseRevealCtorEntries
  IxCCAiur.IxVM.ClaimVerify.parseRevealMutDefn
  IxCCAiur.IxVM.ClaimVerify.parseRevealMutIndc
  IxCCAiur.IxVM.ClaimVerify.parseRevealMutRecr
  IxCCAiur.IxVM.ClaimVerify.parseRevealMutEntries
  IxCCAiur.IxVM.ClaimVerify.checkRevealConstantCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealDefCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealRecCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealCtorsCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealMutEntriesCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealRecRulesCircuit

attribute [circuit_group "ixvm_roles"]
  IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
  IxCCAiur.IxVM.IxonWire.parseRoleBindings
  IxCCAiur.IxVM.IxonWire.parseRoleEvEntries
  IxCCAiur.IxVM.IxonWire.parseRoleEvItems
  IxCCAiur.IxVM.IxonWire.checkWRoleTable
  IxCCAiur.IxVM.IxonWire.checkBindingsClosure
  IxCCAiur.IxVM.IxonWire.checkEvEntriesValid
  IxCCAiur.IxVM.IxonWire.checkBindingsHaveEv
  IxCCAiur.IxVM.ClaimVerify.loadRoleTableCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRoleEquationsPure
  IxCCAiur.IxVM.ClaimVerify.checkRoleEquationsAux
  IxCCAiur.IxVM.ClaimVerify.checkEqEvPairs
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqPure
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqDefeq
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqProof

attribute [circuit_group "ixvm_collect"]
  IxCCAiur.IxVM.ClaimVerify.collectCircuitFuel
  IxCCAiur.IxVM.ClaimVerify.loadBlobsCircuit
  IxCCAiur.IxVM.ClaimVerify.loadEvProofsCircuit
  IxCCAiur.IxVM.ClaimVerify.loadOneEvConstCircuit
  IxCCAiur.IxVM.ClaimVerify.buildDeclsFromLoadedCircuit
  IxCCAiur.IxVM.ClaimVerify.convertMutsIndBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.convertMutsDefnBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.convertWCtorsCircuit
  IxCCAiur.IxVM.ClaimVerify.convertWRec
  IxCCAiur.IxVM.ClaimVerify.convertWRecRules
  IxCCAiur.IxVM.IxonWire.wExprToKernelExprFuel
  IxCCAiur.IxVM.IxonWire.wSingletonToDecl

attribute [circuit_group "ixvm_k_whnf"]
  Ix.Kernel.whnfBody
  Ix.Kernel.whnfCoreBody
  Ix.Kernel.reduceNat
  Ix.Kernel.iotaRec

attribute [circuit_group "ixvm_k_defeq"]
  Ix.Kernel.defeqBody
  Ix.Kernel.defeqLoop
  Ix.Kernel.inferBody
  Ix.Kernel.annotateBody

attribute [circuit_group "ixvm_k_decl"]
  Ix.Kernel.checkDecl
  Ix.Kernel.checkDeclsPure
  Ix.Kernel.checkConstantVal
  Ix.Kernel.checkDefnVal
  Ix.Kernel.checkThmVal
  Ix.Kernel.checkOpaqueVal
  Ix.Kernel.checkNative
  Ix.Kernel.checkNativeRec
  Ix.Kernel.checkDivModEvidence
