import Ix.Compile.CircuitContract
import IxCCAiur.IxVM.Wire
import IxCCAiur.IxVM.Entry

/-! # Sidecar `Ix.Circuit` Schedule Annotations (`IxCCAiur.IxVM.Schedule`)

Applies scoped `Ix.Circuit` scheduling directives (`@[circuit_inline]`,
`@[circuit_noinline]`, `@[circuit_group "..."]`, `@[circuit_intrinsic "..."]`) post-hoc to
`IxCCAiur.IxVM.{Wire, IxonWire, ClaimVerify, Entry}`
and the unmodified `Ix.Kernel` pure knot without editing any `IxCK/**` file or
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
  IxCCAiur.IxVM.Wire.wireParseFuel
  IxCCAiur.IxVM.IxonWire.wExprDepthFuel
  IxCCAiur.IxVM.ClaimVerify.claimKernelFuel
  IxCCAiur.IxVM.ClaimVerify.claimWalkFuel
  Ix.Kernel.fastCheckFuel
  Ix.Kernel.fastLevelFuel
  IxCCAiur.IxVM.Wire.quadVal
  IxCCAiur.IxVM.Wire.quadVal4
  IxCCAiur.IxVM.Wire.quadVal16
  IxCCAiur.IxVM.Wire.quadVal64
  IxCCAiur.IxVM.Wire.quadVal256
  IxCCAiur.IxVM.Wire.quadVal1024
  IxCCAiur.IxVM.Wire.bitVal1
  IxCCAiur.IxVM.Wire.bitVal2
  IxCCAiur.IxVM.Wire.bitVal4
  IxCCAiur.IxVM.Wire.bitVal8
  IxCCAiur.IxVM.Wire.bitVal16
  IxCCAiur.IxVM.Wire.bitVal32
  IxCCAiur.IxVM.Wire.bitVal64
  IxCCAiur.IxVM.Wire.bitVal128
  IxCCAiur.IxVM.Wire.bitVal256
  IxCCAiur.IxVM.Wire.quadOfNatMod4
  IxCCAiur.IxVM.Wire.bitOfNatMod2
  IxCCAiur.IxVM.Wire.parseU8
  IxCCAiur.IxVM.Wire.packWordLE
  IxCCAiur.IxVM.Wire.popWordLE
  IxCCAiur.IxVM.Wire.skipBytes4
  IxCCAiur.IxVM.Wire.skipAddrBytes
  IxCCAiur.IxVM.Wire.skipAddrsN
  IxCCAiur.IxVM.Wire.parseOptAddrWords
  IxCCAiur.IxVM.Wire.ioReadChannelWords
  IxCCAiur.IxVM.Wire.ioReadTagWords
  IxCCAiur.IxVM.Wire.ioReadAuthChannel
  IxCCAiur.IxVM.IxonWire.quadAt
  IxCCAiur.IxVM.IxonWire.validDefAssertsCode
  IxCCAiur.IxVM.IxonWire.validAllModeCode
  IxCCAiur.IxVM.IxonWire.parseTagN0Small
  IxCCAiur.IxVM.IxonWire.tagN0ByteLen
  IxCCAiur.IxVM.IxonWire.tagN4ByteLen
  IxCCAiur.IxVM.IxonWire.addrSetContains
  IxCCAiur.IxVM.IxonWire.addrSetInsert
  IxCCAiur.IxVM.IxonWire.wLetHdrNonDep
  IxCCAiur.IxVM.IxonWire.emptyWBlobRefs
  IxCCAiur.IxVM.IxonWire.emptyWConstRefs
  IxCCAiur.IxVM.IxonWire.WConstRefs.blobRefs
  IxCCAiur.IxVM.IxonWire.WConstRefs.hasNatLit
  IxCCAiur.IxVM.IxonWire.WConstRefs.hasStrLit
  IxCCAiur.IxVM.IxonWire.wBinderNodeToMeta?
  IxCCAiur.IxVM.IxonWire.parseWBinderNodeIfAllZero
  IxCCAiur.IxVM.IxonWire.emptyDigest4
  IxCCAiur.IxVM.IxonWire.digest4Get
  IxCCAiur.IxVM.IxonWire.digest4Set
  IxCCAiur.IxVM.IxonWire.emptyKey4
  IxCCAiur.IxVM.IxonWire.key4Get
  IxCCAiur.IxVM.IxonWire.key4Set
  IxCCAiur.IxVM.IxonWire.emptyWExpr4
  IxCCAiur.IxVM.IxonWire.wExpr4Get
  IxCCAiur.IxVM.IxonWire.wExpr4Set
  IxCCAiur.IxVM.IxonWire.emptyShareSlot4
  IxCCAiur.IxVM.IxonWire.shareSlot4Get
  IxCCAiur.IxVM.IxonWire.shareSlot4Set
  IxCCAiur.IxVM.IxonWire.shareSlotIsNone
  IxCCAiur.IxVM.IxonWire.evalShareSlotFiltered
  IxCCAiur.IxVM.IxonWire.RootConvRes.toExpr?
  IxCCAiur.IxVM.IxonWire.RootConvRes.isPre
  IxCCAiur.IxVM.IxonWire.canonicalNatBlobRes
  IxCCAiur.IxVM.IxonWire.isUtf8Cont
  IxCCAiur.IxVM.IxonWire.utf8Byte3SecondOk
  IxCCAiur.IxVM.IxonWire.utf8Byte4SecondOk
  IxCCAiur.IxVM.ClaimVerify.shouldSkipAssumedCircuit
  IxCCAiur.IxVM.ClaimVerify.isEvProofAddr
  IxCCAiur.IxVM.ClaimVerify.addrIsInductive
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
  IxCCAiur.IxVM.ClaimVerify.checkTrailingEvalRootCircuit
  IxCCAiur.IxVM.ClaimVerify.basisKindTag
  IxCCAiur.IxVM.ClaimVerify.basisKindEq
  IxCCAiur.IxVM.IxonWire.wMutConstsHomogeneous
  IxCCAiur.IxVM.ClaimVerify.prepareCheckCircuit
  IxCCAiur.IxVM.ClaimVerify.prepareCheckEnvCircuit
  IxCCAiur.IxVM.ClaimVerify.prepareEvalCircuit
  IxCCAiur.IxVM.VerifyParams.index
  IxCCAiur.IxVM.Store.readConst
  IxCCAiur.IxVM.Store.readBlob
  IxCCAiur.IxVM.Store.readRole
  IxCCAiur.IxVM.Store.readClaim
  IxCCAiur.IxVM.Store.readTree
  IxCCAiur.IxVM.Store.readAdvice
  IxCCAiur.IxVM.Store.readHint
  IxCCAiur.IxVM.Store.absent
  IxCCAiur.IxVM.prepareCheckStore
  IxCCAiur.IxVM.prepareCheckEnvStore
  IxCCAiur.IxVM.prepareEvalStore
  IxCCAiur.IxVM.ClaimVerify.ownerInAdvice
  IxCCAiur.IxVM.ClaimVerify.mutConstRootCount
  IxCCAiur.IxVM.ClaimVerify.mutMemberRootOff
  IxCCAiur.IxVM.ClaimVerify.basisKindOfKey?
  IxCCAiur.IxVM.ClaimVerify.basisKindOfRoleKey?
  IxCCAiur.IxVM.ClaimVerify.basisKindOfRoleIdx?
  IxCCAiur.IxVM.ClaimVerify.basisKindOfRoleAddr?
  IxCCAiur.IxVM.ClaimVerify.expectedBasisParams
  IxCCAiur.IxVM.ClaimVerify.basisRecPinOfKind?
  IxCCAiur.IxVM.ClaimVerify.basisIndLvlsOfKind
  IxCCAiur.IxVM.ClaimVerify.basisCtorKeysOfKind
  IxCCAiur.IxVM.ClaimVerify.cacheAssumedSelf
  IxCCAiur.IxVM.ClaimVerify.isQuotSoundKey
  IxCCAiur.IxVM.ClaimVerify.insertModelSlot
  IxCCAiur.IxVM.ClaimVerify.indDeclHasPriorModelsInTrie
  IxCCAiur.IxVM.ClaimVerify.indDeclHasPriorModelsInSeen
  IxCCAiur.IxVM.ClaimVerify.recordSeenModelDefn

attribute [circuit_noinline]
  IxCCAiur.IxVM.Entry.entryCheckSlice
  IxCCAiur.IxVM.Entry.entryCheckCoreSlice
  IxCCAiur.IxVM.Entry.verifyClaim
  IxCCAiur.IxVM.Entry.verifyPure
  IxCCAiur.IxVM.verify
  IxCCAiur.IxVM.verifyClaimStore
  IxCCAiur.IxVM.verifyCheckStore
  IxCCAiur.IxVM.verifyCheckEnvStore
  IxCCAiur.IxVM.verifyEvalStore
  IxCCAiur.IxVM.verifyBindingStore
  IxCCAiur.IxVM.verifyContainsStore
  IxCCAiur.IxVM.verifyRevealStore
  IxCCAiur.IxVM.blake3PureBytes
  IxCCAiur.IxVM.blake3PureWords
  IxCCAiur.IxVM.hashLeaf33Pure
  IxCCAiur.IxVM.hashNode65Pure
  IxCCAiur.IxVM.Store.readAuth
  IxCCAiur.IxVM.parseATreeBodyPure
  IxCCAiur.IxVM.loadAssumptionTreeStore
  IxCCAiur.IxVM.loadRoleTableStore
  IxCCAiur.IxVM.collectStoreFuel
  IxCCAiur.IxVM.collectOwnedSetEnvStoreFuel
  IxCCAiur.IxVM.blobTrieOfList
  IxCCAiur.IxVM.addrNatTrieOfList
  IxCCAiur.IxVM.loadBlobsStore
  IxCCAiur.IxVM.loadOneEvConstStore
  IxCCAiur.IxVM.loadEvProofsStore
  IxCCAiur.IxVM.loadModelAdviceStore
  IxCCAiur.IxVM.preloadIndRefsStore
  IxCCAiur.IxVM.loadBlockCachedStore
  IxCCAiur.IxVM.finishAssumedRefsStore
  IxCCAiur.IxVM.collectAssumedNodeStore
  IxCCAiur.IxVM.collectOwnedNodeStore
  IxCCAiur.IxVM.loadConstForWitStore
  IxCCAiur.IxVM.preloadBlockRefsStore
  IxCCAiur.IxVM.blockIsModeledWithPreloadStore
  IxCCAiur.IxVM.checkProjTargetAssumedModeledStore
  IxCCAiur.IxVM.scanMutsDefnProjMajorsStore
  IxCCAiur.IxVM.findAssumedModeledMajorsStore
  IxCCAiur.IxVM.walkModelDepPathAuxStore
  IxCCAiur.IxVM.walkModelDepPathStore
  IxCCAiur.IxVM.recMatchesBlockStore
  IxCCAiur.IxVM.verifyOneModelWitnessStore
  IxCCAiur.IxVM.verifyModelWitnessesStore
  IxCCAiur.IxVM.verifyPromotedBlockStore
  IxCCAiur.IxVM.verifyPromotedBlocksStore
  IxCCAiur.IxVM.promoteAssumedModeledLoopStore
  IxCCAiur.IxVM.Entry.verifyContains
  IxCCAiur.IxVM.Entry.verifyReveal
  IxCCAiur.IxVM.Wire.ioReadClaim
  IxCCAiur.IxVM.Wire.ioReadChannel
  IxCCAiur.IxVM.Wire.ioReadTag
  IxCCAiur.IxVM.Wire.ioReadStream
  IxCCAiur.IxVM.Wire.ioReadChannelWords9
  IxCCAiur.IxVM.Wire.ioReadTagWords9
  IxCCAiur.IxVM.Wire.ioReadAuthClaim
  IxCCAiur.IxVM.Wire.ioReadAuthChannel9
  IxCCAiur.IxVM.Wire.blake3Hash
  IxCCAiur.IxVM.Wire.blake3HashWords
  IxCCAiur.IxVM.Wire.splitTag4
  IxCCAiur.IxVM.Wire.splitByte8
  IxCCAiur.IxVM.Wire.splitByte256
  IxCCAiur.IxVM.Wire.splitQuad
  IxCCAiur.IxVM.IxonWire.splitRadix6Fast
  IxCCAiur.IxVM.Wire.unpackBits9
  IxCCAiur.IxVM.Wire.parseClaimHeader
  IxCCAiur.IxVM.Wire.finishClaimHeader
  IxCCAiur.IxVM.Wire.parseAddrWords
  IxCCAiur.IxVM.Wire.parseTagN0
  IxCCAiur.IxVM.Wire.parseTagN2
  IxCCAiur.IxVM.Wire.parseTagN4
  IxCCAiur.IxVM.Wire.parseBytesN
  IxCCAiur.IxVM.Wire.skipBytesN
  IxCCAiur.IxVM.Wire.prependWordLE
  IxCCAiur.IxVM.Wire.prependDigestWords
  IxCCAiur.IxVM.Wire.digestWordsToByteList
  IxCCAiur.IxVM.Wire.digestWordsEq
  IxCCAiur.IxVM.Wire.digestWordsInList
  IxCCAiur.IxVM.IxonWire.prependTagN0
  IxCCAiur.IxVM.IxonWire.prependTagN4
  IxCCAiur.IxVM.IxonWire.quadOfCrumb
  IxCCAiur.IxVM.IxonWire.mkRadixKey
  IxCCAiur.IxVM.IxonWire.radixKeyQuadAtRem
  IxCCAiur.IxVM.IxonWire.addrNatPick
  IxCCAiur.IxVM.IxonWire.addrNatLookupAux
  IxCCAiur.IxVM.IxonWire.addrNatLookupLeaf
  IxCCAiur.IxVM.IxonWire.addrNatLookup
  IxCCAiur.IxVM.IxonWire.addrNatSplitLeaf
  IxCCAiur.IxVM.IxonWire.addrNatInsertLeaf
  IxCCAiur.IxVM.IxonWire.addrNatInsertAux
  IxCCAiur.IxVM.IxonWire.addrNatInsert
  IxCCAiur.IxVM.IxonWire.blobTriePick
  IxCCAiur.IxVM.IxonWire.blobTrieLookupAux
  IxCCAiur.IxVM.IxonWire.blobTrieLookupLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieSplitLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieInsertLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieInsertAux
  IxCCAiur.IxVM.ClaimVerify.constTriePick
  IxCCAiur.IxVM.ClaimVerify.constTrieLookupAux
  IxCCAiur.IxVM.ClaimVerify.constTrieLookupLeaf
  IxCCAiur.IxVM.ClaimVerify.constTrieLookup
  IxCCAiur.IxVM.ClaimVerify.constTrieSplitLeaf
  IxCCAiur.IxVM.ClaimVerify.constTrieInsertLeaf
  IxCCAiur.IxVM.ClaimVerify.constTrieInsertAux
  IxCCAiur.IxVM.ClaimVerify.constTrieInsert
  IxCCAiur.IxVM.IxonWire.skipWExprFuel
  IxCCAiur.IxVM.IxonWire.skipWExprListFuel
  IxCCAiur.IxVM.IxonWire.skipTagN0ListFast
  IxCCAiur.IxVM.IxonWire.skipWExprFastFuel
  IxCCAiur.IxVM.IxonWire.skipWExprColdFastFuel
  IxCCAiur.IxVM.IxonWire.skipWExprListFastFuel
  IxCCAiur.IxVM.IxonWire.wExprHasShareFuel
  IxCCAiur.IxVM.IxonWire.skipWUnivFuel
  IxCCAiur.IxVM.IxonWire.skipConstTailForReveal
  IxCCAiur.IxVM.IxonWire.parseTagN0List
  IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs
  IxCCAiur.IxVM.IxonWire.parseWConstantAssumedWithRefs
  IxCCAiur.IxVM.IxonWire.parseWConstantExact
  IxCCAiur.IxVM.IxonWire.parseWConstInfo
  IxCCAiur.IxVM.IxonWire.parseWConstFlag13
  IxCCAiur.IxVM.IxonWire.parseWRefPoly
  IxCCAiur.IxVM.IxonWire.parseWRef
  IxCCAiur.IxVM.IxonWire.parseWExprFuel
  IxCCAiur.IxVM.IxonWire.parseWAppHeadFuel
  IxCCAiur.IxVM.IxonWire.parseWExprWarmFuel
  IxCCAiur.IxVM.IxonWire.parseWExprColdFuel
  IxCCAiur.IxVM.IxonWire.parseWAppFoldFuel
  IxCCAiur.IxVM.IxonWire.parseWLamFoldFuel
  IxCCAiur.IxVM.IxonWire.parseWAllFoldFuel
  IxCCAiur.IxVM.IxonWire.parseWExprListFuel
  IxCCAiur.IxVM.IxonWire.parseWUnivFuel
  IxCCAiur.IxVM.IxonWire.parseWUnivList
  IxCCAiur.IxVM.IxonWire.parseWDef
  IxCCAiur.IxVM.IxonWire.parseWRec
  IxCCAiur.IxVM.IxonWire.parseWRecRules
  IxCCAiur.IxVM.IxonWire.parseWAxiom
  IxCCAiur.IxVM.IxonWire.parseWQuot
  IxCCAiur.IxVM.IxonWire.parseWInd
  IxCCAiur.IxVM.IxonWire.parseWCtor
  IxCCAiur.IxVM.IxonWire.parseWCtors
  IxCCAiur.IxVM.IxonWire.wMutConstsAllDefn
  IxCCAiur.IxVM.IxonWire.wMutConstsNoDefn
  IxCCAiur.IxVM.IxonWire.parseWMutConstsAux
  IxCCAiur.IxVM.IxonWire.parseWMutConsts
  IxCCAiur.IxVM.IxonWire.parseWBinderBlockList
  IxCCAiur.IxVM.IxonWire.parseWBinderBlockListTypOnly
  IxCCAiur.IxVM.IxonWire.parseWBinderNodeCold
  IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
  IxCCAiur.IxVM.IxonWire.checkWRoleTable
  IxCCAiur.IxVM.IxonWire.allRolesBoundB
  IxCCAiur.IxVM.IxonWire.idxDigestLookup
  IxCCAiur.IxVM.IxonWire.idxDigestBlockLookup
  IxCCAiur.IxVM.IxonWire.idxDigestBlockInsertFuel
  IxCCAiur.IxVM.IxonWire.idxKeyLookup
  IxCCAiur.IxVM.IxonWire.idxKeyBlockLookup
  IxCCAiur.IxVM.IxonWire.idxKeyBlockInsertFuel
  IxCCAiur.IxVM.IxonWire.idxWExprLookup
  IxCCAiur.IxVM.IxonWire.idxWExprBlockLookup
  IxCCAiur.IxVM.IxonWire.idxWExprBlockInsertFuel
  IxCCAiur.IxVM.IxonWire.idxShareSlotBlockLookup
  IxCCAiur.IxVM.IxonWire.idxShareSlotLookup
  IxCCAiur.IxVM.IxonWire.idxShareSlotBlockInsertFuel
  IxCCAiur.IxVM.IxonWire.evalShareSlot
  IxCCAiur.IxVM.IxonWire.lookupVariantExprs
  IxCCAiur.IxVM.IxonWire.buildBinderTables
  IxCCAiur.IxVM.IxonWire.lookupBinderTree
  IxCCAiur.IxVM.IxonWire.takeNatChunk4
  IxCCAiur.IxVM.IxonWire.takeNatChunk3
  IxCCAiur.IxVM.IxonWire.convNatLit?
  IxCCAiur.IxVM.IxonWire.convStrLit?
  IxCCAiur.IxVM.IxonWire.validateUtf8Multi
  IxCCAiur.IxVM.IxonWire.wBinderNodeToMetaWith?
  IxCCAiur.IxVM.IxonWire.convPlainSlotFuel
  IxCCAiur.IxVM.IxonWire.convPlainSlotColdFuel
  IxCCAiur.IxVM.IxonWire.annotShareV0Slot
  IxCCAiur.IxVM.IxonWire.annotShareMultiSlot
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotRef
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotFuel
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotAppFuel
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotBinderFuel
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotColdFuel
  IxCCAiur.IxVM.Wire.prependWordLEU8
  IxCCAiur.IxVM.Wire.addressOfDigestWordsDirect
  IxCCAiur.IxVM.IxonWire.keyOfAddr
  IxCCAiur.IxVM.IxonWire.keyOfAddrWith
  IxCCAiur.IxVM.IxonWire.annotShareVariants
  IxCCAiur.IxVM.IxonWire.buildShareSlotTreeAux
  IxCCAiur.IxVM.IxonWire.buildShareSlotTreeFilteredAux
  IxCCAiur.IxVM.IxonWire.mkRootConvCtx
  IxCCAiur.IxVM.IxonWire.mkRootConvCtxFiltered
  IxCCAiur.IxVM.IxonWire.convertRootUnannotFallback
  IxCCAiur.IxVM.IxonWire.convertRootSlotCtx
  IxCCAiur.IxVM.IxonWire.recordConstRefIdx
  IxCCAiur.IxVM.IxonWire.recordNatBlobRefIdx
  IxCCAiur.IxVM.IxonWire.recordStrBlobRefIdx
  IxCCAiur.IxVM.IxonWire.wSingletonToDeclPre
  IxCCAiur.IxVM.IxonWire.wSingletonToDeclPreWith
  IxCCAiur.IxVM.IxonWire.serWProjConstant
  IxCCAiur.IxVM.IxonWire.serWExpr
  IxCCAiur.IxVM.IxonWire.serWBinderBlocks
  IxCCAiur.IxVM.ClaimVerify.hashLeaf33Circuit
  IxCCAiur.IxVM.ClaimVerify.hashNode65Circuit
  IxCCAiur.IxVM.ClaimVerify.hashProjSmallCircuit
  IxCCAiur.IxVM.ClaimVerify.parseATreeBodyCircuit
  IxCCAiur.IxVM.ClaimVerify.loadAssumptionTreeCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyContainsCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyRevealCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyRevealStreamCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyCheckCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyCheckEnvCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyEvalCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyBindingCircuit
  IxCCAiur.IxVM.ClaimVerify.checkEvalEnvPair
  IxCCAiur.IxVM.ClaimVerify.runCertifiedKernelTrie
  IxCCAiur.IxVM.ClaimVerify.runCertifiedKernelTrieFrom
  IxCCAiur.IxVM.ClaimVerify.loadRoleTableCircuit
  IxCCAiur.IxVM.ClaimVerify.roleEqnsSpec?
  IxCCAiur.IxVM.ClaimVerify.checkRoleEquationsPure
  IxCCAiur.IxVM.ClaimVerify.checkRoleEquationsStrictFO
  IxCCAiur.IxVM.ClaimVerify.checkBindingRoleShapesFO
  IxCCAiur.IxVM.ClaimVerify.roleBindingKindOkCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRoleBindingKindsCircuit
  IxCCAiur.IxVM.ClaimVerify.roleBindingKindOk
  IxCCAiur.IxVM.ClaimVerify.checkRoleBindingKinds
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqPure
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqDefeq
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqProof
  IxCCAiur.IxVM.ClaimVerify.collectCircuitFuel
  IxCCAiur.IxVM.ClaimVerify.collectOwnedNodeCircuit
  IxCCAiur.IxVM.ClaimVerify.collectAssumedNodeCircuit
  IxCCAiur.IxVM.ClaimVerify.recordLoadedConst
  IxCCAiur.IxVM.ClaimVerify.loadBlobsCircuit
  IxCCAiur.IxVM.ClaimVerify.loadEvProofsCircuit
  IxCCAiur.IxVM.ClaimVerify.resolveEvItemsCircuit
  IxCCAiur.IxVM.ClaimVerify.resolveEvEntriesCircuit
  IxCCAiur.IxVM.ClaimVerify.buildDeclsFromLoadedCircuit
  IxCCAiur.IxVM.ClaimVerify.resolveEvItems
  IxCCAiur.IxVM.ClaimVerify.resolveEvEntries
  IxCCAiur.IxVM.ClaimVerify.buildDeclsFromLoaded
  IxCCAiur.IxVM.ClaimVerify.listRevPrependDecl
  IxCCAiur.IxVM.ClaimVerify.listReverseDecl
  IxCCAiur.IxVM.ClaimVerify.isCanonicalNativeRecLC
  IxCCAiur.IxVM.ClaimVerify.filterOwnedStandaloneRecs
  IxCCAiur.IxVM.ClaimVerify.findFirstCanonicalAssumedRec
  IxCCAiur.IxVM.ClaimVerify.selectStandaloneRecsForInd
  IxCCAiur.IxVM.ClaimVerify.recKindsAllSupported
  IxCCAiur.IxVM.ClaimVerify.normCtorListForSynth
  IxCCAiur.IxVM.ClaimVerify.synthRecFromParts
  IxCCAiur.IxVM.ClaimVerify.synthRecIfMissingFallback
  IxCCAiur.IxVM.ClaimVerify.synthRecIfMissing
  IxCCAiur.IxVM.ClaimVerify.ownedStandaloneRecsMatchBlock
  IxCCAiur.IxVM.ClaimVerify.allIndOwnedRecsMatchBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.allIndOwnedRecsMatchBlock
  IxCCAiur.IxVM.ClaimVerify.isCanonicalPUnitMutsBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.isCanonicalPUnitMutsBlock
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorOkCircuitAux
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorOkCircuit
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorNoAsmAux
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorNoAsm
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorOkAux
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorOk
  IxCCAiur.IxVM.ClaimVerify.basisBlockMatchesKindCircuit
  IxCCAiur.IxVM.ClaimVerify.basisBlockMatchesKind
  IxCCAiur.IxVM.ClaimVerify.natOpAssumedRoles
  IxCCAiur.IxVM.ClaimVerify.isCanonicalBasisMutsBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyBasisRecPinCircuit
  IxCCAiur.IxVM.ClaimVerify.isCanonicalBasisMutsBlock
  IxCCAiur.IxVM.ClaimVerify.verifyBasisRecPin
  IxCCAiur.IxVM.ClaimVerify.verifyBasisStandaloneRecPin
  IxCCAiur.IxVM.ClaimVerify.verifyAssumedQuotPin
  IxCCAiur.IxVM.ClaimVerify.verifyAssumedQuotSoundPin
  IxCCAiur.IxVM.ClaimVerify.checkBindingAnchorsFinalFO
  IxCCAiur.IxVM.ClaimVerify.verifyAnchorPinOnConst
  IxCCAiur.IxVM.ClaimVerify.preloadConstsForWitCircuit
  IxCCAiur.IxVM.ClaimVerify.collectProjOwnerBlocksCircuit
  IxCCAiur.IxVM.ClaimVerify.collectWitnessContainerRefBlocksCircuit
  IxCCAiur.IxVM.ClaimVerify.addrListDisjointFrom
  IxCCAiur.IxVM.ClaimVerify.checkAdviceRefListCircuit
  IxCCAiur.IxVM.ClaimVerify.checkAdviceAddrsClosureCircuit
  IxCCAiur.IxVM.ClaimVerify.zetaElimIfHasLet
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotType
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotDefValCircuit
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotsMutsDefnLoopCircuit
  IxCCAiur.IxVM.ClaimVerify.checkOwnedPreSlotsAtCircuit
  IxCCAiur.IxVM.ClaimVerify.anyOwnedHasBinders
  IxCCAiur.IxVM.ClaimVerify.verifyPreSlotsSelfContainedCircuit
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotDefVal
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotsMutsDefnLoop
  IxCCAiur.IxVM.ClaimVerify.checkOwnedPreSlotsAt
  IxCCAiur.IxVM.ClaimVerify.verifyPreSlotsSelfContained
  IxCCAiur.IxVM.ClaimVerify.normAssumedIndType
  IxCCAiur.IxVM.ClaimVerify.normAssumedCtor
  IxCCAiur.IxVM.ClaimVerify.normAssumedCtorList
  IxCCAiur.IxVM.ClaimVerify.lookupAssumedCtorsA
  IxCCAiur.IxVM.ClaimVerify.buildNativeRecRhss
  IxCCAiur.IxVM.ClaimVerify.buildAssumedNativeRecCi
  IxCCAiur.IxVM.ClaimVerify.convertMutsIndBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.convertMutsDefnBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.convertMutsIndBlock
  IxCCAiur.IxVM.ClaimVerify.convertMutsDefnBlock
  IxCCAiur.IxVM.ClaimVerify.convertWRec
  IxCCAiur.IxVM.ClaimVerify.loadModelAdviceCircuit
  IxCCAiur.IxVM.ClaimVerify.blockIsModeledCircuit
  IxCCAiur.IxVM.ClaimVerify.blockIsModeled
  IxCCAiur.IxVM.ClaimVerify.parseModelPayloadHead
  IxCCAiur.IxVM.ClaimVerify.parseModelPayloadTail
  IxCCAiur.IxVM.ClaimVerify.skipModelWitnesses
  IxCCAiur.IxVM.ClaimVerify.parseTagN0SmallList
  IxCCAiur.IxVM.ClaimVerify.parseModelWitnessList
  IxCCAiur.IxVM.ClaimVerify.parseModelPayloadWitnessHead
  IxCCAiur.IxVM.ClaimVerify.wExprProjQuickCheck
  IxCCAiur.IxVM.ClaimVerify.peelLamsWExprNoShare
  IxCCAiur.IxVM.ClaimVerify.peelLamsWExprFuel
  IxCCAiur.IxVM.ClaimVerify.wExprAsVar0Fuel
  IxCCAiur.IxVM.ClaimVerify.wProjDefnTarget?
  IxCCAiur.IxVM.ClaimVerify.projStripPisAllFO
  IxCCAiur.IxVM.ClaimVerify.projMkLamsFO
  IxCCAiur.IxVM.ClaimVerify.projPiResultFO
  IxCCAiur.IxVM.ClaimVerify.projIotaLevelFO
  IxCCAiur.IxVM.ClaimVerify.projHeadIsFO
  IxCCAiur.IxVM.ClaimVerify.projInstPisOpenFO
  IxCCAiur.IxVM.ClaimVerify.projBvarsDescFO
  IxCCAiur.IxVM.ClaimVerify.projListLastExpr?
  IxCCAiur.IxVM.ClaimVerify.projListAppendExpr
  IxCCAiur.IxVM.ClaimVerify.projMkAppNFO
  IxCCAiur.IxVM.ClaimVerify.projBuildMotivesFO
  IxCCAiur.IxVM.ClaimVerify.projBuildMinorsFO
  IxCCAiur.IxVM.ClaimVerify.projRecValueFO
  IxCCAiur.IxVM.ClaimVerify.inferFieldSortFromType
  IxCCAiur.IxVM.ClaimVerify.checkRecMatchesStruct
  IxCCAiur.IxVM.ClaimVerify.findRecForStructMutsCircuit
  IxCCAiur.IxVM.ClaimVerify.findRecForStructCircuit
  IxCCAiur.IxVM.ClaimVerify.tryProjRewriteDefnCircuit
  IxCCAiur.IxVM.ClaimVerify.findRecForStructMuts
  IxCCAiur.IxVM.ClaimVerify.findRecForStruct
  IxCCAiur.IxVM.ClaimVerify.tryProjRewriteDefn
  IxCCAiur.IxVM.ClaimVerify.overlayCisList
  IxCCAiur.IxVM.ClaimVerify.rewriteMutsDefnDeclsCircuit
  IxCCAiur.IxVM.ClaimVerify.rewriteMutsDefnDecls
  IxCCAiur.IxVM.ClaimVerify.isModeledProjDefn
  IxCCAiur.IxVM.ClaimVerify.mutsHasModeledProjDefn
  IxCCAiur.IxVM.ClaimVerify.ctorKeysOfRecMajorCircuit
  IxCCAiur.IxVM.ClaimVerify.convertModelRecBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.collectBlockTypeAndCtorKeysCircuit
  IxCCAiur.IxVM.ClaimVerify.collectRecBlockMetaCircuit
  IxCCAiur.IxVM.ClaimVerify.ctorKeysOfRecMajor
  IxCCAiur.IxVM.ClaimVerify.convertModelRecBlock
  IxCCAiur.IxVM.ClaimVerify.collectBlockTypeAndCtorKeysAux
  IxCCAiur.IxVM.ClaimVerify.collectRecBlockMeta
  IxCCAiur.IxVM.ClaimVerify.insertSimpleModels
  IxCCAiur.IxVM.ClaimVerify.insertRecAndIotaModels
  IxCCAiur.IxVM.ClaimVerify.nthWUniv?
  IxCCAiur.IxVM.ClaimVerify.wUnivIsNotZero
  IxCCAiur.IxVM.ClaimVerify.wIndTypeSortNever
  IxCCAiur.IxVM.ClaimVerify.insertProjModelsLoop
  IxCCAiur.IxVM.ClaimVerify.insertProjModelsIfPresent
  IxCCAiur.IxVM.ClaimVerify.indBlockHasPriorModelsInTrie
  IxCCAiur.IxVM.ClaimVerify.indBlockHasPriorModelsInSeen
  IxCCAiur.IxVM.ClaimVerify.wExprMentionsSelfStackFuel
  IxCCAiur.IxVM.ClaimVerify.wExprHasNestedStackFuel
  IxCCAiur.IxVM.ClaimVerify.buildModelScanTablesAux
  IxCCAiur.IxVM.ClaimVerify.buildNestedCandTablesAux
  IxCCAiur.IxVM.ClaimVerify.collectNestedRefsStackFuel
  IxCCAiur.IxVM.ClaimVerify.collectCtorsNestedRefs
  IxCCAiur.IxVM.ClaimVerify.collectNestedContainerRefsCircuit
  IxCCAiur.IxVM.ClaimVerify.collectNestedContainerRefs
  IxCCAiur.IxVM.ClaimVerify.usedRefIdxsOfAssumedWConst
  IxCCAiur.IxVM.ClaimVerify.evItemsContainAddr
  IxCCAiur.IxVM.ClaimVerify.evEntriesContainAddr
  IxCCAiur.IxVM.ClaimVerify.collectWExprRefsFuel
  IxCCAiur.IxVM.ClaimVerify.collectWExprRefsFollowShareFuel
  IxCCAiur.IxVM.ClaimVerify.collectUsedShareIdxsFuel
  IxCCAiur.IxVM.ClaimVerify.recordRecurIdx
  IxCCAiur.IxVM.ClaimVerify.collectWExprRefsAndRecurFollowShareFuel
  IxCCAiur.IxVM.ClaimVerify.recordShareRecurIdx
  IxCCAiur.IxVM.ClaimVerify.collectUsedShareAndRecurFuel
  IxCCAiur.IxVM.ClaimVerify.collectWIndMutsOnlyRefs
  IxCCAiur.IxVM.ClaimVerify.collectWRecFollowShare
  IxCCAiur.IxVM.ClaimVerify.collectWIndMutsOnlyShareIdxs
  IxCCAiur.IxVM.ClaimVerify.collectWRecShareIdxs
  IxCCAiur.IxVM.ClaimVerify.collectWMutsAssumedRefs
  IxCCAiur.IxVM.ClaimVerify.zetaElimAssumedFuel
  IxCCAiur.IxVM.ClaimVerify.finalizeAssumedExpr
  IxCCAiur.IxVM.ClaimVerify.piResultSortAssumed
  IxCCAiur.IxVM.ClaimVerify.inferStructFieldSortsAssumed
  IxCCAiur.IxVM.ClaimVerify.structProjGuardsPure
  IxCCAiur.IxVM.ClaimVerify.nestedRuleShapeAssumed
  IxCCAiur.IxVM.ClaimVerify.wRecMajorIndBlockAddr?
  IxCCAiur.IxVM.ClaimVerify.findFirstMutsRecBlockAddr?
  IxCCAiur.IxVM.ClaimVerify.majorIndInfoCircuit
  IxCCAiur.IxVM.ClaimVerify.majorIndInfo
  IxCCAiur.IxVM.ClaimVerify.buildAssumedRecRules
  IxCCAiur.IxVM.ClaimVerify.mkOwnedSetItems
  IxCCAiur.IxVM.ClaimVerify.listAppendOwnedSetItem
  IxCCAiur.IxVM.ClaimVerify.workItemEnterAddrs
  IxCCAiur.IxVM.ClaimVerify.preloadIndRefsCircuit
  IxCCAiur.IxVM.ClaimVerify.collectOwnedSetEnvCircuitFuel
  IxCCAiur.IxVM.ClaimVerify.buildAssumedStandaloneRecCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsRecsCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsIndCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedInlineRecCisCircuit
  IxCCAiur.IxVM.ClaimVerify.convertAssumedCtorsCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedOneMutsDefnCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsDefnCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedSingletonCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedStandaloneRecCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsRecsCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsIndCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedInlineRecCis
  IxCCAiur.IxVM.ClaimVerify.convertAssumedCtors
  IxCCAiur.IxVM.ClaimVerify.buildAssumedOneMutsDefnCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsDefnCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedSingletonCis
  IxCCAiur.IxVM.ClaimVerify.loadBlockCachedCircuit
  IxCCAiur.IxVM.ClaimVerify.finishAssumedRefsCircuit
  IxCCAiur.IxVM.ClaimVerify.anyRecNotAssumed
  IxCCAiur.IxVM.ClaimVerify.hasOwnedStandaloneRecCircuit
  IxCCAiur.IxVM.ClaimVerify.blockPromotedToOwnedCircuit
  IxCCAiur.IxVM.ClaimVerify.blockIsModeledAtCircuit
  IxCCAiur.IxVM.ClaimVerify.hasOwnedStandaloneRec
  IxCCAiur.IxVM.ClaimVerify.blockPromotedToOwned
  IxCCAiur.IxVM.ClaimVerify.blockIsModeledAt
  IxCCAiur.IxVM.ClaimVerify.roleIdxIsNeverInstalled
  IxCCAiur.IxVM.ClaimVerify.isModelBasisRoleIdx
  IxCCAiur.IxVM.ClaimVerify.addrIsModelBasisRole
  IxCCAiur.IxVM.ClaimVerify.natListContains
  IxCCAiur.IxVM.ClaimVerify.wConstOwnerBlock?
  IxCCAiur.IxVM.ClaimVerify.wConstInfoIsMuts
  IxCCAiur.IxVM.ClaimVerify.wConstIsNonDefnDefn
  IxCCAiur.IxVM.ClaimVerify.wCtorsHasCidx
  IxCCAiur.IxVM.ClaimVerify.wConstIsValidProjInBlock
  IxCCAiur.IxVM.ClaimVerify.constUsedRefsOf
  IxCCAiur.IxVM.ClaimVerify.wProjDefnEligibleInBlock
  IxCCAiur.IxVM.ClaimVerify.insertIndCtorsProjsCircuit
  IxCCAiur.IxVM.ClaimVerify.insertBlockIndCtorProjsCircuit
  IxCCAiur.IxVM.ClaimVerify.insertIndCtorsProjs
  IxCCAiur.IxVM.ClaimVerify.insertBlockIndCtorProjs
  IxCCAiur.IxVM.ClaimVerify.wLastAllDomFuel
  IxCCAiur.IxVM.ClaimVerify.wRecFirstMotiveIndAddr?
  IxCCAiur.IxVM.ClaimVerify.loadConstForWitCircuit
  IxCCAiur.IxVM.ClaimVerify.preloadBlockRefsCircuit
  IxCCAiur.IxVM.ClaimVerify.blockIsModeledWithPreloadCircuit
  IxCCAiur.IxVM.ClaimVerify.checkProjTargetAssumedModeledCircuit
  IxCCAiur.IxVM.ClaimVerify.scanMutsDefnProjMajorsCircuit
  IxCCAiur.IxVM.ClaimVerify.findAssumedModeledMajorsCircuit
  IxCCAiur.IxVM.ClaimVerify.walkModelDepPathAuxCircuit
  IxCCAiur.IxVM.ClaimVerify.walkModelDepPathCircuit
  IxCCAiur.IxVM.ClaimVerify.recMatchesBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyOneModelWitnessCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyModelWitnessesCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyPromotedBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyPromotedBlocksCircuit
  IxCCAiur.IxVM.ClaimVerify.promoteAssumedModeledLoopCircuit
  IxCCAiur.IxVM.ClaimVerify.isAssumedStepNodeCircuit
  IxCCAiur.IxVM.ClaimVerify.stepAssumedAtCircuit
  IxCCAiur.IxVM.ClaimVerify.buildOwnedDeclsAtCircuit
  IxCCAiur.IxVM.ClaimVerify.isAssumedStepNode
  IxCCAiur.IxVM.ClaimVerify.stepAssumedAt
  IxCCAiur.IxVM.ClaimVerify.buildOwnedDeclsAt
  IxCCAiur.IxVM.ClaimVerify.seedCtorsStoredCircuit
  IxCCAiur.IxVM.ClaimVerify.seedMutsStoredCircuit
  IxCCAiur.IxVM.ClaimVerify.seedStoredCircuit
  IxCCAiur.IxVM.ClaimVerify.seedsStoredCircuit
  IxCCAiur.IxVM.ClaimVerify.seedCtorsStored
  IxCCAiur.IxVM.ClaimVerify.seedMutsStored
  IxCCAiur.IxVM.ClaimVerify.seedStored
  IxCCAiur.IxVM.ClaimVerify.seedsStored
  IxCCAiur.IxVM.ClaimVerify.checkNatOpStoredOkFinalFO
  IxCCAiur.IxVM.ClaimVerify.checkAllNatOpsStoredOkFO
  IxCCAiur.IxVM.ClaimVerify.nonInertBindingAddrs
  IxCCAiur.IxVM.ClaimVerify.listTakeConstInfo
  IxCCAiur.IxVM.ClaimVerify.listReverseConstInfo
  IxCCAiur.IxVM.ClaimVerify.listReverseInterleavedStep
  IxCCAiur.IxVM.ClaimVerify.planAnnotExpr
  IxCCAiur.IxVM.ClaimVerify.planPushCisIdemp
  IxCCAiur.IxVM.ClaimVerify.planPushCisStrict
  IxCCAiur.IxVM.ClaimVerify.planDeclCisFinal
  IxCCAiur.IxVM.ClaimVerify.planDeclsFinalLoop
  IxCCAiur.IxVM.ClaimVerify.planDeclsFinalFrom
  IxCCAiur.IxVM.ClaimVerify.planInterleavedLoopCircuit
  IxCCAiur.IxVM.ClaimVerify.planInterleavedLoop
  IxCCAiur.IxVM.ClaimVerify.execInterleavedFinalLoop
  IxCCAiur.IxVM.ClaimVerify.runInterleavedCircuit
  IxCCAiur.IxVM.ClaimVerify.runInterleaved
  IxCCAiur.IxVM.ClaimVerify.runInterleavedCircuitWith
  IxCCAiur.IxVM.ClaimVerify.runInterleavedWith
  IxCCAiur.IxVM.ClaimVerify.constsResolveFinal
  Ix.Kernel.mkFinalTrieGo
  Ix.Kernel.byteCrumbs4
  Ix.Kernel.mkFinalTrieFrom
  Ix.Kernel.mkFinalTrie
  Ix.Kernel.mkTrieOfEnv
  Ix.Kernel.FinalTrie.overlayList
  Ix.Kernel.constantInfoListContainsEqFO
  Ix.Kernel.assumedReservedBasisOkFO
  Ix.Kernel.assumedReservedBasisListOkFO
  Ix.Kernel.advanceAssumedIdempLoop
  Ix.Kernel.advanceAssumedListFinal
  Ix.Kernel.checkDeclsTrieFinalWithFinal
  Ix.Kernel.checkDeclsTrieFinalFromWithFinal
  Ix.Kernel.checkDeclsTrieFinalLoop
  Ix.Kernel.checkDeclTrieFinal
  Ix.Kernel.checkConstantValFinal
  Ix.Kernel.checkDefnValFinal
  Ix.Kernel.checkThmValFinal
  Ix.Kernel.checkOpaqueValFinal
  Ix.Kernel.checkBasisDeclFinal
  Ix.Kernel.installBasisDeclFinal
  Ix.Kernel.checkDivModEvidenceFinal
  Ix.Kernel.checkNative
  Ix.Kernel.checkNativeTail
  Ix.Kernel.checkNativePass
  Ix.Kernel.checkNativeRec
  Ix.Kernel.checkModeled
  Ix.Kernel.checkIndMember
  Ix.Kernel.checkIndRecs
  Ix.Kernel.checkProjIota
  Ix.Kernel.nativeParts?FO
  Ix.Kernel.checkNativeFast
  Ix.Kernel.checkNativeTailFast
  Ix.Kernel.checkNativePassFast
  Ix.Kernel.checkNativeRecFast
  Ix.Kernel.checkModeledFO
  Ix.Kernel.checkIndMemberFast
  Ix.Kernel.checkIndRecsFast
  Ix.Kernel.exprMetaMergeLetEFO
  Ix.Kernel.exprMetaMergeBinFO
  Ix.Kernel.slotMax1
  Ix.Kernel.maxNatLitSlotFinalNat
  Ix.Kernel.maxStrLitSlotFinalNat
  Ix.Kernel.mkBvarCold
  Ix.Kernel.mkBvarAddCold
  Ix.Kernel.Level.isAlwaysZero
  Ix.Kernel.Level.isNeverZero
  Ix.Kernel.natAddTyOkFinal
  Ix.Kernel.natAddSuccStepFinal
  Ix.Kernel.matchNatOffsetPairFO
  Ix.Kernel.checkDivModAppliedFinal
  Ix.Kernel.slotsNeverFO
  Ix.Kernel.collectAppSpineRev
  Ix.Kernel.peelBetaNeverFO
  Ix.Kernel.runBetaPeelNeverFO
  Ix.Kernel.iotaApplyRhsFO
  Ix.Kernel.proofFastPairFinal
  Ix.Kernel.ctorShortcutHeadFinal
  Ix.Kernel.closedCtorHeadFinal
  Ix.Kernel.classifyCtorPairFinal
  Ix.Kernel.recHeadFinal
  Ix.Kernel.classifyProjHeadFO
  Ix.Kernel.primIntNeg
  Ix.Kernel.primIntNatAbs
  Ix.Kernel.primIntAdd
  Ix.Kernel.primIntSub
  Ix.Kernel.primIntMul
  Ix.Kernel.primIntEdiv
  Ix.Kernel.primIntEmod
  Ix.Kernel.primIntBdiv
  Ix.Kernel.primIntBmod
  Ix.Kernel.primIntPow
  Ix.Kernel.primBitVecToNat
  Ix.Kernel.primBitVecUlt
  Ix.Kernel.primBytesEq
  Ix.Kernel.primBytesAppend
  Ix.Kernel.primBytesLen
  Ix.Kernel.primUtf8LastChar
  Ix.Kernel.primUtf8EncodePrepend
  Ix.Kernel.strLitWhnfStepFinal
  Ix.Kernel.strLitDefEqStepLFinal
  Ix.Kernel.strLitDefEqStepRFinal
  Ix.Kernel.classifyPrimRedFO
  Ix.Kernel.reducePrimFinal
  Ix.Kernel.reducePrimUn1Final
  Ix.Kernel.reducePrimBin2Final
  Ix.Kernel.reducePrimTri3Final
  Ix.Kernel.extractNatFinal
  Ix.Kernel.extractIntFinal
  Ix.Kernel.extractBvOfNatFinal
  Ix.Kernel.extractCharFinal
  Ix.Kernel.foldCharListFinal
  Ix.Kernel.mkIntExpr
  Ix.Kernel.mkStrDecEqReflExpr
  Ix.Kernel.mkFinalEnvWithPrim
  Ix.Kernel.intCtorsSupportedIdx
  Ix.Kernel.boolCtorsSupportedIdx
  Ix.Kernel.strToBASupportedIdx
  Ix.Kernel.strDecEqSupportedIdx
  Ix.Kernel.constListTouchesPrimOpFO
  IxCCAiur.IxVM.ClaimVerify.primEnableForPlan
  IxCCAiur.IxVM.ClaimVerify.primDisableBySteps
  Ix.Kernel.Role.toIdx
  Ix.Kernel.roleEqFO
  Ix.Kernel.derivedTag
  Ix.Kernel.derivedArg
  Ix.Kernel.derivedEqFO
  Ix.Kernel.isNativeRedCandidate
  Ix.Kernel.isPrimRedCandidate

attribute [circuit_split_fastpath]
  Ix.Kernel.whnfCoreFinal
  Ix.Kernel.exprEqFO
  Ix.Kernel.exprErasePwEqFO
  Ix.Kernel.exprMetaFO
  Ix.Kernel.bvarBoundFO
  Ix.Kernel.exprMaxLevelParamFO
  Ix.Kernel.maxConstSlotFinalNat
  Ix.Kernel.inferFinal
  Ix.Kernel.isNativeRedCandidate
  Ix.Kernel.isPrimRedCandidate
  Ix.Kernel.instantiateListClosedGo0FO
  Ix.Kernel.instantiateListClosedGoFO
  Ix.Kernel.instantiate1Go0FO
  Ix.Kernel.instantiate1GoFO

/-! ## C5 `IxVMIO` & `Blake3` Intrinsic Bindings (Zero Ixon Address Mutation) -/

attribute [circuit_intrinsic "ixvm.io.read_claim"]
  IxCCAiur.IxVM.Wire.ioReadClaim

attribute [circuit_intrinsic "ixvm.io.read_channel"]
  IxCCAiur.IxVM.Wire.ioReadChannel

attribute [circuit_intrinsic "ixvm.io.read_tag"]
  IxCCAiur.IxVM.Wire.ioReadTag

attribute [circuit_intrinsic "ixvm.io.read_stream"]
  IxCCAiur.IxVM.Wire.ioReadStream

attribute [circuit_intrinsic "ixvm.io.read_channel_words"]
  IxCCAiur.IxVM.Wire.ioReadChannelWords9

attribute [circuit_intrinsic "ixvm.io.read_tag_words"]
  IxCCAiur.IxVM.Wire.ioReadTagWords9

attribute [circuit_intrinsic "ixvm.io.read_auth_claim"]
  IxCCAiur.IxVM.Wire.ioReadAuthClaim

attribute [circuit_intrinsic "ixvm.io.read_auth_channel"]
  IxCCAiur.IxVM.Wire.ioReadAuthChannel9

attribute [circuit_intrinsic "blake3.hash"]
  IxCCAiur.IxVM.blake3PureBytes

attribute [circuit_intrinsic "blake3.hash_words"]
  IxCCAiur.IxVM.blake3PureWords

attribute [circuit_intrinsic "ixvm.bytes.digest_words_eq"]
  IxCCAiur.IxVM.Wire.digestWordsEq

attribute [circuit_intrinsic "ixvm.bytes.digest_to_stream"]
  IxCCAiur.IxVM.Wire.digestWordsToByteList

attribute [circuit_intrinsic "ixvm.bytes.prepend_digest"]
  IxCCAiur.IxVM.Wire.prependDigestWords

attribute [circuit_intrinsic "blake3.hash_leaf33"]
  IxCCAiur.IxVM.hashLeaf33Pure

attribute [circuit_intrinsic "blake3.hash_node65"]
  IxCCAiur.IxVM.hashNode65Pure

attribute [circuit_intrinsic "blake3.hash_proj"]
  IxCCAiur.IxVM.ClaimVerify.hashProjSmallCircuit

attribute [circuit_intrinsic "ixvm.bytes.byte_crumbs4"]
  Ix.Kernel.byteCrumbs4

attribute [circuit_intrinsic "ixvm.codec.read_tag0"]
  IxCCAiur.IxVM.Wire.parseTagN0

attribute [circuit_intrinsic "ixvm.codec.read_tag2"]
  IxCCAiur.IxVM.Wire.parseTagN2

attribute [circuit_intrinsic "ixvm.codec.read_tag4"]
  IxCCAiur.IxVM.Wire.parseTagN4

attribute [circuit_intrinsic "ixvm.codec.read_addr32"]
  IxCCAiur.IxVM.Wire.parseAddrWords

attribute [circuit_intrinsic "ixvm.codec.read_bytes_slice"]
  IxCCAiur.IxVM.Wire.parseBytesN

attribute [circuit_intrinsic "ixvm.codec.skip_bytes_n"]
  IxCCAiur.IxVM.Wire.skipBytesN

attribute [circuit_intrinsic "ixvm.codec.write_u32_le"]
  IxCCAiur.IxVM.Wire.prependWordLE

attribute [circuit_intrinsic "ixvm.codec.write_tag0"]
  IxCCAiur.IxVM.IxonWire.prependTagN0

attribute [circuit_intrinsic "ixvm.codec.write_tag4"]
  IxCCAiur.IxVM.IxonWire.prependTagN4

attribute [circuit_intrinsic "ixvm.map.addr_insert"]
  IxCCAiur.IxVM.IxonWire.addrNatInsert

attribute [circuit_intrinsic "ixvm.map.addr_find_or_default"]
  IxCCAiur.IxVM.IxonWire.addrNatLookup

attribute [circuit_intrinsic "ixvm.map.addr_insert"]
  IxCCAiur.IxVM.ClaimVerify.constTrieInsert

attribute [circuit_intrinsic "ixvm.map.addr_find"]
  IxCCAiur.IxVM.ClaimVerify.constTrieLookup

attribute [circuit_intrinsic "ixvm.prim.int_neg"]
  Ix.Kernel.primIntNeg

attribute [circuit_intrinsic "ixvm.prim.int_nat_abs"]
  Ix.Kernel.primIntNatAbs

attribute [circuit_intrinsic "ixvm.prim.int_add"]
  Ix.Kernel.primIntAdd

attribute [circuit_intrinsic "ixvm.prim.int_sub"]
  Ix.Kernel.primIntSub

attribute [circuit_intrinsic "ixvm.prim.int_mul"]
  Ix.Kernel.primIntMul

attribute [circuit_intrinsic "ixvm.prim.int_ediv"]
  Ix.Kernel.primIntEdiv

attribute [circuit_intrinsic "ixvm.prim.int_emod"]
  Ix.Kernel.primIntEmod

attribute [circuit_intrinsic "ixvm.prim.int_bdiv"]
  Ix.Kernel.primIntBdiv

attribute [circuit_intrinsic "ixvm.prim.int_bmod"]
  Ix.Kernel.primIntBmod

attribute [circuit_intrinsic "ixvm.prim.int_pow"]
  Ix.Kernel.primIntPow

attribute [circuit_intrinsic "ixvm.prim.bitvec_to_nat"]
  Ix.Kernel.primBitVecToNat

attribute [circuit_intrinsic "ixvm.prim.bitvec_ult"]
  Ix.Kernel.primBitVecUlt

attribute [circuit_intrinsic "ixvm.prim.str_eq"]
  Ix.Kernel.primBytesEq

attribute [circuit_intrinsic "ixvm.prim.str_append"]
  Ix.Kernel.primBytesAppend

attribute [circuit_intrinsic "ixvm.prim.str_byte_size"]
  Ix.Kernel.primBytesLen

attribute [circuit_intrinsic "ixvm.prim.str_last_char"]
  Ix.Kernel.primUtf8LastChar

attribute [circuit_intrinsic "ixvm.prim.str_utf8_encode"]
  Ix.Kernel.primUtf8EncodePrepend

/-! ## Unmodified `Ix.Kernel` Pure-Knot & `SilentM` Inlining Directives

Inlining the open-recursion record constructors (`fueledOps`, `pureFns`,
`coreKnot`, `fueledOpsSilent`, `coreKnotSilent`) and thin wrapper entry points
eliminates higher-order record dispatchers during ANF defunctionalization while
leaving `IxCK/**` 100% untouched. -/

attribute [circuit_inline]
  Except.bind
  Except.pure
  Except.map
  Bind.bind
  Pure.pure
  Ix.Kernel.SilentM.pure
  Ix.Kernel.SilentM.bind
  Ix.Kernel.toSilent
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
  Ix.Kernel.fueledOpsSilent
  Ix.Kernel.coreKnotSilent
  Ix.Kernel.whnfCoreSilent
  Ix.Kernel.whnfSilent
  Ix.Kernel.inferTypeSilent
  Ix.Kernel.isDefEqSilent
  Ix.Kernel.annotateSilent
  Ix.Kernel.ensureSortSilent
  Ix.Kernel.indexedFind?
  Ix.Kernel.indexedFindProj?
  Ix.Kernel.finalFind?
  Ix.Kernel.finalFindProj?
  Ix.Kernel.mkFinalEnvAt0
  Ix.Kernel.FinalEnv.hasStr
  Ix.Kernel.FinalEnv.hasPUnit
  Ix.Kernel.FinalEnv.prim
  Ix.Kernel.FinalEnv.hasIntCtors
  Ix.Kernel.FinalEnv.hasBoolCtors
  Ix.Kernel.FinalEnv.hasStrToBA
  Ix.Kernel.FinalEnv.hasStrDecEq
  Ix.Kernel.refreshFinalEnvCaps
  Ix.Kernel.isUnitLikeTyFinal
  Ix.Kernel.addedNoBackAuxOneIdx
  Ix.Kernel.slotAdvance?
  Ix.Kernel.FinalTrie.overlay
  Ix.Kernel.KeyTrie.empty
  Ix.Kernel.KeyNode.empty
  Ix.Kernel.IdTrie.empty
  Ix.Kernel.Env.empty
  Ix.Kernel.KeyTrie.contains
  Ix.Kernel.AddrTrie.find?
  Ix.Kernel.AddrTrie.upsert
  Ix.Kernel.AddrTrie.insert
  Ix.Kernel.RoleTrie.find?
  Ix.Kernel.RoleTrie.upsert
  Ix.Kernel.RoleTrie.insert
  Ix.Kernel.ByteCursor.ofAddress
  Ix.Kernel.crumbTag
  Ix.Kernel.crumbEqFO
  Ix.Kernel.keyIsCompilerTrustFO
  Ix.Kernel.keyIsCompilerTrustAxiomFO
  Ix.Kernel.keyIsCompilerTrustOpaqueFO
  Ix.Kernel.addressEq
  Ix.Kernel.stringEqFO
  Ix.Kernel.optConstantInfoEqFO
  Ix.Kernel.optIsEqAFO
  Ix.Kernel.AddrTrie.insertKeyNode
  Ix.Kernel.RoleTrie.insertKeyNode
  Ix.Kernel.IdTrie.insertKeyNode
  Ix.Kernel.KeyNode.insertPathOpt
  Ix.Kernel.levelIsZeroFO
  Ix.Kernel.Level.geranSubIsZeroFO
  Ix.Kernel.natMaxFO
  Ix.Kernel.bvarBoundFO
  Ix.Kernel.fvarBoundFO
  Ix.Kernel.hasLetProjFO
  Ix.Kernel.hasLetFO
  Ix.Kernel.clampDepthWithFO
  Ix.Kernel.clampDepthFO
  Ix.Kernel.clampDepthPairFO
  Ix.Kernel.fvarBoundDeepLeFO
  Ix.Kernel.wscopedFO
  Ix.Kernel.looseBVarsBoundedFO
  Ix.Kernel.hasFvarFO
  Ix.Kernel.instantiate1FO
  Ix.Kernel.instantiateListClosedFO
  Ix.Kernel.liftLooseBVarsFO
  Ix.Kernel.instantiate1LiftFO
  Ix.Kernel.abstract1FO
  Ix.Kernel.abstractRangeFO
  Ix.Kernel.applyUnfoldInfo
  Ix.Kernel.projEntryTypeAtClosedFO?
  Ix.Kernel.exprAsSort?
  Ix.Kernel.exprAsFvarIdx?
  Ix.Kernel.exprAsConst?
  Ix.Kernel.exprAsLam?
  Ix.Kernel.exprAsForall?
  Ix.Kernel.exprAsProj?
  Ix.Kernel.exprAsStrLit?
  Ix.Kernel.ciAsCtorInfo?
  Ix.Kernel.ciAsIndInfo?
  Ix.Kernel.ciAsRecInfo?
  Ix.Kernel.classifyWhnfKind
  Ix.Kernel.classifyLitFO
  Ix.Kernel.exprIsLitFO
  Ix.Kernel.natAddLitFO
  Ix.Kernel.exprIsLamFO
  Ix.Kernel.exprNeedsWhnfCoreFO
  Ix.Kernel.proofFastIsYesFO
  Ix.Kernel.proofFastIsNoFO
  Ix.Kernel.pwIsPropFO
  Ix.Kernel.capsNeverZeroFO
  Ix.Kernel.reducibilityHintSameRegularFO
  Ix.Kernel.iotaCertsFinal
  Ix.Kernel.liftOptSilent
  Ix.Kernel.isNatBinOp
  Ix.Kernel.isNatRedCandidate
  Ix.Kernel.isPrimUn1KeyFO
  Ix.Kernel.isPrimBin2KeyFO
  Ix.Kernel.PrimEnable.any
  Ix.Kernel.SignedNat.norm
  Ix.Kernel.isPrimArity1Role
  Ix.Kernel.isPrimArity2Role
  Ix.Kernel.isPrimArity3Role
  Ix.Kernel.isIntUn1Role
  Ix.Kernel.intUn1CapOk
  Ix.Kernel.isStrLitUn1Role
  Ix.Kernel.strLitUn1CapOk
  Ix.Kernel.isIntBin2Role
  Ix.Kernel.isIntNatRole
  Ix.Kernel.isStrLitBin2Role
  Ix.Kernel.strLitBin2CapOk
  Ix.Kernel.stuckEtaROrIrrel
  Ix.Kernel.stuckStrLitROrEtaROrIrrel
  Ix.Kernel.classifyStuckLitLFO
  Ix.Kernel.classifyStuckConstFO
  Ix.Kernel.classifyStuckAppFO
  Ix.Kernel.keyIsEnabledPrimOpFO
  Ix.Kernel.primBytesIsEmpty
  Ix.Kernel.primCharUtf8Size
  Ix.Kernel.isValidCharScalarFO
  Ix.Kernel.Utf8Buf.empty
  Ix.Kernel.Utf8Buf.prependChar
  Ix.Kernel.Utf8Buf.toString
  Ix.Kernel.primStringAppend
  Ix.Kernel.isLevelZero1FO
  Ix.Kernel.isCharConstFO
  Ix.Kernel.ensureSortFinal
  Ix.Kernel.isDefEqFinal
  Ix.Kernel.Level.leqPure
  Ix.Kernel.Level.isEquivPure

/-! ## Hot/Cold Chip Grouping Presets (Zero Ixon Address Mutation, Zero `IxCK/**` Edits)

Packs cold/shared sub-circuits into balanced function groups (matching the
hand-written `IxVM` grouping strategy) while keeping top-level entrypoints
singleton (`IxVM::verify_claim`) and separating hot radix/wire loops from
cold claim-setup paths. -/

attribute [circuit_group "ixvm_wire"]
  IxCCAiur.IxVM.Wire.parseClaimHeader
  IxCCAiur.IxVM.Wire.finishClaimHeader
  IxCCAiur.IxVM.Wire.parseAddrWords
  IxCCAiur.IxVM.Wire.skipBytesN
  IxCCAiur.IxVM.Wire.parseBytesN
  IxCCAiur.IxVM.Wire.parseTagN0
  IxCCAiur.IxVM.Wire.parseTagN2
  IxCCAiur.IxVM.Wire.parseTagN4
  IxCCAiur.IxVM.Wire.prependWordLE
  IxCCAiur.IxVM.Wire.prependDigestWords
  IxCCAiur.IxVM.Wire.digestWordsToByteList
  IxCCAiur.IxVM.Wire.digestWordsEq
  IxCCAiur.IxVM.Wire.digestWordsInList

attribute [circuit_group "ixvm_trie"]
  IxCCAiur.IxVM.IxonWire.quadOfCrumb
  IxCCAiur.IxVM.IxonWire.mkRadixKey
  IxCCAiur.IxVM.IxonWire.radixKeyQuadAtRem
  IxCCAiur.IxVM.IxonWire.addrNatPick
  IxCCAiur.IxVM.IxonWire.addrNatLookupAux
  IxCCAiur.IxVM.IxonWire.addrNatLookupLeaf
  IxCCAiur.IxVM.IxonWire.addrNatLookup
  IxCCAiur.IxVM.IxonWire.addrNatSplitLeaf
  IxCCAiur.IxVM.IxonWire.addrNatInsertLeaf
  IxCCAiur.IxVM.IxonWire.addrNatInsertAux
  IxCCAiur.IxVM.IxonWire.addrNatInsert
  IxCCAiur.IxVM.IxonWire.blobTriePick
  IxCCAiur.IxVM.IxonWire.blobTrieLookup
  IxCCAiur.IxVM.IxonWire.blobTrieLookupAux
  IxCCAiur.IxVM.IxonWire.blobTrieLookupLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieInsert
  IxCCAiur.IxVM.IxonWire.blobTrieSplitLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieInsertLeaf
  IxCCAiur.IxVM.IxonWire.blobTrieInsertAux
  IxCCAiur.IxVM.IxonWire.idxBoolLookup
  IxCCAiur.IxVM.IxonWire.idxBoolInsertFuel
  IxCCAiur.IxVM.IxonWire.idxDigestLookup
  IxCCAiur.IxVM.IxonWire.idxDigestBlockLookup
  IxCCAiur.IxVM.IxonWire.idxDigestBlockInsertFuel
  IxCCAiur.IxVM.IxonWire.idxKeyLookup
  IxCCAiur.IxVM.IxonWire.idxKeyBlockLookup
  IxCCAiur.IxVM.IxonWire.idxKeyBlockInsertFuel
  IxCCAiur.IxVM.IxonWire.idxLevelLookup
  IxCCAiur.IxVM.IxonWire.idxLevelInsertFuel
  IxCCAiur.IxVM.IxonWire.idxExprLookup
  IxCCAiur.IxVM.IxonWire.idxExprInsertFuel
  IxCCAiur.IxVM.IxonWire.idxWExprLookup
  IxCCAiur.IxVM.IxonWire.idxWExprBlockLookup
  IxCCAiur.IxVM.IxonWire.idxWExprBlockInsertFuel
  IxCCAiur.IxVM.IxonWire.idxShareSlotLookup
  IxCCAiur.IxVM.IxonWire.idxShareSlotBlockLookup
  IxCCAiur.IxVM.IxonWire.idxShareSlotBlockInsertFuel
  IxCCAiur.IxVM.IxonWire.lookupVariantExprs
  IxCCAiur.IxVM.IxonWire.lookupVariantNodes
  IxCCAiur.IxVM.IxonWire.insertVariantNodesFirst
  IxCCAiur.IxVM.IxonWire.idxBinderLookup
  IxCCAiur.IxVM.IxonWire.idxBinderInsertFuel
  IxCCAiur.IxVM.IxonWire.lookupBinderTree
  IxCCAiur.IxVM.ClaimVerify.constTriePick
  IxCCAiur.IxVM.ClaimVerify.constTrieLookupAux
  IxCCAiur.IxVM.ClaimVerify.constTrieLookupLeaf
  IxCCAiur.IxVM.ClaimVerify.constTrieLookup
  IxCCAiur.IxVM.ClaimVerify.constTrieSplitLeaf
  IxCCAiur.IxVM.ClaimVerify.constTrieInsertLeaf
  IxCCAiur.IxVM.ClaimVerify.constTrieInsertAux
  IxCCAiur.IxVM.ClaimVerify.constTrieInsert
  IxCCAiur.IxVM.ClaimVerify.recsTrieLookup
  IxCCAiur.IxVM.ClaimVerify.recsTrieLookupAux
  IxCCAiur.IxVM.ClaimVerify.recsTrieCons
  IxCCAiur.IxVM.ClaimVerify.recsTrieConsAux
  IxCCAiur.IxVM.IxonWire.addrModelLookup
  IxCCAiur.IxVM.IxonWire.addrModelLookupAux
  IxCCAiur.IxVM.IxonWire.addrModelInsert
  IxCCAiur.IxVM.IxonWire.addrModelInsertAux
  IxCCAiur.IxVM.IxonWire.addrDigestLookup
  IxCCAiur.IxVM.IxonWire.addrDigestLookupAux
  IxCCAiur.IxVM.IxonWire.addrDigestInsert
  IxCCAiur.IxVM.IxonWire.addrDigestInsertAux
  IxCCAiur.IxVM.blobTrieOfList
  IxCCAiur.IxVM.addrNatTrieOfList

attribute [circuit_group "ixvm_skip"]
  IxCCAiur.IxVM.IxonWire.skipTagN0ListCountAux
  IxCCAiur.IxVM.IxonWire.skipWUnivFuel
  IxCCAiur.IxVM.IxonWire.skipWUnivList
  IxCCAiur.IxVM.IxonWire.skipWExprFuel
  IxCCAiur.IxVM.IxonWire.skipWExprListFuel
  IxCCAiur.IxVM.IxonWire.skipTagN0ListFast
  IxCCAiur.IxVM.IxonWire.skipWExprColdFastFuel
  IxCCAiur.IxVM.IxonWire.skipWExprListFastFuel
  IxCCAiur.IxVM.IxonWire.skipWBinderNode
  IxCCAiur.IxVM.IxonWire.skipWBinderNodeList
  IxCCAiur.IxVM.IxonWire.skipWBinderBlockList
  IxCCAiur.IxVM.IxonWire.skipWBinderSectionExact
  IxCCAiur.IxVM.IxonWire.skipConstTailForReveal

attribute [circuit_group "ixvm_hot_skip_expr"]
  IxCCAiur.IxVM.IxonWire.skipWExprFastFuel

attribute [circuit_group "ixvm_hot_parse_expr"]
  IxCCAiur.IxVM.IxonWire.parseWExprFuel

attribute [circuit_group "ixvm_hot_parse_ref"]
  IxCCAiur.IxVM.IxonWire.parseWRef

attribute [circuit_group "ixvm_hot_parse_app_fold"]
  IxCCAiur.IxVM.IxonWire.parseWAppHeadFuel
  IxCCAiur.IxVM.IxonWire.parseWAppFoldFuel

attribute [circuit_group "ixvm_warm_parse_expr"]
  IxCCAiur.IxVM.IxonWire.parseWExprWarmFuel

attribute [circuit_group "ixvm_hot_parse_binder_fold"]
  IxCCAiur.IxVM.IxonWire.parseWLamFoldFuel
  IxCCAiur.IxVM.IxonWire.parseWAllFoldFuel

attribute [circuit_group "ixvm_hot_parse_expr_list"]
  IxCCAiur.IxVM.IxonWire.parseWExprListFuel

attribute [circuit_group "ixvm_hot_parse_univ"]
  IxCCAiur.IxVM.IxonWire.parseWUnivFuel
  IxCCAiur.IxVM.IxonWire.parseWUnivList

attribute [circuit_group "ixvm_ixon_dec"]
  IxCCAiur.IxVM.IxonWire.parseTagN0List
  IxCCAiur.IxVM.IxonWire.parseWRefPoly
  IxCCAiur.IxVM.IxonWire.parseWExprColdFuel
  IxCCAiur.IxVM.IxonWire.wExprHasShareFuel
  IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs
  IxCCAiur.IxVM.IxonWire.parseWConstantAssumedWithRefs
  IxCCAiur.IxVM.IxonWire.parseWConstantExact
  IxCCAiur.IxVM.IxonWire.parseWConstInfo
  IxCCAiur.IxVM.IxonWire.parseWConstFlag13
  IxCCAiur.IxVM.IxonWire.parseAddrWordsList
  IxCCAiur.IxVM.IxonWire.parseWDef
  IxCCAiur.IxVM.IxonWire.parseWRec
  IxCCAiur.IxVM.IxonWire.parseWAxiom
  IxCCAiur.IxVM.IxonWire.parseWQuot
  IxCCAiur.IxVM.IxonWire.parseWInd
  IxCCAiur.IxVM.IxonWire.parseWCtor
  IxCCAiur.IxVM.IxonWire.wMutConstsAllDefn
  IxCCAiur.IxVM.IxonWire.wMutConstsNoDefn
  IxCCAiur.IxVM.IxonWire.parseWMutConstsAux
  IxCCAiur.IxVM.IxonWire.parseWMutConsts
  IxCCAiur.IxVM.IxonWire.parseWBinderBlockList
  IxCCAiur.IxVM.IxonWire.parseWBinderBlockListTypOnly
  IxCCAiur.IxVM.IxonWire.parseWBinderNodeList
  IxCCAiur.IxVM.IxonWire.parseWBinderNode
  IxCCAiur.IxVM.IxonWire.parseWBinderNodeCold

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
  IxCCAiur.IxVM.ClaimVerify.hashLeaf33Circuit
  IxCCAiur.IxVM.ClaimVerify.hashNode65Circuit
  IxCCAiur.IxVM.ClaimVerify.hashProjSmallCircuit
  IxCCAiur.IxVM.ClaimVerify.parseATreeBodyCircuit
  IxCCAiur.IxVM.ClaimVerify.loadAssumptionTreeCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyContainsCircuit
  IxCCAiur.IxVM.Store.readAuth
  IxCCAiur.IxVM.blake3PureBytes
  IxCCAiur.IxVM.parseATreeBodyPure
  IxCCAiur.IxVM.loadAssumptionTreeStore
  IxCCAiur.IxVM.axiomsTreeOkStore
  IxCCAiur.IxVM.checkTrailingEvalRootStore
  IxCCAiur.IxVM.verifyContainsStore
  IxCCAiur.IxVM.verifyRevealStore
  IxCCAiur.IxVM.verifyBindingStore
  IxCCAiur.IxVM.verifyCheckStore
  IxCCAiur.IxVM.verifyCheckEnvStore
  IxCCAiur.IxVM.verifyEvalStore
  IxCCAiur.IxVM.verifyClaimStore

attribute [circuit_group "ixvm_reveal_parse"]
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

attribute [circuit_group "ixvm_reveal_check"]
  IxCCAiur.IxVM.ClaimVerify.verifyRevealCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyRevealStreamCircuit
  IxCCAiur.IxVM.ClaimVerify.checkOptExprStreamCircuit
  IxCCAiur.IxVM.ClaimVerify.skipFieldModesAux
  IxCCAiur.IxVM.ClaimVerify.skipWDefStream
  IxCCAiur.IxVM.ClaimVerify.skipWRecRulesStream
  IxCCAiur.IxVM.ClaimVerify.skipWRecStream
  IxCCAiur.IxVM.ClaimVerify.skipWCtorsStream
  IxCCAiur.IxVM.ClaimVerify.skipWIndStream
  IxCCAiur.IxVM.ClaimVerify.checkRevealDefStreamCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealRecRulesStreamCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealRecStreamCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealCtorsStreamAux
  IxCCAiur.IxVM.ClaimVerify.checkRevealIndStreamCircuit
  IxCCAiur.IxVM.ClaimVerify.checkOneMutStreamCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRevealMutStreamAux
  IxCCAiur.IxVM.ClaimVerify.checkRevealFlag13StreamCircuit

attribute [circuit_group "ixvm_roles"]
  IxCCAiur.IxVM.IxonWire.parseWRoleTableExact
  IxCCAiur.IxVM.IxonWire.parseRoleBindings
  IxCCAiur.IxVM.IxonWire.parseRoleBindingsAux
  IxCCAiur.IxVM.IxonWire.parseRoleEvEntries
  IxCCAiur.IxVM.IxonWire.parseRoleEvItems
  IxCCAiur.IxVM.IxonWire.checkWRoleTable
  IxCCAiur.IxVM.IxonWire.allRolesBoundB
  IxCCAiur.IxVM.IxonWire.checkBindingsClosure
  IxCCAiur.IxVM.IxonWire.checkEvEntriesValid
  IxCCAiur.IxVM.IxonWire.checkBindingsHaveEv
  IxCCAiur.IxVM.ClaimVerify.loadRoleTableCircuit
  IxCCAiur.IxVM.loadRoleTableStore
  IxCCAiur.IxVM.ClaimVerify.roleEqnsSpec?
  IxCCAiur.IxVM.ClaimVerify.checkRoleEquationsPure
  IxCCAiur.IxVM.ClaimVerify.checkRoleEquationsStrictFO
  IxCCAiur.IxVM.ClaimVerify.checkBindingAnchorsFinalFO
  IxCCAiur.IxVM.ClaimVerify.checkBindingRoleShapesFO
  IxCCAiur.IxVM.ClaimVerify.verifyAnchorPinOnConst
  IxCCAiur.IxVM.ClaimVerify.roleBindingKindOkCircuit
  IxCCAiur.IxVM.ClaimVerify.checkRoleBindingKindsCircuit
  IxCCAiur.IxVM.ClaimVerify.roleBindingKindOk
  IxCCAiur.IxVM.ClaimVerify.checkRoleBindingKinds
  IxCCAiur.IxVM.ClaimVerify.checkRoleEquationsAux
  IxCCAiur.IxVM.ClaimVerify.checkEqEvPairs
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqPure
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqDefeq
  IxCCAiur.IxVM.ClaimVerify.checkOneRoleEqProof
  IxCCAiur.IxVM.ClaimVerify.constsResolveFinal

attribute [circuit_group "ixvm_collect"]
  IxCCAiur.IxVM.ClaimVerify.collectCircuitFuel
  IxCCAiur.IxVM.ClaimVerify.collectOwnedNodeCircuit
  IxCCAiur.IxVM.ClaimVerify.recordLoadedConst
  IxCCAiur.IxVM.ClaimVerify.loadBlobsCircuit
  IxCCAiur.IxVM.ClaimVerify.loadEvProofsCircuit
  IxCCAiur.IxVM.ClaimVerify.loadOneEvConstCircuit
  IxCCAiur.IxVM.collectStoreFuel
  IxCCAiur.IxVM.collectOwnedNodeStore
  IxCCAiur.IxVM.loadBlobsStore
  IxCCAiur.IxVM.loadOneEvConstStore
  IxCCAiur.IxVM.loadEvProofsStore
  IxCCAiur.IxVM.constHintTagStore
  IxCCAiur.IxVM.ClaimVerify.resolveEvItemsCircuit
  IxCCAiur.IxVM.ClaimVerify.resolveEvEntriesCircuit
  IxCCAiur.IxVM.ClaimVerify.buildDeclsFromLoadedCircuit
  IxCCAiur.IxVM.ClaimVerify.resolveEvItems
  IxCCAiur.IxVM.ClaimVerify.resolveEvEntries
  IxCCAiur.IxVM.ClaimVerify.buildDeclsFromLoaded
  IxCCAiur.IxVM.ClaimVerify.listRevPrependDecl
  IxCCAiur.IxVM.ClaimVerify.listReverseDecl
  IxCCAiur.IxVM.ClaimVerify.isCanonicalNativeRecLC
  IxCCAiur.IxVM.ClaimVerify.filterOwnedStandaloneRecs
  IxCCAiur.IxVM.ClaimVerify.findFirstCanonicalAssumedRec
  IxCCAiur.IxVM.ClaimVerify.selectStandaloneRecsForInd
  IxCCAiur.IxVM.ClaimVerify.recKindsAllSupported
  IxCCAiur.IxVM.ClaimVerify.normCtorListForSynth
  IxCCAiur.IxVM.ClaimVerify.synthRecFromParts
  IxCCAiur.IxVM.ClaimVerify.synthRecIfMissingFallback
  IxCCAiur.IxVM.ClaimVerify.synthRecIfMissing
  IxCCAiur.IxVM.ClaimVerify.ownedStandaloneRecsMatchBlock
  IxCCAiur.IxVM.ClaimVerify.allIndOwnedRecsMatchBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.allIndOwnedRecsMatchBlock
  IxCCAiur.IxVM.ClaimVerify.isCanonicalPUnitMutsBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.isCanonicalPUnitMutsBlock
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorOkCircuitAux
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorOkCircuit
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorNoAsmAux
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorNoAsm
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorOkAux
  IxCCAiur.IxVM.ClaimVerify.allMutsRecsMajorOk
  IxCCAiur.IxVM.ClaimVerify.natOpAssumedRoles
  IxCCAiur.IxVM.ClaimVerify.isCanonicalBasisMutsBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyBasisRecPinCircuit
  IxCCAiur.IxVM.ClaimVerify.isCanonicalBasisMutsBlock
  IxCCAiur.IxVM.ClaimVerify.verifyBasisRecPin
  IxCCAiur.IxVM.ClaimVerify.verifyBasisStandaloneRecPin
  IxCCAiur.IxVM.ClaimVerify.verifyAssumedQuotPin
  IxCCAiur.IxVM.ClaimVerify.verifyAssumedQuotSoundPin
  IxCCAiur.IxVM.ClaimVerify.basisBlockMatchesKindCircuit
  IxCCAiur.IxVM.ClaimVerify.basisBlockMatchesKind
  IxCCAiur.IxVM.ClaimVerify.convertMutsIndBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.convertMutsDefnBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.convertMutsIndBlock
  IxCCAiur.IxVM.ClaimVerify.convertMutsDefnBlock
  IxCCAiur.IxVM.ClaimVerify.listAppendConstInfo
  IxCCAiur.IxVM.ClaimVerify.listAppendKey
  IxCCAiur.IxVM.ClaimVerify.listAppendDecl
  IxCCAiur.IxVM.ClaimVerify.convertWCtorsCircuit
  IxCCAiur.IxVM.ClaimVerify.convertWCtors
  IxCCAiur.IxVM.ClaimVerify.convertWRec
  IxCCAiur.IxVM.ClaimVerify.convertWRecRules
  IxCCAiur.IxVM.IxonWire.takeNatChunk4
  IxCCAiur.IxVM.IxonWire.takeNatChunk3
  IxCCAiur.IxVM.IxonWire.decodeNatBlobResFuel
  IxCCAiur.IxVM.IxonWire.convNatLit?
  IxCCAiur.IxVM.IxonWire.convStrLit?
  IxCCAiur.IxVM.IxonWire.validateUtf8ByteList
  IxCCAiur.IxVM.IxonWire.validateUtf8Multi
  IxCCAiur.IxVM.IxonWire.wBinderNodeToMetaWith?
  IxCCAiur.IxVM.IxonWire.convPlainSlotColdFuel
  IxCCAiur.IxVM.IxonWire.annotShareMultiSlot
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotColdFuel
  IxCCAiur.IxVM.IxonWire.annotShareVariants
  IxCCAiur.IxVM.IxonWire.mkRootConvCtx
  IxCCAiur.IxVM.IxonWire.convertRootUnannotFallback
  IxCCAiur.IxVM.IxonWire.recordConstRefIdx
  IxCCAiur.IxVM.IxonWire.recordNatBlobRefIdx
  IxCCAiur.IxVM.IxonWire.recordStrBlobRefIdx
  IxCCAiur.IxVM.ClaimVerify.evItemsContainAddr
  IxCCAiur.IxVM.ClaimVerify.evEntriesContainAddr
  IxCCAiur.IxVM.IxonWire.buildSharingTree
  IxCCAiur.IxVM.IxonWire.buildBinderTables
  IxCCAiur.IxVM.IxonWire.buildBinderTablesAux
  IxCCAiur.IxVM.IxonWire.wSingletonToDeclPre
  IxCCAiur.IxVM.IxonWire.wSingletonToDeclPreWith
  IxCCAiur.IxVM.IxonWire.wSingletonToDecl

attribute [circuit_group "ixvm_hot_collect_refs"]
  IxCCAiur.IxVM.ClaimVerify.collectWExprRefsFuel

attribute [circuit_group "ixvm_hot_conv_expr"]
  IxCCAiur.IxVM.IxonWire.convPlainSlotFuel

attribute [circuit_group "ixvm_hot_annot_expr"]
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotFuel

attribute [circuit_group "ixvm_hot_annot_ref"]
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotRef

attribute [circuit_group "ixvm_hot_annot_share_v0"]
  IxCCAiur.IxVM.IxonWire.annotShareV0Slot

attribute [circuit_group "ixvm_hot_annot_app"]
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotAppFuel

attribute [circuit_group "ixvm_hot_annot_binder"]
  IxCCAiur.IxVM.IxonWire.annotateWExprSlotBinderFuel

attribute [circuit_group "ixvm_hot_tree_expr"]
  IxCCAiur.IxVM.IxonWire.wExprToKernelExprTreeFuel

attribute [circuit_group "ixvm_hot_share_tbl"]
  IxCCAiur.IxVM.IxonWire.buildShareSlotTreeAux
  IxCCAiur.IxVM.IxonWire.buildShareSlotTreeFilteredAux
  IxCCAiur.IxVM.IxonWire.evalShareSlot

attribute [circuit_group "ixvm_hot_share_tree"]
  IxCCAiur.IxVM.IxonWire.buildSharingTreeAux

attribute [circuit_group "ixvm_hot_conv_root"]
  IxCCAiur.IxVM.IxonWire.convertRootSlotCtx

attribute [circuit_group "ixvm_modeled"]
  IxCCAiur.IxVM.ClaimVerify.loadModelAdviceCircuit
  IxCCAiur.IxVM.loadModelAdviceStore
  IxCCAiur.IxVM.noRoleBoundInModelKeys
  IxCCAiur.IxVM.ClaimVerify.blockIsModeledCircuit
  IxCCAiur.IxVM.ClaimVerify.blockIsModeled
  IxCCAiur.IxVM.ClaimVerify.parseModelPayloadHead
  IxCCAiur.IxVM.ClaimVerify.parseModelPayloadTail
  IxCCAiur.IxVM.ClaimVerify.skipModelWitnesses
  IxCCAiur.IxVM.ClaimVerify.parseTagN0SmallList
  IxCCAiur.IxVM.ClaimVerify.parseModelWitnessList
  IxCCAiur.IxVM.ClaimVerify.parseModelPayloadWitnessHead
  IxCCAiur.IxVM.ClaimVerify.wExprProjQuickCheck
  IxCCAiur.IxVM.ClaimVerify.peelLamsWExprNoShare
  IxCCAiur.IxVM.ClaimVerify.peelLamsWExprFuel
  IxCCAiur.IxVM.ClaimVerify.wExprAsVar0Fuel
  IxCCAiur.IxVM.ClaimVerify.wProjDefnTarget?
  IxCCAiur.IxVM.ClaimVerify.projStripPisAllFO
  IxCCAiur.IxVM.ClaimVerify.projMkLamsFO
  IxCCAiur.IxVM.ClaimVerify.projPiResultFO
  IxCCAiur.IxVM.ClaimVerify.projIotaLevelFO
  IxCCAiur.IxVM.ClaimVerify.projHeadIsFO
  IxCCAiur.IxVM.ClaimVerify.projInstPisOpenFO
  IxCCAiur.IxVM.ClaimVerify.projBvarsDescFO
  IxCCAiur.IxVM.ClaimVerify.projListLastExpr?
  IxCCAiur.IxVM.ClaimVerify.projListAppendExpr
  IxCCAiur.IxVM.ClaimVerify.projMkAppNFO
  IxCCAiur.IxVM.ClaimVerify.projBuildMotivesFO
  IxCCAiur.IxVM.ClaimVerify.projBuildMinorsFO
  IxCCAiur.IxVM.ClaimVerify.projRecValueFO
  IxCCAiur.IxVM.ClaimVerify.inferFieldSortFromType
  IxCCAiur.IxVM.ClaimVerify.checkRecMatchesStruct
  IxCCAiur.IxVM.ClaimVerify.findRecForStructMutsCircuit
  IxCCAiur.IxVM.ClaimVerify.findRecForStructCircuit
  IxCCAiur.IxVM.ClaimVerify.tryProjRewriteDefnCircuit
  IxCCAiur.IxVM.ClaimVerify.findRecForStructMuts
  IxCCAiur.IxVM.ClaimVerify.findRecForStruct
  IxCCAiur.IxVM.ClaimVerify.tryProjRewriteDefn
  IxCCAiur.IxVM.ClaimVerify.overlayCisList
  IxCCAiur.IxVM.ClaimVerify.rewriteMutsDefnDeclsCircuit
  IxCCAiur.IxVM.ClaimVerify.rewriteMutsDefnDecls
  IxCCAiur.IxVM.ClaimVerify.isModeledProjDefn
  IxCCAiur.IxVM.ClaimVerify.mutsHasModeledProjDefn
  IxCCAiur.IxVM.ClaimVerify.ctorKeysOfRecMajorCircuit
  IxCCAiur.IxVM.ClaimVerify.convertModelRecBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.collectBlockTypeAndCtorKeysCircuit
  IxCCAiur.IxVM.ClaimVerify.collectRecBlockMetaCircuit
  IxCCAiur.IxVM.ClaimVerify.ctorKeysOfRecMajor
  IxCCAiur.IxVM.ClaimVerify.convertModelRecBlock
  IxCCAiur.IxVM.ClaimVerify.collectBlockTypeAndCtorKeysAux
  IxCCAiur.IxVM.ClaimVerify.collectRecBlockMeta
  IxCCAiur.IxVM.ClaimVerify.insertSimpleModels
  IxCCAiur.IxVM.ClaimVerify.insertOneRecIotas
  IxCCAiur.IxVM.ClaimVerify.insertRecAndIotaModels
  IxCCAiur.IxVM.ClaimVerify.nthWUniv?
  IxCCAiur.IxVM.ClaimVerify.wUnivIsNotZero
  IxCCAiur.IxVM.ClaimVerify.wIndTypeSortNever
  IxCCAiur.IxVM.ClaimVerify.insertProjModelsLoop
  IxCCAiur.IxVM.ClaimVerify.insertProjModelsIfPresent
  IxCCAiur.IxVM.ClaimVerify.insertProjModelPairsAux
  IxCCAiur.IxVM.ClaimVerify.indBlockHasPriorModelsInTrie
  IxCCAiur.IxVM.ClaimVerify.indBlockHasPriorModelsInSeen
  IxCCAiur.IxVM.ClaimVerify.wExprMentionsSelfStackFuel
  IxCCAiur.IxVM.ClaimVerify.collectWExprSpineFuel
  IxCCAiur.IxVM.ClaimVerify.wExprHasNestedStackFuel
  IxCCAiur.IxVM.ClaimVerify.peelForallsWExprFuel
  IxCCAiur.IxVM.ClaimVerify.buildModelScanTablesAux
  IxCCAiur.IxVM.ClaimVerify.ctorsHaveNested
  IxCCAiur.IxVM.ClaimVerify.buildNestedCandTablesAux
  IxCCAiur.IxVM.ClaimVerify.collectNestedRefsStackFuel
  IxCCAiur.IxVM.ClaimVerify.collectCtorsNestedRefs
  IxCCAiur.IxVM.ClaimVerify.collectNestedContainerRefsCircuit
  IxCCAiur.IxVM.ClaimVerify.collectNestedContainerRefs

attribute [circuit_group "ixvm_assumed"]
  IxCCAiur.IxVM.ClaimVerify.collectAssumedNodeCircuit
  IxCCAiur.IxVM.ClaimVerify.loadBlockCachedCircuit
  IxCCAiur.IxVM.ClaimVerify.resolveRecurSiblingAddrsCircuit
  IxCCAiur.IxVM.ClaimVerify.resolveRecurSiblingAddrs
  IxCCAiur.IxVM.ClaimVerify.finishAssumedRefsCircuit
  IxCCAiur.IxVM.ClaimVerify.usedRefIdxsOfAssumedWConst
  IxCCAiur.IxVM.ClaimVerify.collectWExprRefsFollowShareFuel
  IxCCAiur.IxVM.ClaimVerify.collectUsedShareIdxsFuel
  IxCCAiur.IxVM.ClaimVerify.recordRecurIdx
  IxCCAiur.IxVM.ClaimVerify.collectWExprRefsAndRecurFollowShareFuel
  IxCCAiur.IxVM.ClaimVerify.recordShareRecurIdx
  IxCCAiur.IxVM.ClaimVerify.collectUsedShareAndRecurFuel
  IxCCAiur.IxVM.ClaimVerify.collectWCtorsFollowShare
  IxCCAiur.IxVM.ClaimVerify.collectWIndMutsOnlyRefs
  IxCCAiur.IxVM.ClaimVerify.collectWRecRulesFollowShare
  IxCCAiur.IxVM.ClaimVerify.collectWRecFollowShare
  IxCCAiur.IxVM.ClaimVerify.collectWCtorsShareIdxs
  IxCCAiur.IxVM.ClaimVerify.collectWIndMutsOnlyShareIdxs
  IxCCAiur.IxVM.ClaimVerify.collectWRecRulesShareIdxs
  IxCCAiur.IxVM.ClaimVerify.collectWRecShareIdxs
  IxCCAiur.IxVM.ClaimVerify.nthMutConst?
  IxCCAiur.IxVM.ClaimVerify.wRecMajorRecurIdx?
  IxCCAiur.IxVM.IxonWire.mkRootConvCtxFiltered
  IxCCAiur.IxVM.ClaimVerify.collectWMutsAssumedRefs
  IxCCAiur.IxVM.ClaimVerify.zetaElimAssumedFuel
  IxCCAiur.IxVM.ClaimVerify.finalizeAssumedExpr
  IxCCAiur.IxVM.ClaimVerify.piResultSortAssumed
  IxCCAiur.IxVM.ClaimVerify.piResultSortAssumedAux
  IxCCAiur.IxVM.ClaimVerify.inferStructFieldSortsAssumed
  IxCCAiur.IxVM.ClaimVerify.inferStructFieldSortsAssumedAux
  IxCCAiur.IxVM.ClaimVerify.inferStructFieldSortsFields
  IxCCAiur.IxVM.ClaimVerify.structProjGuardsPure
  IxCCAiur.IxVM.ClaimVerify.structProjGuardsPureAux
  IxCCAiur.IxVM.ClaimVerify.structProjGuardJoin
  IxCCAiur.IxVM.ClaimVerify.listGetDLevel
  IxCCAiur.IxVM.ClaimVerify.nestedRuleShapeAssumed
  IxCCAiur.IxVM.ClaimVerify.wRecMajorIndBlockAddr?
  IxCCAiur.IxVM.ClaimVerify.findFirstMutsRecBlockAddr?
  IxCCAiur.IxVM.ClaimVerify.majorIndInfoCircuit
  IxCCAiur.IxVM.ClaimVerify.majorIndInfo
  IxCCAiur.IxVM.ClaimVerify.buildAssumedRecRules
  IxCCAiur.IxVM.ClaimVerify.mkOwnedSetItems
  IxCCAiur.IxVM.ClaimVerify.listAppendOwnedSetItem
  IxCCAiur.IxVM.ClaimVerify.workItemEnterAddrs
  IxCCAiur.IxVM.ClaimVerify.preloadIndRefsCircuit
  IxCCAiur.IxVM.ClaimVerify.collectOwnedSetEnvCircuitFuel
  IxCCAiur.IxVM.ClaimVerify.buildAssumedStandaloneRecCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsRecsCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildIndcRecurKeysTreeCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsIndCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedInlineRecCisCircuit
  IxCCAiur.IxVM.ClaimVerify.convertAssumedCtorsCircuit
  IxCCAiur.IxVM.ClaimVerify.buildRecurKeysForIdxsCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedOneMutsDefnCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsDefnCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedSingletonCisCircuit
  IxCCAiur.IxVM.ClaimVerify.buildAssumedStandaloneRecCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsRecsCis
  IxCCAiur.IxVM.ClaimVerify.buildIndcRecurKeysTree
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsIndCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedInlineRecCis
  IxCCAiur.IxVM.ClaimVerify.convertAssumedCtors
  IxCCAiur.IxVM.ClaimVerify.buildRecurKeysForIdxs
  IxCCAiur.IxVM.ClaimVerify.buildAssumedOneMutsDefnCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedMutsDefnCis
  IxCCAiur.IxVM.ClaimVerify.buildAssumedSingletonCis
  IxCCAiur.IxVM.ClaimVerify.anyRecNotAssumed
  IxCCAiur.IxVM.ClaimVerify.hasOwnedStandaloneRecCircuit
  IxCCAiur.IxVM.ClaimVerify.blockPromotedToOwnedCircuit
  IxCCAiur.IxVM.ClaimVerify.blockIsModeledAtCircuit
  IxCCAiur.IxVM.ClaimVerify.hasOwnedStandaloneRec
  IxCCAiur.IxVM.ClaimVerify.blockPromotedToOwned
  IxCCAiur.IxVM.ClaimVerify.blockIsModeledAt
  IxCCAiur.IxVM.ClaimVerify.roleIdxIsNeverInstalled
  IxCCAiur.IxVM.ClaimVerify.isModelBasisRoleIdx
  IxCCAiur.IxVM.ClaimVerify.addrIsModelBasisRole
  IxCCAiur.IxVM.ClaimVerify.natListContains
  IxCCAiur.IxVM.ClaimVerify.wConstOwnerBlock?
  IxCCAiur.IxVM.ClaimVerify.wConstInfoIsMuts
  IxCCAiur.IxVM.ClaimVerify.wConstIsNonDefnDefn
  IxCCAiur.IxVM.ClaimVerify.wCtorsHasCidx
  IxCCAiur.IxVM.ClaimVerify.wConstIsValidProjInBlock
  IxCCAiur.IxVM.ClaimVerify.constUsedRefsOf
  IxCCAiur.IxVM.ClaimVerify.wProjDefnEligibleInBlock
  IxCCAiur.IxVM.ClaimVerify.insertIndCtorsProjsCircuit
  IxCCAiur.IxVM.ClaimVerify.insertBlockIndCtorProjsCircuit
  IxCCAiur.IxVM.ClaimVerify.insertIndCtorsProjs
  IxCCAiur.IxVM.ClaimVerify.insertBlockIndCtorProjs
  IxCCAiur.IxVM.ClaimVerify.wLastAllDomFuel
  IxCCAiur.IxVM.ClaimVerify.wRecFirstMotiveIndAddr?
  IxCCAiur.IxVM.ClaimVerify.loadConstForWitCircuit
  IxCCAiur.IxVM.ClaimVerify.preloadConstsForWitCircuit
  IxCCAiur.IxVM.ClaimVerify.collectProjOwnerBlocksCircuit
  IxCCAiur.IxVM.ClaimVerify.collectWitnessContainerRefBlocksCircuit
  IxCCAiur.IxVM.ClaimVerify.addrListDisjointFrom
  IxCCAiur.IxVM.ClaimVerify.checkAdviceRefListCircuit
  IxCCAiur.IxVM.ClaimVerify.checkAdviceAddrsClosureCircuit
  IxCCAiur.IxVM.ClaimVerify.zetaElimIfHasLet
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotType
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotDefValCircuit
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotsMutsDefnLoopCircuit
  IxCCAiur.IxVM.ClaimVerify.checkOwnedPreSlotsAtCircuit
  IxCCAiur.IxVM.ClaimVerify.anyOwnedHasBinders
  IxCCAiur.IxVM.ClaimVerify.verifyPreSlotsSelfContainedCircuit
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotDefVal
  IxCCAiur.IxVM.ClaimVerify.checkPreSlotsMutsDefnLoop
  IxCCAiur.IxVM.ClaimVerify.checkOwnedPreSlotsAt
  IxCCAiur.IxVM.ClaimVerify.verifyPreSlotsSelfContained
  IxCCAiur.IxVM.ClaimVerify.normAssumedIndType
  IxCCAiur.IxVM.ClaimVerify.normAssumedCtor
  IxCCAiur.IxVM.ClaimVerify.normAssumedCtorList
  IxCCAiur.IxVM.ClaimVerify.lookupAssumedCtorsA
  IxCCAiur.IxVM.ClaimVerify.buildNativeRecRhss
  IxCCAiur.IxVM.ClaimVerify.buildAssumedNativeRecCi
  IxCCAiur.IxVM.ClaimVerify.preloadBlockRefsCircuit
  IxCCAiur.IxVM.ClaimVerify.blockIsModeledWithPreloadCircuit
  IxCCAiur.IxVM.ClaimVerify.checkProjTargetAssumedModeledCircuit
  IxCCAiur.IxVM.ClaimVerify.scanMutsDefnProjMajorsCircuit
  IxCCAiur.IxVM.ClaimVerify.findAssumedModeledMajorsCircuit
  IxCCAiur.IxVM.ClaimVerify.walkModelDepPathAuxCircuit
  IxCCAiur.IxVM.ClaimVerify.walkModelDepPathCircuit
  IxCCAiur.IxVM.ClaimVerify.recMatchesBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyOneModelWitnessCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyModelWitnessesCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyPromotedBlockCircuit
  IxCCAiur.IxVM.ClaimVerify.verifyPromotedBlocksCircuit
  IxCCAiur.IxVM.ClaimVerify.promoteAssumedModeledLoopCircuit
  IxCCAiur.IxVM.ClaimVerify.isAssumedStepNodeCircuit
  IxCCAiur.IxVM.ClaimVerify.stepAssumedAtCircuit
  IxCCAiur.IxVM.ClaimVerify.buildOwnedDeclsAtCircuit
  IxCCAiur.IxVM.ClaimVerify.isAssumedStepNode
  IxCCAiur.IxVM.ClaimVerify.stepAssumedAt
  IxCCAiur.IxVM.ClaimVerify.buildOwnedDeclsAt
  IxCCAiur.IxVM.ClaimVerify.seedCtorsStoredCircuit
  IxCCAiur.IxVM.ClaimVerify.seedMutsStoredCircuit
  IxCCAiur.IxVM.ClaimVerify.seedStoredCircuit
  IxCCAiur.IxVM.ClaimVerify.seedsStoredCircuit
  IxCCAiur.IxVM.ClaimVerify.seedCtorsStored
  IxCCAiur.IxVM.ClaimVerify.seedMutsStored
  IxCCAiur.IxVM.ClaimVerify.seedStored
  IxCCAiur.IxVM.ClaimVerify.seedsStored
  IxCCAiur.IxVM.ClaimVerify.checkNatOpStoredOkFinalFO
  IxCCAiur.IxVM.ClaimVerify.checkAllNatOpsStoredOkFO
  IxCCAiur.IxVM.ClaimVerify.nonInertBindingAddrs
  IxCCAiur.IxVM.ClaimVerify.listTakeConstInfo
  IxCCAiur.IxVM.ClaimVerify.listReverseConstInfo
  IxCCAiur.IxVM.ClaimVerify.listReverseInterleavedStepAux
  IxCCAiur.IxVM.ClaimVerify.listReverseInterleavedStep
  IxCCAiur.IxVM.ClaimVerify.planAnnotExpr
  IxCCAiur.IxVM.ClaimVerify.planPushCisIdemp
  IxCCAiur.IxVM.ClaimVerify.planPushCisStrict
  IxCCAiur.IxVM.ClaimVerify.planDeclCisFinal
  IxCCAiur.IxVM.ClaimVerify.planDeclsFinalLoop
  IxCCAiur.IxVM.ClaimVerify.planDeclsFinalFrom
  IxCCAiur.IxVM.ClaimVerify.planInterleavedLoopCircuit
  IxCCAiur.IxVM.ClaimVerify.planInterleavedLoop
  IxCCAiur.IxVM.ClaimVerify.execInterleavedFinalLoop
  IxCCAiur.IxVM.ClaimVerify.runInterleavedCircuit
  IxCCAiur.IxVM.ClaimVerify.runInterleaved
  IxCCAiur.IxVM.ClaimVerify.runInterleavedCircuitWith
  IxCCAiur.IxVM.ClaimVerify.runInterleavedWith
  IxCCAiur.IxVM.collectAssumedNodeStore
  IxCCAiur.IxVM.loadBlockCachedStore
  IxCCAiur.IxVM.finishAssumedRefsStore
  IxCCAiur.IxVM.preloadIndRefsStore
  IxCCAiur.IxVM.collectOwnedSetEnvStoreFuel
  IxCCAiur.IxVM.loadConstForWitStore
  IxCCAiur.IxVM.preloadBlockRefsStore
  IxCCAiur.IxVM.blockIsModeledWithPreloadStore
  IxCCAiur.IxVM.checkProjTargetAssumedModeledStore
  IxCCAiur.IxVM.scanMutsDefnProjMajorsStore
  IxCCAiur.IxVM.findAssumedModeledMajorsStore
  IxCCAiur.IxVM.walkModelDepPathAuxStore
  IxCCAiur.IxVM.walkModelDepPathStore
  IxCCAiur.IxVM.recMatchesBlockStore
  IxCCAiur.IxVM.verifyOneModelWitnessStore
  IxCCAiur.IxVM.verifyModelWitnessesStore
  IxCCAiur.IxVM.verifyPromotedBlockStore
  IxCCAiur.IxVM.verifyPromotedBlocksStore
  IxCCAiur.IxVM.promoteAssumedModeledLoopStore

attribute [circuit_group "ixvm_hot_keytrie_find"]
  Ix.Kernel.KeyTrie.find?

attribute [circuit_group "ixvm_hot_addrtrie_find"]
  Ix.Kernel.AddrTrie.findGo

attribute [circuit_group "ixvm_hot_roletrie_find"]
  Ix.Kernel.RoleTrie.findGo

attribute [circuit_group "ixvm_hot_keynode_find"]
  Ix.Kernel.KeyNode.findPath
  Ix.Kernel.auxFind?

attribute [circuit_group "ixvm_k_trie"]
  Ix.Kernel.KeyTrie.insert
  Ix.Kernel.AddrTrie.upsertGo
  Ix.Kernel.AddrTrie.insertKeyNodeGo
  Ix.Kernel.AddrTrie.splitLeaf
  Ix.Kernel.RoleTrie.upsertGo
  Ix.Kernel.RoleTrie.insertKeyNodeGo
  Ix.Kernel.RoleTrie.splitLeaf
  Ix.Kernel.nameAssocInsertKeyNode
  Ix.Kernel.KeyNode.insertPath
  Ix.Kernel.auxInsert
  Ix.Kernel.splitKeyAux
  Ix.Kernel.derivedListEqFO
  Ix.Kernel.keyIdEqFO
  Ix.Kernel.ByteCursor.next
  Ix.Kernel.byteCrumbs4
  Ix.Kernel.uint8ListEq

/-! ### Hot Kernel Circuits (Dedicated Singleton Groups — Prevent `auto_grp_*` & Cold-Arm Width Bloat) -/

attribute [circuit_group "ixvm_hot_expr_inst1"]
  Ix.Kernel.Expr.instantiate1

attribute [circuit_group "ixvm_hot_expr_lift"]
  Ix.Kernel.Expr.liftLooseBVars

attribute [circuit_group "ixvm_hot_expr_inst_list"]
  Ix.Kernel.Expr.instantiateList

attribute [circuit_group "ixvm_hot_expr_inst1_lift"]
  Ix.Kernel.Expr.instantiate1Lift

attribute [circuit_group "ixvm_hot_expr_lower"]
  Ix.Kernel.Expr.lowerBVars

attribute [circuit_group "ixvm_hot_expr_inst_lvls"]
  Ix.Kernel.Expr.instantiateLevelParams

attribute [circuit_group "ixvm_hot_expr_lbb"]
  Ix.Kernel.Expr.looseBVarsBounded

attribute [circuit_group "ixvm_hot_expr_has_fvar"]
  Ix.Kernel.Expr.hasFvar

attribute [circuit_group "ixvm_hot_expr_all_lvls"]
  Ix.Kernel.Expr.allLevelParamsDefined

attribute [circuit_group "ixvm_hot_expr_reset_meta"]
  Ix.Kernel.Expr.resetMeta

attribute [circuit_group "ixvm_hot_expr_app_fn"]
  Ix.Kernel.Expr.getAppFn

attribute [circuit_group "ixvm_hot_expr_app_args"]
  Ix.Kernel.Expr.getAppArgsAcc

attribute [circuit_group "ixvm_hot_expr_mk_app"]
  Ix.Kernel.Expr.mkAppN

attribute [circuit_group "ixvm_hot_expr_beq"]
  Ix.Kernel.Expr.beq

attribute [circuit_group "ixvm_hot_expr_abs1"]
  Ix.Kernel.Expr.abstract1

attribute [circuit_group "ixvm_hot_expr_abs_range"]
  Ix.Kernel.Expr.abstractRange

attribute [circuit_group "ixvm_hot_expr_mentions"]
  Ix.Kernel.Expr.mentionsConst

attribute [circuit_group "ixvm_hot_whnf_core"]
  Ix.Kernel.whnfCoreFinal

attribute [circuit_group "ixvm_hot_whnf"]
  Ix.Kernel.whnfFinal

attribute [circuit_group "ixvm_hot_defeq"]
  Ix.Kernel.defeqFinal

attribute [circuit_group "ixvm_hot_defeq_core"]
  Ix.Kernel.defeqCoreFinal

attribute [circuit_group "ixvm_hot_defeq_list"]
  Ix.Kernel.defEqListFinal

attribute [circuit_group "ixvm_hot_infer"]
  Ix.Kernel.inferFinal

attribute [circuit_group "ixvm_hot_infer_io"]
  Ix.Kernel.inferIOFinal

attribute [circuit_group "ixvm_hot_annotate"]
  Ix.Kernel.annotateFinal

attribute [circuit_group "ixvm_hot_annotate_tele"]
  Ix.Kernel.annotatePreTeleFinal

attribute [circuit_group "ixvm_hot_slots_never"]
  Ix.Kernel.slotsNeverFO

attribute [circuit_group "ixvm_hot_collect_spine_rev"]
  Ix.Kernel.collectAppSpineRev

attribute [circuit_group "ixvm_hot_peel_beta_loop"]
  Ix.Kernel.peelBetaNeverFO

attribute [circuit_group "ixvm_hot_peel_beta"]
  Ix.Kernel.runBetaPeelNeverFO

attribute [circuit_group "ixvm_hot_iota_apply_rhs"]
  Ix.Kernel.iotaApplyRhsFO

attribute [circuit_group "ixvm_hot_proof_fast_pair"]
  Ix.Kernel.proofFastPairFinal

attribute [circuit_group "ixvm_hot_ctor_shortcut"]
  Ix.Kernel.ctorShortcutHeadFinal
  Ix.Kernel.closedCtorHeadFinal
  Ix.Kernel.classifyCtorPairFinal

attribute [circuit_group "ixvm_hot_iota_rec"]
  Ix.Kernel.iotaRecFinal

attribute [circuit_group "ixvm_hot_reduce_nat"]
  Ix.Kernel.reduceNatFinal

attribute [circuit_group "ixvm_hot_major_ctor"]
  Ix.Kernel.majorToCtorFinal

attribute [circuit_group "ixvm_hot_iota_certs"]
  Ix.Kernel.iotaCertsSpineFinal

attribute [circuit_group "ixvm_hot_expr_meta"]
  Ix.Kernel.exprMetaFO

attribute [circuit_group "ixvm_hot_bvar_bound"]
  Ix.Kernel.bvarBoundFO

attribute [circuit_group "ixvm_hot_has_bvar"]
  Ix.Kernel.hasLooseBVarFO

attribute [circuit_group "ixvm_hot_has_fvar_exact"]
  Ix.Kernel.hasFVarExactFO

attribute [circuit_group "ixvm_hot_lower_bvars1"]
  Ix.Kernel.lowerLooseBVars1GoFO

attribute [circuit_group "ixvm_hot_id_lvl_subst"]
  Ix.Kernel.isIdentityLevelSubstFO

attribute [circuit_group "ixvm_hot_fvar_deep"]
  Ix.Kernel.fvarBoundDeepFO

attribute [circuit_group "ixvm_hot_has_lvl_param"]
  Ix.Kernel.exprHasLevelParamFO

attribute [circuit_group "ixvm_hot_inst1_go0"]
  Ix.Kernel.instantiate1Go0FO

attribute [circuit_group "ixvm_hot_inst1_go"]
  Ix.Kernel.instantiate1GoFO

attribute [circuit_group "ixvm_hot_inst_list_go0"]
  Ix.Kernel.instantiateListClosedGo0FO

attribute [circuit_group "ixvm_hot_inst_list_go"]
  Ix.Kernel.instantiateListClosedGoFO

attribute [circuit_group "ixvm_hot_list_nth0"]
  Ix.Kernel.listNthOrBvar0

attribute [circuit_group "ixvm_hot_lift_go"]
  Ix.Kernel.liftLooseBVarsGoFO

attribute [circuit_group "ixvm_hot_inst1_lift_go"]
  Ix.Kernel.instantiate1LiftGoFO

attribute [circuit_group "ixvm_hot_inst_spine"]
  Ix.Kernel.instSpineFO

attribute [circuit_group "ixvm_hot_abs1_go"]
  Ix.Kernel.abstract1GoFO

attribute [circuit_group "ixvm_hot_abs_range_go"]
  Ix.Kernel.abstractRangeGoFO

attribute [circuit_group "ixvm_hot_collect_spine"]
  Ix.Kernel.collectAppSpineAcc

attribute [circuit_group "ixvm_hot_whnf_beta_spine"]
  Ix.Kernel.whnfBetaSpineFinal

attribute [circuit_group "ixvm_hot_infer_io_spine"]
  Ix.Kernel.inferIOAppSpineFinal

attribute [circuit_group "ixvm_hot_infer_io_forall"]
  Ix.Kernel.inferIOForallTeleFinal

attribute [circuit_group "ixvm_hot_infer_io_lam"]
  Ix.Kernel.inferIOLamTeleFinal

attribute [circuit_group "ixvm_hot_defeq_tele"]
  Ix.Kernel.defeqTeleFinal

attribute [circuit_group "ixvm_hot_infer_spine"]
  Ix.Kernel.inferAppSpineFinal

attribute [circuit_group "ixvm_hot_infer_forall"]
  Ix.Kernel.inferForallTeleFinal

attribute [circuit_group "ixvm_hot_infer_lam"]
  Ix.Kernel.inferLamTeleFinal

attribute [circuit_group "ixvm_hot_unfold_info"]
  Ix.Kernel.unfoldInfoFinal

attribute [circuit_group "ixvm_hot_unfold_const"]
  Ix.Kernel.unfoldConstHeadFinal

attribute [circuit_group "ixvm_hot_list_nth_bvar"]
  Ix.Kernel.listNthOrBvar

attribute [circuit_group "ixvm_hot_all_bvar_closed"]
  Ix.Kernel.allBVarClosedFO

attribute [circuit_group "ixvm_k_subst_aux"]
  Ix.Kernel.levelHasParamFO
  Ix.Kernel.levelListHasParamFO
  Ix.Kernel.listNthExpr?
  Ix.Kernel.mkBvarCold
  Ix.Kernel.mkBvarAddCold
  Ix.Kernel.exprMetaMergeLetEFO
  Ix.Kernel.exprMetaMergeBinFO

attribute [circuit_group "ixvm_hot_expr_eq"]
  Ix.Kernel.exprEqFO

attribute [circuit_group "ixvm_hot_expr_erase_eq"]
  Ix.Kernel.exprErasePwEqFO

attribute [circuit_group "ixvm_hot_expr_inst_lvls_fo"]
  Ix.Kernel.exprInstLevelParamsFO

attribute [circuit_group "ixvm_hot_expr_all_lvls_fo"]
  Ix.Kernel.exprAllLevelParamsDefinedFO

attribute [circuit_group "ixvm_hot_expr_mentions_fo"]
  Ix.Kernel.exprMentionsConstFO

attribute [circuit_group "ixvm_hot_key_eq"]
  Ix.Kernel.keyEqFO

attribute [circuit_group "ixvm_hot_level_eq"]
  Ix.Kernel.levelEqFO

attribute [circuit_group "ixvm_hot_defeq_eta_l"]
  Ix.Kernel.defeqEtaLFinal

attribute [circuit_group "ixvm_hot_defeq_eta_r"]
  Ix.Kernel.defeqEtaRFinal

attribute [circuit_group "ixvm_hot_defeq_stuck"]
  Ix.Kernel.defeqStuckFinal

attribute [circuit_group "ixvm_k_level"]
  Ix.Kernel.Level.leqCorePure
  Ix.Kernel.Level.leqCoreByCases
  Ix.Kernel.Level.leqCoreRightImax
  Ix.Kernel.Level.leqCoreLeftImax
  Ix.Kernel.Level.leqCoreImaxPair
  Ix.Kernel.Level.isAlwaysZero
  Ix.Kernel.Level.isNeverZero
  Ix.Kernel.Level.isEquivListPure
  Ix.Kernel.Level.geranDominatesFO
  Ix.Kernel.Level.geranAnyDominatesFO
  Ix.Kernel.Level.geranLeFO
  Ix.Kernel.Level.geranAddConstPaths
  Ix.Kernel.Level.geranAddParamPaths
  Ix.Kernel.Level.geranPrependConds
  Ix.Kernel.Level.geranCrossConds
  Ix.Kernel.Level.geranDecomposeAllFO
  Ix.Kernel.Level.geranLeqFO
  Ix.Kernel.levelListEqFO
  Ix.Kernel.levelAllParamsDefinedFO
  Ix.Kernel.levelListAllParamsDefinedFO
  Ix.Kernel.levelSubstGoFO
  Ix.Kernel.levelSubstFO
  Ix.Kernel.levelCombiningFO
  Ix.Kernel.levelSimplifyFO
  Ix.Kernel.levelSubstListFO
  Ix.Kernel.levelSubstParamsFO

attribute [circuit_group "ixvm_k_role_idx"]
  Ix.Kernel.Role.toIdx
  Ix.Kernel.derivedTag
  Ix.Kernel.derivedArg

attribute [circuit_group "ixvm_k_eq"]
  Ix.Kernel.roleEqFO
  Ix.Kernel.derivedEqFO
  Ix.Kernel.natListEqFO
  Ix.Kernel.natListContainsFO
  Ix.Kernel.natListSubsetFO
  Ix.Kernel.natListNodupFO
  Ix.Kernel.keyListEqFO
  Ix.Kernel.keyListContainsFO
  Ix.Kernel.optKeyEqFO
  Ix.Kernel.pwEqFO
  Ix.Kernel.pwParamsDefinedFO
  Ix.Kernel.substPWListFO
  Ix.Kernel.substPWFO
  Ix.Kernel.indCapsEqFO
  Ix.Kernel.litEqFO
  Ix.Kernel.exprListEqFO
  Ix.Kernel.exprListContainsFO
  Ix.Kernel.exprQuickPairFO
  Ix.Kernel.exprIsBoolTrueFO
  Ix.Kernel.rawNatLit?FO
  Ix.Kernel.stripLamsFO
  Ix.Kernel.stripPisFO
  Ix.Kernel.canonInfoEqFO
  Ix.Kernel.canonInfoListEqFO
  Ix.Kernel.blockNamesMatchFO
  Ix.Kernel.basisPinHitFO
  Ix.Kernel.quotPinHitFO
  Ix.Kernel.quotSoundAxiomCanonEqFO
  Ix.Kernel.constantInfoToConstantValFO
  Ix.Kernel.evidencesOfFO
  Ix.Kernel.allEvidenceDefeqFO
  Ix.Kernel.evidenceDefeqOkFO
  Ix.Kernel.extractEvidenceProofsFO
  Ix.Kernel.evidenceProofsFO
  Ix.Kernel.mapRoleKeyAppendFO
  Ix.Kernel.rolesBlockKeysFO
  Ix.Kernel.recRulesRefExprsFO
  Ix.Kernel.constantInfoRefExprsFO
  Ix.Kernel.recRulesRefKeysFO
  Ix.Kernel.constantInfoRefKeysFO
  Ix.Kernel.anchorMismatch?FO
  Ix.Kernel.Role.evidenceAllowedFO
  Ix.Kernel.constantValEqFO
  Ix.Kernel.constantValMatchesPinFO
  Ix.Kernel.reducibilityHintEqFO
  Ix.Kernel.reducibilityHintLtFO
  Ix.Kernel.recRuleFireEqFO
  Ix.Kernel.recRuleEqFO
  Ix.Kernel.recRuleListEqFO
  Ix.Kernel.projTableEqFO
  Ix.Kernel.constantInfoEqFO
  Ix.Kernel.constantInfoListEqFO
  Ix.Kernel.indParamsOkFO

attribute [circuit_group "ixvm_k_whnf_cold"]
  Ix.Kernel.whnfBody
  Ix.Kernel.whnfCoreBody
  Ix.Kernel.reduceNat
  Ix.Kernel.iotaRec
  Ix.Kernel.andRescueSlotOkPure

attribute [circuit_group "ixvm_k_defeq_cold"]
  Ix.Kernel.defeqBody
  Ix.Kernel.defeqLoop
  Ix.Kernel.inferBody
  Ix.Kernel.annotateBody
  Ix.Kernel.annotateBodySilent
  Ix.Kernel.proofIrrelFinal
  Ix.Kernel.propIrrelFinal
  Ix.Kernel.structEtaProjCertsFinal
  Ix.Kernel.structEtaCertWithFinal
  Ix.Kernel.structUnitCertFinal
  Ix.Kernel.etaCertFinal
  Ix.Kernel.stuckIrrelFinal

attribute [circuit_group "ixvm_k_core"]
  Ix.Kernel.headTypePWFinal
  Ix.Kernel.typeSortPWFinal
  Ix.Kernel.headProofPWFinal
  Ix.Kernel.proofPWFinal
  Ix.Kernel.litToCtorIfNatFinal
  Ix.Kernel.isCtorAppFinal
  Ix.Kernel.unfoldDefinitionFinal
  Ix.Kernel.natOpStoredFinal
  Ix.Kernel.natAddTyOkFO
  Ix.Kernel.natAddTyOkFinal
  Ix.Kernel.matchNatAddSuccFO
  Ix.Kernel.natAddSuccStepFinal
  Ix.Kernel.natOffsetViewFO
  Ix.Kernel.matchNatOffsetPairFO
  Ix.Kernel.towerSlotsAllFinal
  Ix.Kernel.recSlotsAllFinal
  Ix.Kernel.etaProjsFinal
  Ix.Kernel.etaCtorShapeFinal
  Ix.Kernel.etaFabArgsEFinal
  Ix.Kernel.fvarTypesWscopedFO
  Ix.Kernel.exprListWscopedFO
  Ix.Kernel.exprHasFvarLeafFO
  Ix.Kernel.exprFvarLeavesSubFO
  Ix.Kernel.exprListFvarLeavesSubFO
  Ix.Kernel.findRecRuleByCtor
  Ix.Kernel.etaProjsTowerAcc
  Ix.Kernel.etaProjsRecAcc
  Ix.Kernel.extractBinderPair
  Ix.Kernel.recHeadFinal
  Ix.Kernel.classifyProjHeadFO
  Ix.Kernel.classifyNatRedFO
  Ix.Kernel.rescuePlanFinal
  Ix.Kernel.iotaMajorRuleFinal
  Ix.Kernel.structEtaHeadFinal
  Ix.Kernel.structUnitHeadFinal
  Ix.Kernel.sameHeadMatchFO
  Ix.Kernel.classifyStuckFO

attribute [circuit_group "ixvm_k_str_cold"]
  Ix.Kernel.matchStringOfListFO
  Ix.Kernel.strLitWhnfStepFinal
  Ix.Kernel.strLitDefEqStepLFinal
  Ix.Kernel.strLitDefEqStepRFinal

attribute [circuit_group "ixvm_hot_consts_resolve"]
  Ix.Kernel.constsResolveIdx

attribute [circuit_group "ixvm_hot_max_const_slot"]
  Ix.Kernel.maxConstSlotFinalNat

attribute [circuit_group "ixvm_hot_slot_max1"]
  Ix.Kernel.slotMax1

attribute [circuit_group "ixvm_hot_lit_slot"]
  Ix.Kernel.maxNatLitSlotFinalNat
  Ix.Kernel.maxStrLitSlotFinalNat

attribute [circuit_group "ixvm_k_decl"]
  Ix.Kernel.checkDecl
  Ix.Kernel.checkDeclsPure
  Ix.Kernel.checkConstantVal
  Ix.Kernel.checkDefnVal
  Ix.Kernel.checkThmVal
  Ix.Kernel.checkOpaqueVal
  Ix.Kernel.checkDivModEvidence
  Ix.Kernel.checkDeclsSilent
  Ix.Kernel.checkDeclsSilentFrom
  Ix.Kernel.checkDeclSilent
  Ix.Kernel.checkDeclSilentWith
  Ix.Kernel.checkConstantValSilent
  Ix.Kernel.checkDefnValSilent
  Ix.Kernel.checkThmValSilent
  Ix.Kernel.checkOpaqueValSilent
  Ix.Kernel.checkBasisDeclSilent
  Ix.Kernel.installBasisDeclSilent
  Ix.Kernel.checkDivModEvidenceSilent
  Ix.Kernel.mkTrieOfEnv
  Ix.Kernel.mkFinalTrieGo
  Ix.Kernel.mkFinalTrieFrom
  Ix.Kernel.mkFinalTrie
  Ix.Kernel.slotAdvanceList?
  Ix.Kernel.slotAdvanceRev?
  Ix.Kernel.FinalTrie.overlayList
  Ix.Kernel.punitReadyIdx
  Ix.Kernel.mkFinalEnv
  Ix.Kernel.mkFinalEnvAt0With
  Ix.Kernel.disableNatOpsFinalEnv
  Ix.Kernel.isNatOpRoleKeyFO
  Ix.Kernel.listHasNatOpRoleFO
  Ix.Kernel.declAnchorOkFO
  Ix.Kernel.indBlockAnchorsOkFO
  Ix.Kernel.addedNoBackAuxIdx
  Ix.Kernel.allRecRulesCtorsResolveIdx
  Ix.Kernel.addedRecCtorsOkIdx
  Ix.Kernel.allNatOpEqsResolveIdx
  Ix.Kernel.constantInfoListContainsEqFO
  Ix.Kernel.assumedReservedBasisOkFO
  Ix.Kernel.assumedReservedBasisListOkFO
  Ix.Kernel.advanceAssumedIdempLoop
  Ix.Kernel.advanceAssumedListFinal
  Ix.Kernel.checkDeclsTrieFinalWithFinal
  Ix.Kernel.checkDeclsTrieFinalFromWithFinal
  Ix.Kernel.checkDeclsTrieFinalFromFinal
  Ix.Kernel.checkDeclsTrieFinalLoop
  Ix.Kernel.checkDeclTrieFinal
  Ix.Kernel.checkDeclTrieFinalUnder
  Ix.Kernel.checkConstantValFinal
  Ix.Kernel.checkDefnValFinal
  Ix.Kernel.checkThmValFinal
  Ix.Kernel.checkOpaqueValFinal
  Ix.Kernel.checkBasisDeclFinal
  Ix.Kernel.installBasisDeclFinal
  Ix.Kernel.installBasisListFinal
  Ix.Kernel.certifyNatEqsFinal
  Ix.Kernel.checkDivModAppliedFinal
  Ix.Kernel.checkDivModCertsFinal
  Ix.Kernel.checkDivModEvidenceFinal
  Ix.Kernel.stdAxiomOkIdx
  Ix.Kernel.allExprsResolveIdx
  Ix.Kernel.allNatOpDefsEmptyIdx
  Ix.Kernel.allNatOpStoredOkIdx
  Ix.Kernel.substConst0List
  Ix.Kernel.substNatOpEqs

attribute [circuit_group "ixvm_k_ind"]
  Ix.Kernel.checkNative
  Ix.Kernel.checkNativeTail
  Ix.Kernel.checkNativePass
  Ix.Kernel.checkNativeRec
  Ix.Kernel.checkNativeRules
  Ix.Kernel.checkNativeTable
  Ix.Kernel.checkModeled
  Ix.Kernel.checkIndMember
  Ix.Kernel.checkIndRecs
  Ix.Kernel.checkProjIota
  Ix.Kernel.indFormerNamesFO
  Ix.Kernel.indCtorNamesFO
  Ix.Kernel.keysNodupFO
  Ix.Kernel.constsResolveShapeIdx
  Ix.Kernel.indShapeBlockResolveIdx
  Ix.Kernel.indShapeCtorsFreshIdx
  Ix.Kernel.indShapeOkIdx
  Ix.Kernel.levelParamsToLevels
  Ix.Kernel.mapFvarTypeD
  Ix.Kernel.mapCtorNames
  Ix.Kernel.mapConstNames
  Ix.Kernel.filterRecs
  Ix.Kernel.filterNonRecs
  Ix.Kernel.allIsRecInfo
  Ix.Kernel.recsFormSuffixFO
  Ix.Kernel.zipParamBinders
  Ix.Kernel.mapLiftLooseBVars
  Ix.Kernel.mapLowerBVars
  Ix.Kernel.mapStructIdxAt
  Ix.Kernel.mkBVarDescAcc
  Ix.Kernel.allFvarTypeDResolveIdx
  Ix.Kernel.allExprResolveIdx
  Ix.Kernel.allProjBodyOkIdx
  Ix.Kernel.allProjFnFreeIdx
  Ix.Kernel.recRulePlainFO
  Ix.Kernel.structCtorSpineAtFO
  Ix.Kernel.structFamIFO
  Ix.Kernel.structCtorResidOkFO
  Ix.Kernel.replacePisPwFO
  Ix.Kernel.pisToLamsPwFO
  Ix.Kernel.structMotiveTyIFO
  Ix.Kernel.structRecPrefixAtFO
  Ix.Kernel.structProjGuardFold
  Ix.Kernel.structProjGuardsAcc
  Ix.Kernel.structProjGuardsFO
  Ix.Kernel.structProjBodiesGoFO
  Ix.Kernel.structProjBodiesFO
  Ix.Kernel.allNoMentionsConst
  Ix.Kernel.recFamOkFO
  Ix.Kernel.recPositivityFO
  Ix.Kernel.recFieldKindFO
  Ix.Kernel.recCtorKindsAcc
  Ix.Kernel.negateKindList
  Ix.Kernel.recCtorKindsFO
  Ix.Kernel.recIdxOfAcc
  Ix.Kernel.recIdxOfFO
  Ix.Kernel.mentionsFvarFO
  Ix.Kernel.anyFvarTypeDMentionsFvar
  Ix.Kernel.allExprResolveShallowIdx
  Ix.Kernel.allFvarTypeDResolveShallowIdx
  Ix.Kernel.nativeOpenedFieldsOkIdx
  Ix.Kernel.nativeOpenedOkIdx
  Ix.Kernel.nativeFieldsOkAtIdx
  Ix.Kernel.nativeFieldsOkIdx
  Ix.Kernel.kindListIsRec
  Ix.Kernel.nativeIsRecFO
  Ix.Kernel.bindersAnyMentionsConst
  Ix.Kernel.nativeRawRecFO
  Ix.Kernel.nativeRecPinOkAtFO
  Ix.Kernel.sumSplitFO
  Ix.Kernel.nativeRecPinOkFO
  Ix.Kernel.allShapeCtorsOk
  Ix.Kernel.mapShapeCtors
  Ix.Kernel.mapRuleRhss
  Ix.Kernel.nativeShape?FO
  Ix.Kernel.nativeParts?FO
  Ix.Kernel.mapRecCtorKinds
  Ix.Kernel.kindListAnyNeg
  Ix.Kernel.kindsAnyNeg
  Ix.Kernel.kindListAnyUnsup
  Ix.Kernel.kindsAnyUnsup
  Ix.Kernel.allRecRulePlain
  Ix.Kernel.nativeCtors4FO
  Ix.Kernel.recRuleKOfIdx
  Ix.Kernel.recRuleEtaOfIdx
  Ix.Kernel.recRuleBitsIdx
  Ix.Kernel.sumRulesIdx
  Ix.Kernel.findCVIdx
  Ix.Kernel.renameConstsBlock
  Ix.Kernel.mapInstSpineBlock
  Ix.Kernel.mapInstSpinePlain
  Ix.Kernel.structTeleAtAcc
  Ix.Kernel.structTeleAtFast
  Ix.Kernel.structIhAppFast
  Ix.Kernel.mapStructIhAppsFast
  Ix.Kernel.structRuleBodyRFast
  Ix.Kernel.structIhPisFast
  Ix.Kernel.structMinorTyRFast
  Ix.Kernel.structMinorsPisRFast
  Ix.Kernel.structMinorsLamsRFast
  Ix.Kernel.structRecTyRFast
  Ix.Kernel.structRecRhsRFast
  Ix.Kernel.binderDomsResetEqAt
  Ix.Kernel.nativeRulePrefixOkFast
  Ix.Kernel.nativeRulesOkAtFast
  Ix.Kernel.nativeRulesOkFast
  Ix.Kernel.allNestedPinsOkIdx
  Ix.Kernel.nestedRuleShapeFast
  Ix.Kernel.checkConstantValFast
  Ix.Kernel.checkStructDomsAtFast
  Ix.Kernel.checkStructProjTableFast
  Ix.Kernel.whnfTelescopeFast
  Ix.Kernel.checkSumTeleFallbackFast
  Ix.Kernel.checkSumTeleFast
  Ix.Kernel.checkSumIndFast
  Ix.Kernel.checkStructFieldSortsIFast
  Ix.Kernel.normPosDomFast
  Ix.Kernel.normFieldDomsFast
  Ix.Kernel.normCtorValFast
  Ix.Kernel.checkSumCtorFast
  Ix.Kernel.checkSumCtorsFast
  Ix.Kernel.checkNativeRulesFast
  Ix.Kernel.checkNativeRecFast
  Ix.Kernel.checkNativeTableFast
  Ix.Kernel.classifyFixKindsFast
  Ix.Kernel.checkNativePassFast
  Ix.Kernel.checkNativeTailFast
  Ix.Kernel.checkNativeFast
  Ix.Kernel.checkDefEqListFast
  Ix.Kernel.checkAnnotListFast
  Ix.Kernel.checkTypedListFast
  Ix.Kernel.checkIotaSidesTyFast
  Ix.Kernel.checkIotaThmFast
  Ix.Kernel.checkIotaThmNFast
  Ix.Kernel.checkIotaRuleFast
  Ix.Kernel.checkIotaRulesFast
  Ix.Kernel.checkMemberValFast
  Ix.Kernel.checkIndMemberFast
  Ix.Kernel.checkIndMembersFast
  Ix.Kernel.provisionRecsFast
  Ix.Kernel.installModeledRecsFast
  Ix.Kernel.checkIndRecsFast
  Ix.Kernel.checkModeledFO

attribute [circuit_group "ixvm_k_prim_dispatch"]
  Ix.Kernel.reducePrimFinal
  Ix.Kernel.classifyPrimRedFO

attribute [circuit_group "ixvm_k_prim_un1"]
  Ix.Kernel.reducePrimUn1Final
  Ix.Kernel.evalIntUn1Prim
  Ix.Kernel.evalStrLitUn1Prim

attribute [circuit_group "ixvm_k_prim_bin2"]
  Ix.Kernel.reducePrimBin2Final
  Ix.Kernel.evalIntBin2Prim
  Ix.Kernel.evalIntNatPrim
  Ix.Kernel.evalStrLitBin2Prim
  Ix.Kernel.mkStrDecEqReflExpr

attribute [circuit_group "ixvm_k_prim_tri3"]
  Ix.Kernel.reducePrimTri3Final

attribute [circuit_group "ixvm_k_prim_extract"]
  Ix.Kernel.extractNatFinal
  Ix.Kernel.extractIntFinal
  Ix.Kernel.extractBvOfNatFinal
  Ix.Kernel.extractCharFinal
  Ix.Kernel.foldCharListFinal
  Ix.Kernel.mkIntExpr
  Ix.Kernel.matchIntCtorFO
  Ix.Kernel.matchBvOfNatFO
  Ix.Kernel.matchCharOfNatFO
  Ix.Kernel.matchCharListHeadFO

attribute [circuit_group "ixvm_k_prim_intr"]
  Ix.Kernel.primIntNeg
  Ix.Kernel.primIntNatAbs
  Ix.Kernel.primIntAdd
  Ix.Kernel.primIntSub
  Ix.Kernel.primIntMul
  Ix.Kernel.primIntEdiv
  Ix.Kernel.primIntEmod
  Ix.Kernel.primIntBdiv
  Ix.Kernel.primIntBmod
  Ix.Kernel.primIntPow
  Ix.Kernel.primBitVecToNat
  Ix.Kernel.primBitVecUlt
  Ix.Kernel.primBytesEq
  Ix.Kernel.primBytesAppend
  Ix.Kernel.primBytesLen
  Ix.Kernel.primUtf8LastChar
  Ix.Kernel.primUtf8EncodePrepend

attribute [circuit_group "ixvm_k_prim_caps"]
  Ix.Kernel.intCtorsSupportedIdx
  Ix.Kernel.boolCtorsSupportedIdx
  Ix.Kernel.strToBASupportedIdx
  Ix.Kernel.strDecEqSupportedIdx
  Ix.Kernel.mkFinalEnvWithPrim
  Ix.Kernel.constListTouchesPrimOpFO
  IxCCAiur.IxVM.ClaimVerify.finalHasIntPrimOps
  IxCCAiur.IxVM.ClaimVerify.finalHasBitVecPrimOps
  IxCCAiur.IxVM.ClaimVerify.finalHasStrPrimOps
  IxCCAiur.IxVM.ClaimVerify.primDisableByKey
  IxCCAiur.IxVM.ClaimVerify.primDisableByConstList
  IxCCAiur.IxVM.ClaimVerify.primDisableByDecl
  IxCCAiur.IxVM.ClaimVerify.primDisableByDecls
  IxCCAiur.IxVM.ClaimVerify.primDisableBySteps
  IxCCAiur.IxVM.ClaimVerify.primEnableForPlan
