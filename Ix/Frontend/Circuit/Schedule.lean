/-
  Ix.Frontend.Circuit.Schedule: Sidecar `Ix.Circuit` scheduling & intrinsic
  annotations for `Ix.Frontend.Circuit.Entry` (0 Ixon content-address mutation).
-/
import Ix.Compile.CircuitContract
import Ix.Frontend.Circuit.Entry

set_option autoImplicit false

open scoped Ix.Circuit

/-! ## `Blake3` Intrinsic Binding -/

attribute [circuit_intrinsic "blake3.hash_words"]
  Ix.Frontend.Circuit.Wire.blake3HashWords

/-! ## Thin Wrapper & Combinator Inlining -/

attribute [circuit_inline]
  Bind.bind
  Pure.pure
  Functor.map
  Seq.seq
  SeqLeft.seqLeft
  SeqRight.seqRight
  Monad.toBind
  Monad.toApplicative
  Applicative.toPure
  Applicative.toFunctor
  Applicative.toSeq
  Applicative.toSeqLeft
  Applicative.toSeqRight
  Except.bind
  Except.pure
  Except.map
  Except.instMonad
  Option.bind
  Option.map
  instMonadOption
  Id.run
  Id.instMonad
  MonadReader.read
  MonadReaderOf.read
  MonadWithReader.withReader
  MonadWithReaderOf.withReader
  MonadState.get
  MonadStateOf.get
  MonadState.set
  MonadStateOf.set
  MonadState.modifyGet
  MonadStateOf.modifyGet
  MonadExceptOf.throw
  MonadExceptOf.tryCatch
  instMonadReaderOfMonadReaderOf
  instMonadWithReaderOfMonadWithReaderOf
  instMonadStateOfMonadStateOf
  instMonadExceptOfMonadExceptOf
  modify
  readThe
  getThe
  withTheReader
  throwThe
  tryCatchThe
  Ix.Frontend.Elab.instMonadIxElabM
  Ix.Frontend.Elab.instMonadReaderOfIxElabM
  Ix.Frontend.Elab.instMonadWithReaderOfIxElabM
  Ix.Frontend.Elab.instMonadStateOfIxElabM
  Ix.Frontend.Elab.instMonadExceptOfIxElabM
  Ix.Frontend.Elab.IxElabM.pure
  Ix.Frontend.Elab.IxElabM.bind
  Ix.Frontend.Elab.IxElabM.read
  Ix.Frontend.Elab.IxElabM.withReader
  Ix.Frontend.Elab.IxElabM.get
  Ix.Frontend.Elab.IxElabM.set
  Ix.Frontend.Elab.IxElabM.modifyGet
  Ix.Frontend.Elab.IxElabM.throw
  Ix.Frontend.Elab.IxElabM.tryCatch
  Ix.Frontend.Elab.IxElabM.run
  Ix.Frontend.Elab.modifyMCtx
  Ix.Frontend.Elab.modifyEnv
  Ix.Frontend.Elab.withRef
  Ix.Frontend.Elab.withLocalDecl
  Ix.Frontend.Elab.withLetDecl
  Ix.Frontend.Elab.mkFreshIdx
  Ix.Frontend.Elab.mkFreshName
  Ix.Frontend.Elab.throwElabError
  Ix.Frontend.Elab.expandMacroM
  Ix.Frontend.Elab.observing?
  Ix.Frontend.Elab.MetavarContext.bindMCtx
  Ix.Frontend.Elab.whnf
  Ix.Frontend.Elab.whnfForall
  Ix.Frontend.Elab.whnfForallPure
  Ix.Frontend.Elab.instantiateMVars
  Ix.Frontend.Elab.instantiateMVarsCore
  Ix.Frontend.Elab.instantiateLevelMVars
  Ix.Frontend.Elab.instantiateLevelMVarsCore
  Ix.Frontend.Elab.isLevelDefEq
  Ix.Frontend.Elab.mkFreshLevelMVar
  Ix.Frontend.Elab.mkFreshExprMVar
  Ix.Frontend.Elab.inferType
  Ix.Frontend.Elab.isDefEq
  Ix.Frontend.Elab.ensureSort
  Ix.Frontend.Elab.mkFreshLevelMVarsFor
  Ix.Frontend.Elab.mkConstWithFreshMVarLevels
  Ix.Frontend.Elab.insertImplicitArgs
  Ix.Frontend.Elab.openForallMVars
  Ix.Frontend.Elab.synthInstance?
  Ix.Frontend.Elab.elabBinderGroups
  Ix.Frontend.Elab.elabTermCore
  Ix.Frontend.Elab.errPure
  Ix.Frontend.Elab.withRefPure
  Ix.Frontend.Elab.setEnvPure
  Ix.Frontend.Elab.setMCtxPure
  Ix.Frontend.Elab.mkForallFVarsPure
  Ix.Frontend.Elab.mkLambdaFVarsPure
  Ix.Frontend.Elab.expandMacroPureSt
  Ix.Frontend.Elab.elabTermCoreDirect
  Function.comp
  GetElem.getElem
  GetElem?.getElem?
  Array.instGetElemNatLtSize
  Array.instGetElem?NatLtSize
  Vector.instGetElemNatLt
  instPowNat
  Ix.Frontend.Canon.resolveCanonAddr
  Ix.Frontend.Circuit.Wire.unboxByte
  Ix.Frontend.Circuit.Wire.zeroDigestWords
  Ix.Frontend.Circuit.Wire.isByteListNil
  Ix.Frontend.Circuit.Wire.encodeBool
  Ix.Frontend.Circuit.Wire.encodeBinderInfoTag
  Ix.Frontend.Circuit.Wire.encodeSafetyByte
  Ix.Frontend.forceNat
  Ix.Frontend.Parser.InputContext.bindNat
  Ix.Frontend.Parser.ParserState.bindState
  Ix.Frontend.Parser.IxParserEnv.bindParserEnv
  Ix.Frontend.Parser.bindPeek
  Ix.Frontend.Parser.nodeFn
  Ix.Frontend.Parser.atomicFn
  Ix.Frontend.Parser.orelseFn
  Ix.Frontend.Parser.tryOrElseFn
  Ix.Frontend.Parser.seqFn
  Ix.Frontend.Parser.optionalFn
  Ix.Frontend.Parser.withPrecFn
  Ix.Frontend.NameMap.bindMap
  Ix.Frontend.NameSet.bindSet
  Ix.Frontend.Elab.IxElabEnv.bindEnv

/-! ## Keep Split Cold Parser Helpers Outlined (Narrow Hot Chips) -/

attribute [circuit_noinline]
  Ix.Frontend.Parser.isDefaultKeywordAI
  Ix.Frontend.Parser.isDefaultKeywordLW
  Ix.Frontend.Parser.matchDefaultUtf8TokenBytes
  Ix.Frontend.Parser.matchDefaultAsciiOpBytes
  Ix.Frontend.Parser.lookupDefaultInfixOpCore
  Ix.Frontend.Parser.isCommandStartAtom
  Ix.Frontend.Parser.isCommandStartWord
  Ix.Frontend.Parser.commandNonDeclFn
  Ix.Frontend.Parser.commandWordFn
  Ix.Frontend.Parser.scanUtf8LetterLike
  Ix.Frontend.Parser.scanSpecialLitToken
  Ix.Frontend.Parser.scanEscapedIdentComponent
  Ix.Frontend.Parser.scanMergeIdentComponent
  Ix.Frontend.Parser.leadTermQuote
  Ix.Frontend.Parser.leadTermQuantifier
  Ix.Frontend.Parser.leadTermLetHave
  Ix.Frontend.Parser.leadTermDelims
  Ix.Frontend.Parser.tacticCoreSimple
  Ix.Frontend.Parser.tacticCoreBinders
  Ix.Frontend.Parser.tacticSeqCoreStep
  Ix.Frontend.Parser.scanNextToken
  Ix.Frontend.Parser.peekToken
  Ix.Frontend.Parser.symbolFn
  Ix.Frontend.Parser.identFn
  Ix.Frontend.Parser.sepBy1IdentCommaFn
  Ix.Frontend.Parser.optDerivingFn
  Ix.Frontend.Parser.optDeclSigTypeFn
  Ix.Frontend.Parser.matchDefaultTokenBytes
  Ix.Frontend.Parser.parseNotationItemsLoop
  Ix.Frontend.Parser.parseStructureOrClassDecl
  Ix.Frontend.Parser.structFieldDeclFn
  Ix.Frontend.Parser.rcasesPatAtomFn
  Ix.Frontend.Parser.trailNotationStep
  Ix.Frontend.Parser.trailAtomOpStep
  Ix.Frontend.Parser.updateParserEnvFromCommand
  Ix.Frontend.Elab.elabTermLetGo
  Ix.Frontend.Elab.elabTermLetRecGo
  Ix.Frontend.Elab.elabTermHaveGo
  Ix.Frontend.Elab.elabTermBinOpGo
  Ix.Frontend.Elab.elabTermAnonCtorGo
  Ix.Frontend.Elab.elabTermStructInstGo
  Ix.Frontend.Elab.elabTermIfGo
  Ix.Frontend.Elab.elabTermMatchGo
  Ix.Frontend.Elab.elabTermAppGo
  Ix.Frontend.Elab.elabStructureFieldsCorePure
  Ix.Frontend.Elab.elabDerivingHandlersCorePure
  Ix.Frontend.Elab.seedCoreBasic
  Ix.Frontend.Elab.seedCoreBoolNat
  Ix.Frontend.Elab.seedCorePUnitUnit
  Ix.Frontend.Elab.seedCoreEq
  Ix.Frontend.Elab.seedCoreLogic
  Ix.Frontend.Elab.seedCoreTrueFalseNotNe
  Ix.Frontend.Elab.seedCoreAndOr
  Ix.Frontend.Elab.seedCoreIffExists
  Ix.Frontend.Elab.seedCoreData
  Ix.Frontend.Elab.seedCoreProd
  Ix.Frontend.Elab.seedCoreList
  Ix.Frontend.Elab.seedCoreString
  Ix.Frontend.Elab.seedCorePrimAxioms
  Ix.Frontend.Elab.seedCoreClasses
  Ix.Frontend.Elab.seedCoreClassesBody
  Ix.Frontend.Elab.seedCoreOrderRel
  Ix.Frontend.Elab.seedCoreDecidable
  Ix.Frontend.Elab.seedCoreSubSigma
  -- Keep pattern-matching helpers outlined so their `*.match_1` splitters collapse once
  -- instead of being duplicated across dozens of call sites before ANF shrinks them:
  Ix.Frontend.Syntax.getKind
  Ix.Frontend.Syntax.getKindF
  Ix.Frontend.Syntax.isOfKind
  Ix.Frontend.Syntax.isOfKindF
  Ix.Frontend.Syntax.isMissing
  Ix.Frontend.Syntax.isNone
  Ix.Frontend.Syntax.getArgs
  Ix.Frontend.Syntax.getArgsStx
  Ix.Frontend.Syntax.getNumArgs
  Ix.Frontend.Syntax.getArg
  Ix.Frontend.Syntax.getOptional?
  Ix.Frontend.Syntax.getId
  Ix.Frontend.Syntax.getIdF
  Ix.Frontend.Syntax.getAtomVal
  Ix.Frontend.Name.isAnonymous
  Ix.Frontend.Name.beqStruct
  Ix.Frontend.Name.cmpStruct
  Ix.Frontend.Name.append
  Ix.Frontend.Expr.beqStruct
  Ix.Frontend.Level.beqStruct
  Ix.Frontend.Sym.toString
  Ix.Frontend.Sym.ofString
  Ix.Frontend.Sym.beq
  Ix.Frontend.FName.toIxName
  Ix.Frontend.FName.beq
  Ix.Frontend.Stx.toArray
  Ix.Frontend.Stx.toList
  Ix.Frontend.Stx.getD
  Ix.Frontend.Stx.get?
  Ix.Frontend.Elab.stripMData
  Ix.Frontend.Elab.evalNatLit?
  Ix.Frontend.Elab.evalCharCode?
  Ix.Frontend.Elab.evalCharCodeList?
  Ix.Frontend.Elab.tryReduceUnaryPrim
  Ix.Frontend.Elab.tryReduceBinaryPrim
  Ix.Frontend.Elab.strLitToCtorExpr
  Ix.Frontend.Elab.mkBoolExpr
  Ix.Frontend.Elab.getAppFnArgs
  Ix.Frontend.Elab.instantiate1
  Ix.Frontend.Elab.substExprLevelParams
  Ix.Frontend.Elab.liftLooseBVars
  Ix.Frontend.Elab.hasLooseBVars
  Ix.Frontend.Elab.isDefEqPure
  Ix.Frontend.Elab.isDefEqMVarStep
  Ix.Frontend.Elab.isDefEqStructStep
  Ix.Frontend.Elab.isDefEqWhnfStep
  Ix.Frontend.Elab.isDefEqWhnfBinderStep
  Ix.Frontend.Elab.isDefEqWhnfAtomStep
  Ix.Frontend.Elab.whnfPure
  Ix.Frontend.Elab.inferTypePure
  Ix.Frontend.Elab.synthInstancePure
  Ix.Frontend.Elab.decodeBinderNode
  Ix.Frontend.Elab.collectAutoImplicitGroups
  Ix.Frontend.processCommandPass1
  Ix.Frontend.scanSyntaxRefsStep
  Ix.Frontend.scanSyntaxRefsMap
  Ix.Frontend.scanPatternMapStep
  Ix.Frontend.scanPatternMap
  Ix.Frontend.extractDeclDepsMap
  Ix.Frontend.scheduleModuleDeclsMap
  Ix.Frontend.resolveIdentInScopeMap
  Ix.Frontend.Parser.decodeNotationOrMacroDecl
  Ix.Frontend.Canon.compareExpr
  Ix.Frontend.Circuit.Wire.parseAddrWords

/-! ## Fuel-Erasable Parser Loops (`2^55` Fuel -> Memoization under `--certified-build`) -/

attribute [circuit_fuel]
  Ix.Frontend.Parser.skipBlockCommentBytes
  Ix.Frontend.Parser.skipWhitespaceBytes
  Ix.Frontend.Parser.scanIdentRestBytes
  Ix.Frontend.Parser.manyIdentLoop
  Ix.Frontend.Parser.sepByIdentCommaLoop
  Ix.Frontend.Parser.manySameLineIdentLoop
  Ix.Frontend.Parser.manyLevelAtomAddLoop
  Ix.Frontend.Parser.levelStep
  Ix.Frontend.Parser.sepByLevelCommaLoop
  Ix.Frontend.Parser.manyBinderIdentLoop
  Ix.Frontend.Parser.manySameLineBinderIdentLoop
  Ix.Frontend.Parser.manyBracketedBinderLoop
  Ix.Frontend.Parser.manySimpleOrBracketedBinderLoop
  Ix.Frontend.Parser.sepByTermCommaLoop
  Ix.Frontend.Parser.sepByRcasesPatCommaLoop
  Ix.Frontend.Parser.sepByRcasesPatAltLoop
  Ix.Frontend.Parser.manyCalcStepLoop
  Ix.Frontend.Parser.manySameLineRcasesPatAtomLoop
  Ix.Frontend.Parser.manySameLineTermArgLoop
  Ix.Frontend.Parser.sepByRwRuleCommaLoop
  Ix.Frontend.Parser.manyTacticFirstBranchLoop
  Ix.Frontend.Parser.manyTacticAltLoop
  Ix.Frontend.Parser.manyTacticStepLoop
  Ix.Frontend.Parser.manyMatchAltLoop
  Ix.Frontend.Parser.sepByFieldAssignCommaLoop
  Ix.Frontend.Parser.trailingTermLoop
  Ix.Frontend.Parser.termStep
  Ix.Frontend.Parser.manyCtorDeclLoop
  Ix.Frontend.Parser.manyStructFieldDeclLoop
  Ix.Frontend.Parser.manyWhereItemLoop
  Ix.Frontend.Parser.manyInstanceFieldAssignLoop
  Ix.Frontend.Parser.manyMutualCmdLoop
  Ix.Frontend.Parser.manyMergeArmLoop
  Ix.Frontend.Parser.commandStep
  Ix.Frontend.Parser.parseModuleLoopRaw

/-! ## Dedicated Singleton Groups for Hot Narrow Parser Loops (Prevent `auto_grp_*` Width Bloat) -/

attribute [circuit_group "ixfe_hot_sym_beq"]     Ix.Frontend.Sym.beq
attribute [circuit_group "ixfe_hot_sym_append"]  Ix.Frontend.Sym.append
attribute [circuit_group "ixfe_hot_sym_rev"]     Ix.Frontend.Sym.reverseAcc
attribute [circuit_group "ixfe_hot_sym_len"]     Ix.Frontend.Sym.lengthAcc
attribute [circuit_group "ixfe_hot_sym_utf8cnt"] Ix.Frontend.Sym.utf8CharCountAcc
attribute [circuit_group "ixfe_hot_sym_utf8val"] Ix.Frontend.Sym.validateUtf8
attribute [circuit_group "ixfe_hot_fname_beq"]   Ix.Frontend.FName.beq
attribute [circuit_group "ixfe_hot_skip_ws"]     Ix.Frontend.Parser.skipWhitespaceBytes
attribute [circuit_group "ixfe_hot_skip_hws"]    Ix.Frontend.Parser.skipHorizontalWhitespaceBytes
attribute [circuit_group "ixfe_hot_scan_id"]     Ix.Frontend.Parser.scanIdentRestBytes
attribute [circuit_group "ixfe_hot_scan_tok"]    Ix.Frontend.Parser.scanNextToken
attribute [circuit_group "ixfe_hot_tok"]         Ix.Frontend.Parser.tokenFn
attribute [circuit_group "ixfe_hot_peek"]        Ix.Frontend.Parser.peekToken
attribute [circuit_group "ixfe_hot_sym_fn"]      Ix.Frontend.Parser.symbolFn
attribute [circuit_group "ixfe_hot_pop_stx"]     Ix.Frontend.Parser.SyntaxStack.popTopNStx
attribute [circuit_group "ixfe_hot_drop_stx"]    Ix.Frontend.Parser.SyntaxStack.dropTopN
attribute [circuit_group "ixfe_hot_stx_size"]    Ix.Frontend.Stx.sizeAux
attribute [circuit_group "ixfe_hot_enc_stx"]     Ix.Frontend.Circuit.Wire.encodeSyntaxAcc
attribute [circuit_group "ixfe_hot_enc_fname"]   Ix.Frontend.Circuit.Wire.encodeFNameAcc
attribute [circuit_group "ixfe_hot_enc_varnat"]  Ix.Frontend.Circuit.Wire.encodeVarNatFuel
attribute [circuit_group "ixfe_hot_enc_u8"]      Ix.Frontend.Circuit.Wire.u8ListEncodeAcc
attribute [circuit_group "ixfe_hot_enc_name"]    Ix.Frontend.Circuit.Wire.encodeNameAcc
attribute [circuit_group "ixfe_hot_enc_expr"]    Ix.Frontend.Circuit.Wire.encodeExprAcc?
attribute [circuit_group "ixfe_hot_enc_const"]   Ix.Frontend.Circuit.Wire.encodeConstantAcc?
attribute [circuit_group "ixfe_hot_dec_stx"]     Ix.Frontend.Circuit.Wire.decodeSyntaxFuel
attribute [circuit_group "ixfe_hot_dec_fname"]   Ix.Frontend.Circuit.Wire.decodeFNameFuel
attribute [circuit_group "ixfe_hot_dec_varnat"]  Ix.Frontend.Circuit.Wire.decodeVarNatLoop
attribute [circuit_group "ixfe_hot_dec_sym"]     Ix.Frontend.Circuit.Wire.decodeSymCharsRev
attribute [circuit_group "ixfe_hot_name_cmp"]    Ix.Frontend.Name.cmpStruct
attribute [circuit_group "ixfe_hot_name_beq"]    Ix.Frontend.Name.beqStruct
attribute [circuit_group "ixfe_hot_inst1"]       Ix.Frontend.Elab.instantiate1At
attribute [circuit_group "ixfe_hot_abs_fvar"]    Ix.Frontend.Elab.abstractFVarAt
attribute [circuit_group "ixfe_hot_nm_contains"] Ix.Frontend.NameMap.contains
attribute [circuit_group "ixfe_hot_nm_ins"]      Ix.Frontend.NameMap.ins
attribute [circuit_group "ixfe_hot_enc_lvls"]    Ix.Frontend.Circuit.Wire.encodeLevelsListAcc
attribute [circuit_group "ixfe_hot_enc_lvl"]     Ix.Frontend.Circuit.Wire.encodeLevelAcc
attribute [circuit_group "ixfe_hot_enc_names"]   Ix.Frontend.Circuit.Wire.encodeNamesListAcc
attribute [circuit_group "ixfe_hot_fast_tok"]    Ix.Frontend.Parser.matchDefaultTokenBytes
attribute [circuit_group "ixfe_hot_fast_kw"]     Ix.Frontend.Parser.isDefaultKeyword
attribute [circuit_group "ixfe_hot_fast_arg"]    Ix.Frontend.Parser.defaultCanStartArgAtom
attribute [circuit_group "ixfe_hot_fast_infix"]  Ix.Frontend.Parser.lookupDefaultInfixOp?
attribute [circuit_group "ixfe_hot_lead_term"]   Ix.Frontend.Parser.leadTermFn
attribute [circuit_group "ixfe_hot_trail_term"]  Ix.Frontend.Parser.trailingTermLoop

/-! ## Split Wide Parser Dispatchers (Keep Per-Chip Polynomial Nodes Under `stark-key` v6 u16 Limit) -/

attribute [circuit_split_fastpath]
  Ix.Frontend.Parser.leadTermDelims
  Ix.Frontend.Parser.tacticCoreBinders
  Ix.Frontend.Parser.leadTermLetHave
  Ix.Frontend.Parser.leadTermFn
  Ix.Frontend.Parser.tacticSeqCoreStep
  Ix.Frontend.Parser.tacticCoreSimple
  Ix.Frontend.Parser.leadTermQuantifier
  Ix.Frontend.Parser.leadTermQuote
  Ix.Frontend.Parser.trailAtomOpStep
  Ix.Frontend.Parser.commandNonDeclFn
  Ix.Frontend.Parser.commandWordFn
  Ix.Frontend.Parser.commandStep
  Ix.Frontend.Parser.lookupDefaultInfixOpCore
  Ix.Frontend.Parser.matchDefaultAsciiOpBytes
  Ix.Frontend.Parser.matchDefaultTokenBytes
  Ix.Frontend.Parser.scanNextToken
  Ix.Frontend.Parser.optDerivingFn
  Ix.Frontend.Parser.optDeclSigTypeFn
  Ix.Frontend.Elab.inferTypePure
