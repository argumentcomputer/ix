import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.Translate.PureVerifyBridge
import IxCCAiur.BoundHookBelow
import IxCCAiur.CertifiedBindings23
import IxCCAiur.CertifiedBuild

/-! # Certified Driver-to-`CertifiedFrontendLinkedBelow` Bridge (`IxCCAiur.Frontend.CompiledDriverBridge`)

Frontend analogue of `IxCCAiur.IxVM.CompiledDriverBridge` for the four `VerifyParams`-ABI circuits
(`verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, `verifyElabIxonLitePure`): builds the
certificate `CompiledEndToEnd.CertifiedFrontendLinkedBelow verFn fr rootIdx _` that every bounded
theorem of `IxCCAiur.Frontend.CompiledEndToEnd` takes as a hypothesis.

These theorems are conditional. What they take, and what kind of fact each input is:

* **Run-evaluable equations and Booleans** (a gate program can evaluate them on a compiled package):
  `Driver.frontCertified … = .ok fr`, `Driver.linkTypedWithEnv … = .ok l` (unfused, no const-fold),
  the certified cutover gate
  `(evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) allowlist? rootName
    false false false false expectedRootAddr?).mandatoryOk = true`,
  and `Translate.checkTranslatorBinding … = true`.
* **`hRunTrans`** — not a Boolean: the statement that the compiled source program, run at the root,
  returns the value of the Lean function `verFn` on every input. It has to come from a
  translation-validation run on the closure of each root, as it does for the compiled IxVM.
* **`hBound`** — not a Boolean: the clocked simulation of the linked intrinsic bindings
  (`BigBoundHookBelow`), needed whenever the package's big-`Nat` plan is not empty.

Section 1 states the soundness of the cutover gate at an explicit root address. The existing
`CertifiedBuild.certifiedCutoverChecks_implies_hyps` is stated at `expectedRootAddr? = none`, and at
`none` the root check is `false` for every root name other than `IxCCAiur.IxVM.verify`
(`CertifiedBuild.checkFrontPureVerifyRootName_nonDefault_none_false`), so `CertifiedCutoverHyps` has
no inhabitant for a frontend root. `CertifiedCutoverAddrHyps` is the same bundle with the root check
at the address the gate was actually evaluated with.

The construction covers the unfused link with no `DeadJpErase` change and no const-fold, which is
what `CertifiedFrontendLinkedBelow` (a plain `FirChain`) can describe.

Section 4 restates the bounded single-run package theorems
(`CompiledEndToEnd.compiled_frontend_package_fields16_single_run_soundness_bounded_withCap` and its
per-chip counterpart `…_perChip`) with the certificate hypothesis replaced by these inputs, for any
verifier and for each of the four circuits, covering both the uniform-budget build
(`buildExportedOf` / `formalKeyOfCertOf`) and the per-chip degree-budget build
(`buildExportedOfPerChip` / `formalKeyOfCertPerChip`). -/

set_option autoImplicit false

/-! ## Section 1: Soundness of the Cutover Gate at an Explicit Root Address -/

namespace IxCC.AiurBackend.CertifiedBuild

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir (Program FunId)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (Fn qualified entryName funName)
open IxCC.AiurBackend.TypedRep (scanFeatures repOf dataIsPtr dataFieldNeedsPtr)
open IxCC.AiurBackend.BigNatLower (BigNatPlan)
open IxCC.AiurBackend.BigNatWholeProof (bigFast isUnboundFnName bigCoreProgram)
open IxCC.AiurBackend.InlineFuseProof (isProgQName checkInlineFuseSideCond)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (checkNoDollarCalls checkNoCallsTo checkProgNonGeneric checkNoDollarMaps
   checkTypedTier checkPrunedFunctions checkOnlyPruned
   checkHelpersSelfContained checkLibNoProgCalls checkLibNoProgCallsExcept
   checkInlineFuseDriverExcept inlineFuseDepthBound)

/-- `CertifiedCutoverHyps` with the root identity check stated at the expected root address
`expectedRootAddr?` the gate was evaluated with (the `--expected-root-address` of the build), in
place of the default `none`. Every other field is the same as in `CertifiedCutoverHyps`. -/
structure CertifiedCutoverAddrHyps (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) (rootIdx : Nat)
    (front? : Option Driver.Front)
    (expectedRootName : String)
    (expectedRootAddr? : Option IxCC.Ixon.Address) : Prop where
  unfused : inlineFuseEnabled = false
  fuelFloor55 : FuelErase.minFuel55Bound ≤ fuelEraseMin
  constFoldEq : l.firWork = l.firBase
  firChain :
    FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firBase
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf
  bigCore : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true
  typedWorldFinal : TypedWorld.checkTypedWorld l.prepared.environment.source l.lowered = true
  kernelPrimWorld :
    l.bigNatPlan.isEmpty = false →
    KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true
  emptyBindings : l.bigNatPlan.isEmpty = true → l.boundFunIds = []
  skipNonIxVMIO :
    (match l.aliasSpec? with | some spec => [spec.entry] | none => []).all
      (fun nm => !isIxVMIOQName nm) = true
  blake3World : Blake3Spec.checkBlake3World l.prepared.environment.source = true
  ixvmIOWorld : WitnessIO.IxVMIOWorld l.prepared.environment.source.world
  aliasSelected :
    ∃ spec, l.aliasSpec? = some spec ∧ spec.entry = l.entry ∧
      ∃ entry, l.prepared.find? l.entry = some entry ∧ entry.resolved.name = l.entry
  rootInfo :
    ∃ root fd,
      l.firInput.exports[rootIdx]? = some root ∧
      root ∈ l.firInput.exports ∧
      l.firWork.fun? root = some fd ∧
      root < l.firWork.size ∧
      l.fuelErase.plan.get? root = none
  unfusedHyps :
    ∃ lpRaw,
      l.loweredRaw? = some lpRaw ∧
      checkUnfusedBigLoweredWorld l.prepared.environment.source lpRaw l.bigNatPlan l.boundFunIds = true
  paramsActive : ∃ desc, l.paramsDesc? = some desc
  paramsHyps :
    ∀ desc, l.paramsDesc? = some desc →
    ∀ root, l.firInput.exports[rootIdx]? = some root →
      let entryLocal := l.paramsEntryName?.getD (entryName 0)
      let firLow : Program := { l.firWork with exports := [] }
      desc.matches l.firWork l.lowered.cert root = true ∧
      paramsBigRepClean l.firWork l.lowered.cert l.bigNatPlan desc root = true ∧
      bigCoreProgram firLow l.lowered.cert l.bigNatPlan = true ∧
      desc.matches firLow l.lowered.cert root = true ∧
      paramsBigRepClean firLow l.lowered.cert l.bigNatPlan desc root = true ∧
      ParamsEntry.ParamsReadersWorld l.prepared.environment.source.world desc ∧
      Gadgets.WorldHasFn l.prepared.environment.source.world (qualified entryLocal)
        ParamsEntry.paramsEntryParamNames
        (Lower.qualifyExprF Driver.F (ParamsEntry.paramsEntryBody desc (funName root))) ∧
      (∀ spec, l.aliasSpec? = some spec →
        Gadgets.WorldHasFn l.prepared.environment.source.world spec.entry
          ParamsEntry.paramsEntryParamNames
          (.call (qualified entryLocal) (some [])
            (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := Driver.F)))))
  frontPresent : ∃ fr, front? = some fr
  /-- Front-half checks. The second conjunct is the root identity check at `expectedRootAddr?`. -/
  frontHyps :
    ∀ fr, front? = some fr →
    ∀ desc, l.paramsDesc? = some desc →
      fr.levels.fir = l.firInput ∧
      checkFrontPureVerifyRootName fr rootIdx expectedRootName expectedRootAddr? = true ∧
      ∃ rootAddr srcRoot cids,
        fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot) ∧
        FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids ∧
        checkFrontPureVerifyArity fr.levels rootIdx srcRoot = true ∧
        checkFrontPureVerifyCtors fr.levels cids = true ∧
        checkFrontPureVerifyDesc fr.levels desc cids = true ∧
        checkFrontPureVerifyP4 fr.levels l.firWork desc cids = true
  bytesPrimWorld :
    BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = true →
    BytesPrimSpec.checkBytesPrimWorld l.prepared.environment.source = true
  bytesPrimContracts :
    BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = true →
    BytesPrimSpec.BytesPrimContracts l.prepared.environment.source.world
  codecPrimWorld :
    CodecPrimLink.usesCodecPrimLibrary l.lowered.program.functions = true →
    CodecPrimSpec.checkCodecPrimWorld l.prepared.environment.source = true
  codecPrimContracts :
    CodecPrimLink.usesCodecPrimLibrary l.lowered.program.functions = true →
    CodecPrimSpec.CodecPrimContracts l.prepared.environment.source.world
  noRecursivePtrEqWraps :
    (∀ w ∈ l.ptrEqWrapFns, w.2.2 = false) ∨
    ((l.ptrEqWrapFns = [] ∨
      PtrEqReflect.checkReflEqProgramCtorBounded l.firWork l.lowered.cert
        (PtrEqReflect.discoverPtrEqCands l.firWork l.lowered.cert) = true) ∧
     let firLow : Program := { l.firWork with exports := [] }
     BigNatWholeProof.BigPtrEqClockBudgetRelative firLow l.lowered.cert l.resolvedSched l.bigNatPlan
       (activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan)
       (activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan))
  certifiedBindingsAllowlist : CertifiedBindingsAllowlistProp l none

/-- **Soundness of the cutover gate at an explicit root address.** Passing
`(evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? allowlist?
  expectedRootName false false false false expectedRootAddr?).mandatoryOk = true`
(the unfused form: no const-fold, no `DeadJpErase` step, no inline-fuse, no stream elimination)
proves `CertifiedCutoverAddrHyps` at the same `expectedRootName` and `expectedRootAddr?`, and the
allowlist invariant at `allowlist?`. At `expectedRootAddr? = none` this is the statement of
`certifiedCutoverChecks_implies_hyps`. -/
theorem certifiedCutoverChecks_rootAddr_implies_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? allowlist?
      expectedRootName false false false false expectedRootAddr?).mandatoryOk = true) :
    CertifiedCutoverAddrHyps l fuelEraseMin inlineFuseEnabled rootIdx front? expectedRootName
        expectedRootAddr? ∧
      CertifiedBindingsAllowlistProp l allowlist? := by
  unfold CertifiedCutoverReport.mandatoryOk evaluateCertifiedCutoverChecks evaluateCertifiedChecks at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoCF, hFuel⟩, hDead⟩, hPoly⟩, hSplit⟩, hBC⟩,
    _hWR⟩, hTWFinal⟩, hKpB⟩, hEmptyB⟩, hP4Root⟩, _hSkipNP⟩, hSkipIO⟩, _hNoCallsSkip⟩,
    _hTierPre⟩, _hNoDolC⟩, _hProgNG⟩, _hNoDolM⟩, _hLibExc⟩, hUnfOnly⟩, hFloor55⟩, hUnfBig⟩,
    hB3W⟩, hIxIO⟩, hAliasSel⟩, hParamsAct⟩, hMatch⟩, hClean⟩, hFnsOrR⟩, hBCLow⟩, hMatchLow⟩,
    hCleanLow⟩, hEntryFn⟩, hAliasW⟩, hFrontProv⟩, hFirEq⟩, hRootNm⟩, hCIdsFound⟩, hArity⟩,
    hCtors⟩, hDescOk⟩, hP4Ok⟩, hBytesPrim⟩, hCodecPrim⟩, hNoRecPtr⟩, hAllowlist⟩ := h
  have hAllowProp : CertifiedBindingsAllowlistProp l allowlist? :=
    checkTypedLinkedBindingsAllowlist_sound hAllowlist
  have hNIF : inlineFuseEnabled = false := by
    cases inlineFuseEnabled with
    | false => rfl
    | true => cases hUnfOnly
  have hFloor : FuelErase.minFuel55Bound ≤ fuelEraseMin := of_decide_eq_true hFloor55
  have hCF : l.firWork = l.firBase := (Driver.firProgramEq_eq hNoCF).symm
  have hFuelChain :
      l.fuelErase.program = l.firInput ∨
      FuelErase.eraseProgram? l.firInput l.fuelErase.plan fuelEraseMin false =
        some l.fuelErase.program := by
    rcases (Bool.or_eq_true _ _).mp hFuel with hEq | hOpt
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · cases hfe : FuelErase.eraseProgram? l.firInput l.fuelErase.plan fuelEraseMin false with
      | none => rw [hfe] at hOpt; cases hOpt
      | some P1 =>
        rw [hfe] at hOpt
        exact Or.inr (congrArg some (Driver.firProgramEq_eq hOpt))
  have hDeadChain :
      l.firDead = l.fuelErase.program ∨
      DeadFieldErase.eraseProgram? l.fuelErase.program l.deadIsDead = some l.firDead := by
    rcases (Bool.or_eq_true _ _).mp hDead with hEq | hOpt
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · cases hde : DeadFieldErase.eraseProgram? l.fuelErase.program l.deadIsDead with
      | none => rw [hde] at hOpt; cases hOpt
      | some P2 =>
        rw [hde] at hOpt
        exact Or.inr (congrArg some (Driver.firProgramEq_eq hOpt))
  have hPolyChain :
      l.firPoly = l.firDead ∨
      PolyFunSpecialize.checkCloneProgram l.firDead l.firPoly l.polyOrigOf = true := by
    rcases (Bool.or_eq_true _ _).mp hPoly with hEq | hChk
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr hChk
  have hSplitChain :
      l.firBase = l.firPoly ∨
      SplitFastpath.checkSplitProgram l.firPoly l.firBase = true := by
    rcases (Bool.or_eq_true _ _).mp hSplit with hEq | hChk
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr hChk
  refine ⟨
    { unfused := hNIF
      fuelFloor55 := hFloor
      constFoldEq := hCF
      firChain := ⟨hFuelChain, hDeadChain, hPolyChain, hSplitChain⟩
      bigCore := hBC
      typedWorldFinal := hTWFinal
      kernelPrimWorld := fun hne => by
        rw [hne, Bool.false_or] at hKpB
        exact hKpB
      emptyBindings := fun he => by
        rw [he, Bool.not_true, Bool.false_or] at hEmptyB
        exact List.isEmpty_iff.mp hEmptyB
      skipNonIxVMIO := hSkipIO
      blake3World := hB3W
      ixvmIOWorld := WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check hB3W) hIxIO
      aliasSelected := aliasSelected_of_check hAliasSel
      rootInfo := checkP4Root_sound hP4Root
      unfusedHyps := by
        cases hRaw : l.loweredRaw? with
        | none => rw [hRaw] at hUnfBig; cases hUnfBig
        | some lpRaw =>
          rw [hRaw] at hUnfBig
          exact ⟨lpRaw, rfl, hUnfBig⟩
      paramsActive := by
        cases hD : l.paramsDesc? with
        | none => rw [hD] at hParamsAct; cases hParamsAct
        | some desc => exact ⟨desc, rfl⟩
      paramsHyps := fun desc hDesc root hRoot => by
        rw [hDesc, hRoot] at hMatch hClean hFnsOrR hMatchLow hCleanLow hEntryFn
        rw [hDesc] at hAliasW
        dsimp only at hMatch hClean hFnsOrR hMatchLow hCleanLow hEntryFn hAliasW
        rw [hNIF] at hFnsOrR
        simp only [Bool.false_eq_true, ↓reduceIte] at hFnsOrR
        refine ⟨hMatch, hClean, hBCLow, hMatchLow, hCleanLow,
          ParamsEntry.paramsReadersWorld_of_check hFnsOrR,
          paramsEntryFnWorld_of_check hEntryFn, fun spec hSpec => ?_⟩
        obtain ⟨spec', hSpec', hW⟩ := paramsAliasWorldStrict_of_check hAliasW
        rw [hSpec, Option.some.injEq] at hSpec'
        subst hSpec'
        exact hW
      frontPresent := by
        cases hF : front? with
        | none => rw [hF] at hFrontProv; cases hFrontProv
        | some fr => exact ⟨fr, rfl⟩
      frontHyps := fun fr hFr desc hDesc => by
        rw [hFr] at hFirEq hRootNm hCIdsFound hArity hCtors hDescOk hP4Ok
        rw [hDesc] at hDescOk hP4Ok
        dsimp only at hFirEq hRootNm hCIdsFound hArity hCtors hDescOk hP4Ok
        refine ⟨Driver.firProgramEq_eq hFirEq, hRootNm, ?_⟩
        cases hCIds : FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src with
        | none =>
          rw [hCIds] at hCIdsFound
          cases hCIdsFound
        | some cids =>
          rw [hCIds] at hCtors hDescOk hP4Ok
          dsimp only at hCtors hDescOk hP4Ok
          cases hRoot : fr.levels.src.roots[rootIdx]? with
          | none =>
            rw [hRoot] at hArity
            cases hArity
          | some rs =>
            rcases rs with ⟨rootAddr, srcRoot⟩
            rw [hRoot] at hArity
            dsimp only at hArity
            exact ⟨rootAddr, srcRoot, cids, rfl, rfl, hArity, hCtors, hDescOk, hP4Ok⟩
      bytesPrimWorld := fun hUses => by
        rw [hUses, Bool.not_true, Bool.false_or] at hBytesPrim
        exact hBytesPrim
      bytesPrimContracts := fun hUses => by
        rw [hUses, Bool.not_true, Bool.false_or] at hBytesPrim
        exact BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks hBytesPrim
      codecPrimWorld := fun hUses => by
        rw [hUses, Bool.not_true, Bool.false_or] at hCodecPrim
        exact hCodecPrim
      codecPrimContracts := fun hUses => by
        rw [hUses, Bool.not_true, Bool.false_or] at hCodecPrim
        exact CodecPrimSpec.CodecPrimContracts.ofCheckGoldilocks hCodecPrim
      noRecursivePtrEqWraps := by
        rcases (Bool.or_eq_true _ _).mp hNoRecPtr with hNotRec | hCtorBoth
        · left
          cases hAny : l.ptrEqWrapFns.any (·.2.2) with
          | true => rw [hAny] at hNotRec; cases hNotRec
          | false =>
            intro w hw
            cases hw2 : w.2.2 with
            | false => rfl
            | true =>
              have hTrue : l.ptrEqWrapFns.any (·.2.2) = true := List.any_eq_true.mpr ⟨w, hw, hw2⟩
              rw [hAny] at hTrue
              cases hTrue
        · right
          simp only [Bool.and_eq_true] at hCtorBoth
          have hChkLow : IxCC.Fir.Shape.Checked { l.firWork with exports := [] } l.lowered.cert :=
            BigNatWholeProof.bigCoreProgram_checked hBCLow
          exact ⟨checkPtrEqCtorBounded_sound hCtorBoth.1,
            bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded hChkLow hCtorBoth.2⟩
      certifiedBindingsAllowlist := certifiedBindingsAllowlistProp_weaken_none hAllowProp },
    hAllowProp⟩

/-- The root of a package that passed the gate at `some expAddr` is the constant at `expAddr`:
`src.roots[rootIdx]` is `(expAddr, srcRoot)`, `src.lookup expAddr = some srcRoot`, and `expAddr` is a
constant of the content-addressed environment. -/
theorem CertifiedCutoverAddrHyps.rootAddress
    {l : Driver.TypedLinked} {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {fr : Driver.Front} {expectedRootName : String} {expAddr : IxCC.Ixon.Address}
    (h : CertifiedCutoverAddrHyps l fuelEraseMin inlineFuseEnabled rootIdx (some fr)
      expectedRootName (some expAddr)) :
    ∃ srcRoot,
      fr.levels.src.roots[rootIdx]? = some (expAddr, srcRoot) ∧
      fr.levels.src.lookup expAddr = some srcRoot ∧
      fr.input.env.consts.contains expAddr = true := by
  obtain ⟨desc, hDesc⟩ := h.paramsActive
  obtain ⟨_, hNm, _⟩ := h.frontHyps fr rfl desc hDesc
  obtain ⟨a, srcRoot, hRes, hRoot, hLook, hConst⟩ := checkFrontPureVerifyRootName_sound hNm
  have hRes' : some expAddr = some a := hRes
  have hEq : expAddr = a := Option.some.inj hRes'
  subst hEq
  exact ⟨srcRoot, hRoot, hLook, hConst⟩

/-- **Why the frontend needs its own statement.** For every root name other than
`IxCCAiur.IxVM.verify`, the bundle `CertifiedCutoverHyps` proved by
`certifiedCutoverChecks_implies_hyps` has no inhabitant: its root check is stated at the default
expected address `none`, where it is `false` (`checkFrontPureVerifyRootName_nonDefault_none_false`).
A theorem that takes `CertifiedCutoverHyps` at a frontend root name is therefore vacuous. -/
theorem certifiedCutoverHyps_false_of_nonDefaultRoot
    {l : Driver.TypedLinked} {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {fr : Driver.Front} {expectedRootName : String}
    (hne : expectedRootName ≠ expectedCertifiedRootName) :
    ¬ CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx (some fr) expectedRootName := by
  intro h
  obtain ⟨desc, hDesc⟩ := h.paramsActive
  have hNm := (h.frontHyps fr rfl desc hDesc).2.1
  rw [checkFrontPureVerifyRootName_nonDefault_none_false hne] at hNm
  cases hNm

/-- The four frontend root names are not the default certified root name. -/
theorem frontendRootNames_ne_default :
    "IxCCAiur.Frontend.verifyParsePure" ≠ expectedCertifiedRootName ∧
    "IxCCAiur.Frontend.verifyElabPure" ≠ expectedCertifiedRootName ∧
    "IxCCAiur.Frontend.verifyElabStxPure" ≠ expectedCertifiedRootName ∧
    "IxCCAiur.Frontend.verifyElabIxonLitePure" ≠ expectedCertifiedRootName := by
  decide

end IxCC.AiurBackend.CertifiedBuild

/-! ## Section 2: Source-to-Lean Agreement for a Generic Frontend Verifier -/

namespace IxCCAiur.Frontend.CompiledDriverBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCC.Fir (Program Fun FunId)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower (qualified funName entryName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (fieldCompatible64_goldilocks)
open IxCC.AiurBackend.BigNatLower (lowerProgramWithBigNat)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverAddrHyps evaluateCertifiedCutoverChecks
   certifiedCutoverChecks_rootAddr_implies_hyps bigLoweredWorld_of_checkUnfused)
open IxCC.AiurBackend.ParamsEntry (ParamsDesc paramsEntryParamNames)
open IxCC.AiurBackend.Driver
open IxCC.AiurBackend.Translate
  (PureVerifyCIds checkTranslatorBinding checkTranslatorBinding_sound encVerifyParams)
open IxCCAiur.Frontend.CompiledEndToEnd
  (PureFrontendFn FrontFrontendAgreement CertifiedFrontendLinkedBelow)

/-- **Generic source-to-Lean agreement from a translator run.** `FrontFrontendAgreement verFn` on
`functionsOnly P4` from the root arity check, the constructor alignment check, and `hRun`: the
source program run at `srcRoot` returns `verFn` on every input. Generic-`verFn` counterpart of
`Translate.cd3RootAgreement_of_pureVerifyRun`. -/
theorem frontFrontendAgreement_of_pureVerifyRun
    {verFn : PureFrontendFn}
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {desc : ParamsDesc} {P4 : Program} {cids : PureVerifyCIds}
    (hArity : IxCC.AiurBackend.Translate.pureVerifyRootArityOk front.src idx srcRoot = true)
    (hCtors : IxCC.AiurBackend.Translate.pureVerifyCtorsMatch front P4 desc cids = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run front.src k srcRoot
        [encVerifyParams cids p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontFrontendAgreement verFn cfg Psrc c front idx srcRoot desc (functionsOnly P4) where
  covered := Or.inl (IxCC.AiurBackend.Translate.exactDeclaredFO_of_rootArityOk hArity)
  agrees := fun p d _ _ _ => by
    obtain ⟨kSrc, hSrcRun⟩ := hRun (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7
    have hArgs := IxCC.AiurBackend.Translate.structuredArgs_encVerifyArgs hCtors p d
    rw [← IxCC.AiurBackend.Translate.firEncParams_withExports P4 [] desc p] at hArgs
    exact ⟨IxCC.AiurBackend.Translate.encVerifyArgs cids
        (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p) d, kSrc,
      .lit (verFn (IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p)
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7),
      hArgs, hSrcRun, IxCC.Recheck.srcReadbackAll_eq_nat_iff.2 rfl⟩

/-- `FrontFrontendAgreement verFn` on the linked package from the gate's front-half checks
(`CertifiedCutoverAddrHyps.frontHyps`), the translator binding check, and the translator run
`hRunTrans` stated at the translator's own root and constructor ids. -/
theorem frontFrontendAgreement_of_cutoverAddrHyps
    {verFn : PureFrontendFn}
    {l : TypedLinked} {fr : Front}
    {fuelEraseMin : Nat} {inlineFuseEnabled : Bool} {rootIdx : Nat}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    {desc : ParamsDesc} {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hCut : CertifiedCutoverAddrHyps l fuelEraseMin inlineFuseEnabled rootIdx (some fr)
      expectedRootName expectedRootAddr?)
    (hDesc : l.paramsDesc? = some desc)
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontFrontendAgreement verFn fr.cfg fr.input.program fr.cert fr.levels rootIdx manifestRoot
      desc (functionsOnly l.firWork) := by
  obtain ⟨⟨_rootAddr, hRoot⟩, cids, hCIds, hEqC⟩ := checkTranslatorBinding_sound hBind
  obtain ⟨_, _, rA, sR, c0, hRoot', hCIds', hArity, _, _, hP4Ok⟩ :=
    hCut.frontHyps fr rfl desc hDesc
  rw [hRoot, Option.some.injEq, Prod.mk.injEq] at hRoot'
  obtain ⟨rfl, rfl⟩ := hRoot'
  rw [hCIds, Option.some.injEq] at hCIds'
  subst hCIds'
  rw [IxCC.AiurBackend.Translate.checkFrontPureVerifyArity_eq] at hArity
  rw [IxCC.AiurBackend.Translate.checkFrontPureVerifyP4_eq] at hP4Ok
  exact frontFrontendAgreement_of_pureVerifyRun hArity hP4Ok (by rw [hEqC]; exact hRunTrans)

/-! ## Section 3: Certificate Construction -/

private theorem option_get_eq_some_fdb {α : Type} {o : Option α} (h : o.isSome = true) :
    o = some (o.get h) := by
  cases o with
  | none => cases h
  | some a => rfl

private theorem option_get_eq_of_eq_some_fdb {α : Type} {o : Option α} {a : α}
    (h : o.isSome = true) (hs : o = some a) : o.get h = a := by
  subst hs; rfl

private theorem rootAddr_isSome_of_bind_fdb {fr : Front} {rootIdx : Nat}
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true) :
    (fr.levels.src.roots[rootIdx]?).isSome = true := by
  obtain ⟨⟨rootAddr, hRoot⟩, _, _, _⟩ := checkTranslatorBinding_sound hBind
  rw [hRoot]; rfl

private theorem rootId_isSome_of_cutAddr {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hCut : CertifiedCutoverAddrHyps l fuelEraseMin false rootIdx (some fr)
      expectedRootName expectedRootAddr?) :
    (l.firInput.exports[rootIdx]?).isSome = true := by
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  rw [hRoot]; rfl

private theorem desc_isSome_of_cutAddr {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hCut : CertifiedCutoverAddrHyps l fuelEraseMin false rootIdx (some fr)
      expectedRootName expectedRootAddr?) :
    l.paramsDesc?.isSome = true := by
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  rw [hDesc]; rfl

private theorem fun_isSome_of_cutAddr {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hCut : CertifiedCutoverAddrHyps l fuelEraseMin false rootIdx (some fr)
      expectedRootName expectedRootAddr?) :
    ((functionsOnly l.firWork).fun?
      ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutAddr hCut))).isSome = true := by
  obtain ⟨root, fd, hRoot, _, hFun, _⟩ := hCut.rootInfo
  rw [option_get_eq_of_eq_some_fdb (rootId_isSome_of_cutAddr hCut) hRoot]
  change (l.firWork.fun? root).isSome = true
  rw [hFun]; rfl

private theorem loweredRaw_isSome_of_cutAddr {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {fr : Front} {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hCut : CertifiedCutoverAddrHyps l fuelEraseMin false rootIdx (some fr)
      expectedRootName expectedRootAddr?) :
    l.loweredRaw?.isSome = true := by
  obtain ⟨lpRaw, hRaw, _⟩ := hCut.unfusedHyps
  rw [hRaw]; rfl

/-- **Cutover-to-`CertifiedFrontendLinkedBelow` constructor** (16-scalar-field `--params-entry`
ABI, any 17-argument frontend verifier `verFn`). Frontend counterpart of
`IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_certifiedCutover`: every compiler, world,
alias and front-agreement field is discharged from `CertifiedCutoverAddrHyps`, `hRaw`/`hlow`,
`hFront`, the translator binding check, the translator run `hRunTrans`, and the bound hook
`hBound`. -/
def certifiedFrontendLinkedBelow_of_cutover
    (verFn : PureFrontendFn)
    (l : TypedLinked) (fr : Front) (fuelEraseMin rootIdx : Nat)
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hCut : CertifiedCutoverAddrHyps l fuelEraseMin false rootIdx (some fr)
      expectedRootName expectedRootAddr?)
    {lpOrig : LoweredProgram}
    (hRaw : l.loweredRaw? = some lpOrig)
    (hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true
      profileRows = .ok (lpOrig, l.bigNatPlan))
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : l.bigNatPlan.isEmpty = false →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
        (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedFrontendLinkedBelow verFn fr rootIdx (fun d => (List.ofFn d).map .field) where
  linked := l
  publicEntry := l.entry
  paramsEntry := qualified (l.paramsEntryName?.getD (entryName 0))
  levels := fr.levels
  hRunFir := hFront
  rootAddr := ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind_fdb hBind)).1
  srcRoot := manifestRoot
  root := (l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutAddr hCut)
  hSrcRoot := by
    obtain ⟨⟨rootAddr, hRoot⟩, _, _, _⟩ := checkTranslatorBinding_sound hBind
    have hfst :
        ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind_fdb hBind)).1 = rootAddr :=
      congrArg Prod.fst (option_get_eq_of_eq_some_fdb (rootAddr_isSome_of_bind_fdb hBind) hRoot)
    rw [hfst]
    exact hRoot
  hFirExport := by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq]
    exact option_get_eq_some_fdb (rootId_isSome_of_cutAddr hCut)
  P1 := l.fuelErase.program
  P2 := l.firDead
  P3 := l.firPoly
  P4 := l.firWork
  fplan := l.fuelErase.plan
  minFuel := fuelEraseMin
  isDead := l.deadIsDead
  origOf := l.polyOrigOf
  firChain := by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq, hCut.constFoldEq]
    exact hCut.firChain
  hRetained := by
    obtain ⟨root', _, hRoot', _, _, _, hPlan'⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_fdb (rootId_isSome_of_cutAddr hCut) hRoot']
    exact hPlan'
  shape := l.lowered.cert
  sched := l.resolvedSched
  lp := lpOrig
  boundFids := l.boundFunIds
  wBig := l.prepared.environment.source.world
  bindSlope := bindSlope
  bindSlack := bindSlack
  maxDepth := maxDepth
  hBigCore := by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    have hRootEq := option_get_eq_some_fdb (rootId_isSome_of_cutAddr hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.1
  hLow := by
    obtain ⟨lpRaw, hRaw', hUnfChk⟩ := hCut.unfusedHyps
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact bigLoweredWorld_of_checkUnfused fieldCompatible64_goldilocks
      hlow l.prepared.environment.source hUnfChk
  hBound := hBound
  hEmpty := hCut.emptyBindings
  fd := ((functionsOnly l.firWork).fun?
    ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutAddr hCut))).get
      (fun_isSome_of_cutAddr hCut)
  hFun := option_get_eq_some_fdb (fun_isSome_of_cutAddr hCut)
  hSz := by
    obtain ⟨root', _, hRoot', _, _, hSz', _⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_fdb (rootId_isSome_of_cutAddr hCut) hRoot']
    exact hSz'
  desc := l.paramsDesc?.get (desc_isSome_of_cutAddr hCut)
  hDesc := by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    have hRootEq := option_get_eq_some_fdb (rootId_isSome_of_cutAddr hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.1
  hClean := by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    have hRootEq := option_get_eq_some_fdb (rootId_isSome_of_cutAddr hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.1
  hIxIO := hCut.ixvmIOWorld
  hReaders := by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    have hRootEq := option_get_eq_some_fdb (rootId_isSome_of_cutAddr hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.1
  hParamsEntry := by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    have hRootEq := option_get_eq_some_fdb (rootId_isSome_of_cutAddr hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.2.1
  hEntryTransferN := fun depth d h' ev => by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    have hRootEq := option_get_eq_some_fdb (rootId_isSome_of_cutAddr hCut)
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    have hAlias := (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.2.2 spec hAliasSpec
    rw [hSpecEntry] at hAlias
    obtain ⟨dAlias, hltAlias, evEntry⟩ :=
      IxCC.AiurBackend.IxVMCertChain.evalFnN_alias_step
        (by decide : paramsEntryParamNames.Nodup) hAlias ev
    exact ⟨dAlias, h', Nat.le_of_lt hltAlias, Heap.Extends.refl h', evEntry⟩
  hFrontAgree := by
    have hDescEq := option_get_eq_some_fdb (desc_isSome_of_cutAddr hCut)
    exact frontFrontendAgreement_of_cutoverAddrHyps hCut hDescEq hBind hRunTrans

/-- **Driver-to-`CertifiedFrontendLinkedBelow` constructor.** Builds the certificate from
`Driver.frontCertified`, the unfused `Driver.linkTypedWithEnv`, the cutover gate evaluated at the
build's root name and root address, the translator binding check, the translator run `hRunTrans`
and the bound hook `hBound` — with no `lpOrig`/`hRaw`/`hlow`/`hFront` arguments. Frontend
counterpart of `IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertified`. -/
def certifiedFrontendLinkedBelow_of_driverCertified
    (verFn : PureFrontendFn)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    {allowlist? : Option IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingAllowlist}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) allowlist?
      expectedRootName false false false false expectedRootAddr?).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : l.bigNatPlan.isEmpty = false →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
        (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedFrontendLinkedBelow verFn fr rootIdx (fun d => (List.ofFn d).map .field) :=
  let hCut := (certifiedCutoverChecks_rootAddr_implies_hyps l fuelEraseMin false rootIdx (some fr)
    allowlist? hGate).1
  let hRaw : l.loweredRaw? = some (l.loweredRaw?.get (loweredRaw_isSome_of_cutAddr hCut)) :=
    option_get_eq_some_fdb (loweredRaw_isSome_of_cutAddr hCut)
  let hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true
      profileRows = .ok (l.loweredRaw?.get (loweredRaw_isSome_of_cutAddr hCut), l.bigNatPlan) := by
    obtain ⟨_, lpOrig, hRaw', hlow'⟩ := linkTypedWithEnv_certified_low hLinkDrv
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact hlow'
  certifiedFrontendLinkedBelow_of_cutover verFn l fr fuelEraseMin rootIdx hCut hRaw hlow
    (frontCertified_runFir hFrontDrv) hBind hRunTrans hBound

/-- **Auto-hints driver constructor** (counterpart of `certifiedFrontendLinkedBelow_of_driverCertified`
for `Driver.frontAutoCertified`, zero sidecar JSON). -/
def certifiedFrontendLinkedBelow_of_driverAutoCertified
    (verFn : PureFrontendFn)
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List IxCC.Ixon.Address}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : IxCC.AiurBackend.Driver.frontAutoCertified bytes roots limits noInlineAddrs frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    {allowlist? : Option IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingAllowlist}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) allowlist?
      expectedRootName false false false false expectedRootAddr?).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : l.bigNatPlan.isEmpty = false →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
        (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedFrontendLinkedBelow verFn fr rootIdx (fun d => (List.ofFn d).map .field) :=
  let hCut := (certifiedCutoverChecks_rootAddr_implies_hyps l fuelEraseMin false rootIdx (some fr)
    allowlist? hGate).1
  let hRaw : l.loweredRaw? = some (l.loweredRaw?.get (loweredRaw_isSome_of_cutAddr hCut)) :=
    option_get_eq_some_fdb (loweredRaw_isSome_of_cutAddr hCut)
  let hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true
      profileRows = .ok (l.loweredRaw?.get (loweredRaw_isSome_of_cutAddr hCut), l.bigNatPlan) := by
    obtain ⟨_, lpOrig, hRaw', hlow'⟩ := linkTypedWithEnv_certified_low hLinkDrv
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact hlow'
  certifiedFrontendLinkedBelow_of_cutover verFn l fr fuelEraseMin rootIdx hCut hRaw hlow
    (IxCC.AiurBackend.Driver.frontAutoCertified_runFir hFrontDrv) hBind hRunTrans hBound

/-- **Driver constructor for a package with an empty big-`Nat` plan**: when
`l.bigNatPlan.isEmpty = true` (a Boolean) the bound hook is not needed, and the only input that is
not run-evaluable is the translator run `hRunTrans`. -/
def certifiedFrontendLinkedBelow_of_driverCertified_emptyPlan
    (verFn : PureFrontendFn)
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    {allowlist? : Option IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingAllowlist}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) allowlist?
      expectedRootName false false false false expectedRootAddr?).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    (hPlan : l.bigNatPlan.isEmpty = true) (maxDepth : Nat) :
    CertifiedFrontendLinkedBelow verFn fr rootIdx (fun d => (List.ofFn d).map .field) :=
  certifiedFrontendLinkedBelow_of_driverCertified verFn hFrontDrv hLinkDrv hGate hBind hRunTrans
    (bindSlope := 0) (bindSlack := 0) (maxDepth := maxDepth)
    (fun hne => by rw [hPlan] at hne; cases hne)

/-! ## Section 4: Headline Theorems from Run-Evaluable Checks

The bounded package theorem of `IxCCAiur.Frontend.CompiledEndToEnd` with its certificate
hypothesis replaced by the inputs of Section 3: run-evaluable equations and Booleans, the
translator run `hRunTrans`, and the bound hook `hBound`. -/

section DriverHeadline

open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System Profile)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire (DigestWords)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.IxVM.CompiledVerifyBridge hiding Fp
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.Frontend
open IxCCAiur.Frontend.Semantics
open IxCCAiur.Frontend.CompiledEndToEnd

/-- The single-run bound concluded by
`CompiledEndToEnd.compiled_frontend_package_fields16_single_run_soundness_bounded_withCap`, named so
that the theorems below can state it once: the key/pin facts, and for every bounded-query byte-ROM
adversary the probability of an accepted batch (at row cap `rowCap`) carrying a claim `d` with
`¬ Concl d` is at most `min 1 (tightBound …)`. -/
def FrontendSingleRunBound (rowCap : Nat) (Concl : Digest16 → Prop)
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (cert : CompiledCertOf source entry id) (ex : Aiur.Execution.Export Fp) (entryIdx : Nat)
    (key : Key) (sys : System Goldilocks Digest)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) : Prop :=
  let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
  IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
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
            AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
            ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
              ¬ Concl d)
          (byteExperiment verifyM (keyedAdversary key sys T adv)
            fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
          min 1 (tightBound prof.bounds.shards NT N SQ Q W)

/-- Per-chip degree-budget counterpart of `FrontendSingleRunBound`: the single-run bound concluded
by `CompiledEndToEnd.compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip`
for a per-chip certificate `pc : CompiledCertOfPerChip source entry id`. -/
def FrontendSingleRunBoundPerChip (rowCap : Nat) (Concl : Digest16 → Prop)
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    (pc : CompiledCertOfPerChip source entry id) (ex : Aiur.Execution.Export Fp) (entryIdx : Nat)
    (key : Key) (sys : System Goldilocks Digest)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) : Prop :=
  let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
  IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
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
            AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
            ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
              ¬ Concl d)
          (byteExperiment verifyM (keyedAdversary key sys T adv)
            fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
          min 1 (tightBound prof.bounds.shards NT N SQ Q W)

section Uniform

variable
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    {allowlist? : Option IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingAllowlist}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) allowlist?
      expectedRootName false false false false expectedRootAddr?).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : l.bigNatPlan.isEmpty = false →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
        (some (bindSlope, bindSlack)) maxDepth)
    (hPtrEq :
      IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded (functionsOnly l.firWork)
        l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf l.prepared.environment.source l.entry id}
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (functionsOnly l.firWork)
          l.lowered.cert l.resolvedSched l.bigNatPlan)
        (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (functionsOnly l.firWork)
          l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (functionsOnly l.firWork)
            l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
        0 = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hDepthCap hHfuel in
/-- **Compiler-side contract from the driver checks.** The hypothesis `hProg` of
`compiled_frontend_package_fields16_single_run_soundness_bounded_withCap`, for any 17-argument
frontend verifier `verFn`, from the driver equations, the cutover gate, the translator binding
check, `checkActivePtrEqCtorBounded`, the static depth and fuel checks, the translator run
`hRunTrans` and the bound hook `hBound`. -/
theorem verifiedFrontendProgramFields16BoundedWithCap_of_driverCertified
    (verFn : PureFrontendFn)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    VerifiedFrontendProgramFields16BoundedWithCap rowCap verFn
      l.prepared.environment.source l.entry cert :=
  verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
    (certifiedFrontendLinkedBelow_of_driverCertified verFn hFrontDrv hLinkDrv hGate hBind
      hRunTrans hBound)
    cert hPtrEq hDepthCap hHfuel

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- **Bounded single-run frontend soundness from the driver checks** (16-scalar-field
`--params-entry` ABI, row cap `rowCap`, any verifier `verFn` with semantic conclusion `Concl`):
`compiled_frontend_package_fields16_single_run_soundness_bounded_withCap` with no certificate
hypothesis. -/
theorem compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap
    {verFn : PureFrontendFn} {Concl : Digest16 → Prop}
    (hSem : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d16 : Digest16),
      let d := addr64OfDigest16 d16
      ParamsByteListOk p →
      verFn p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 →
      Concl d16)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBound rowCap Concl cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_package_fields16_single_run_soundness_bounded_withCap hSem
    (verifiedFrontendProgramFields16BoundedWithCap_of_driverCertified hFrontDrv hLinkDrv hGate hBind
      hBound hPtrEq hDepthCap hHfuel verFn hRunTrans)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- `verifyParsePure`: bounded single-run soundness against `CompiledParseConclusion`. -/
theorem compiled_frontend_parse_driver_single_run_soundness
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyParsePure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBound rowCap CompiledParseConclusion cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap hFrontDrv hLinkDrv hGate
    hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel
    hbl hqn hqpow s₀ (Concl := CompiledParseConclusion)
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyParsePure_sound hv⟩) hRunTrans

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- `verifyElabPure`: bounded single-run soundness against `CompiledElabConclusion`. -/
theorem compiled_frontend_elab_driver_single_run_soundness
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabPure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBound rowCap CompiledElabConclusion cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap hFrontDrv hLinkDrv hGate
    hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel
    hbl hqn hqpow s₀ (Concl := CompiledElabConclusion)
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabPure_sound hv⟩) hRunTrans

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- `verifyElabStxPure`: bounded single-run soundness against `CompiledElabStxConclusion`. -/
theorem compiled_frontend_elab_stx_driver_single_run_soundness
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabStxPure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBound rowCap CompiledElabStxConclusion cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap hFrontDrv hLinkDrv hGate
    hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel
    hbl hqn hqpow s₀ (Concl := CompiledElabStxConclusion)
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabStxPure_sound hv⟩) hRunTrans

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- `verifyElabIxonLitePure`: bounded single-run soundness against
`CompiledElabIxonLiteConclusion`. -/
theorem compiled_frontend_elab_ixon_lite_driver_single_run_soundness
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabIxonLitePure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBound rowCap CompiledElabIxonLiteConclusion cert ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap hFrontDrv hLinkDrv hGate
    hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel
    hbl hqn hqpow s₀ (Concl := CompiledElabIxonLiteConclusion)
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabIxonLitePure_sound hv⟩) hRunTrans

end Uniform

section PerChip

variable
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true false profileRows = .ok l)
    {allowlist? : Option IxCC.AiurBackend.CertifiedBindings23.CertifiedBindingAllowlist}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr) allowlist?
      expectedRootName false false false false expectedRootAddr?).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : l.bigNatPlan.isEmpty = false →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
        (some (bindSlope, bindSlack)) maxDepth)
    (hPtrEq :
      IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded (functionsOnly l.firWork)
        l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (functionsOnly l.firWork)
          l.lowered.cert l.resolvedSched l.bigNatPlan)
        (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (functionsOnly l.firWork)
          l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (functionsOnly l.firWork)
            l.lowered.cert l.resolvedSched l.bigNatPlan) rowCap)
        0 = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- **Per-chip bounded single-run frontend soundness from the driver checks** (16-scalar-field
`--params-entry` ABI, row cap `rowCap`, `buildExportedOfPerChip`, any verifier `verFn` with
semantic conclusion `Concl`). -/
theorem compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap_perChip
    {verFn : PureFrontendFn} {Concl : Digest16 → Prop}
    (hSem : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d16 : Digest16),
      let d := addr64OfDigest16 d16
      ParamsByteListOk p →
      verFn p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 →
      Concl d16)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBoundPerChip rowCap Concl pc ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip hSem
    (verifiedFrontendProgramFields16BoundedWithCap_of_driverCertified hFrontDrv hLinkDrv hGate hBind
      hBound hPtrEq hDepthCap hHfuel verFn hRunTrans)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- `verifyParsePure` (per-chip): bounded single-run soundness against `CompiledParseConclusion`. -/
theorem compiled_frontend_parse_driver_single_run_soundness_perChip
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyParsePure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBoundPerChip rowCap CompiledParseConclusion pc ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap_perChip hFrontDrv hLinkDrv
    hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap
    hHfuel hbl hqn hqpow s₀ (Concl := CompiledParseConclusion)
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyParsePure_sound hv⟩) hRunTrans

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- `verifyElabPure` (per-chip): bounded single-run soundness against `CompiledElabConclusion`. -/
theorem compiled_frontend_elab_driver_single_run_soundness_perChip
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabPure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBoundPerChip rowCap CompiledElabConclusion pc ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap_perChip hFrontDrv hLinkDrv
    hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap
    hHfuel hbl hqn hqpow s₀ (Concl := CompiledElabConclusion)
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabPure_sound hv⟩) hRunTrans

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- `verifyElabStxPure` (per-chip): bounded single-run soundness against
`CompiledElabStxConclusion`. -/
theorem compiled_frontend_elab_stx_driver_single_run_soundness_perChip
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabStxPure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBoundPerChip rowCap CompiledElabStxConclusion pc ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap_perChip hFrontDrv hLinkDrv
    hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap
    hHfuel hbl hqn hqpow s₀ (Concl := CompiledElabStxConclusion)
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabStxPure_sound hv⟩) hRunTrans

include hFrontDrv hLinkDrv hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain
  hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- `verifyElabIxonLitePure` (per-chip): bounded single-run soundness against
`CompiledElabIxonLiteConclusion`. -/
theorem compiled_frontend_elab_ixon_lite_driver_single_run_soundness_perChip
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabIxonLitePure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    FrontendSingleRunBoundPerChip rowCap CompiledElabIxonLiteConclusion pc ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest :=
  compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap_perChip hFrontDrv hLinkDrv
    hGate hBind hBound hPtrEq hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap
    hHfuel hbl hqn hqpow s₀ (Concl := CompiledElabIxonLiteConclusion)
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabIxonLitePure_sound hv⟩) hRunTrans

end PerChip

end DriverHeadline

/-! ## Section 5: Axiom Fences -/

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_rootAddr_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_rootAddr_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverAddrHyps.rootAddress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.CertifiedBuild.CertifiedCutoverAddrHyps.rootAddress

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverHyps_false_of_nonDefaultRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.CertifiedBuild.certifiedCutoverHyps_false_of_nonDefaultRoot

/-- info: 'IxCC.AiurBackend.CertifiedBuild.frontendRootNames_ne_default' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IxCC.AiurBackend.CertifiedBuild.frontendRootNames_ne_default

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.frontFrontendAgreement_of_pureVerifyRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontFrontendAgreement_of_pureVerifyRun

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.frontFrontendAgreement_of_cutoverAddrHyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontFrontendAgreement_of_cutoverAddrHyps

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.certifiedFrontendLinkedBelow_of_cutover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedFrontendLinkedBelow_of_cutover

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.certifiedFrontendLinkedBelow_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedFrontendLinkedBelow_of_driverCertified

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.certifiedFrontendLinkedBelow_of_driverCertified_emptyPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedFrontendLinkedBelow_of_driverCertified_emptyPlan

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.verifiedFrontendProgramFields16BoundedWithCap_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFrontendProgramFields16BoundedWithCap_of_driverCertified

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_parse_driver_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_parse_driver_single_run_soundness

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_elab_driver_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_driver_single_run_soundness

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_elab_stx_driver_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_stx_driver_single_run_soundness

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_elab_ixon_lite_driver_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_driver_single_run_soundness

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_driver_fields16_single_run_soundness_bounded_withCap_perChip

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_parse_driver_single_run_soundness_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_parse_driver_single_run_soundness_perChip

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_elab_driver_single_run_soundness_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_driver_single_run_soundness_perChip

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_elab_stx_driver_single_run_soundness_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_stx_driver_single_run_soundness_perChip

/-- info: 'IxCCAiur.Frontend.CompiledDriverBridge.compiled_frontend_elab_ixon_lite_driver_single_run_soundness_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_driver_single_run_soundness_perChip

end IxCCAiur.Frontend.CompiledDriverBridge
