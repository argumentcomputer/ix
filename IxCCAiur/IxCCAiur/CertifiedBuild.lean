import IxCCAiur.Driver
import IxCCAiur.LinkPasses
import IxCCAiur.FirPassCompose
import IxCCAiur.ConstFoldProof
import IxCCAiur.BigNatWholeProof
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.InlineFuseNonVac
import IxCCAiur.ParamsEntrySound
import IxCCAiur.KernelPrimSpec
import IxCCAiur.CertifiedBindings23
import IxCCAiur.StreamElimStageBBridge
import IxCC.Recheck.Declared

/-! # Certified Build Gate, Exact `hfuel` Bounds, Diagnostics & Implication Theorems

Provides the decidable certified-build gates, parametric `rowCap`/`hfuel` bounds, cutover gate,
general (non-`--params-entry`) gate, and formal implication theorems connecting boolean driver
checks to the compiler hypotheses of `IxVMCertChain`, `CompiledDriverBridge`, and
`GeneralDriverSound`:

1. **Deduplicated wrapper-aware driver checks (Section 1):**
   Reuses `InlineFuseDriverBridge.{checkLibNoProgCallsExcept, checkNoCallsTo,
   checkHelpersSelfContained, checkInlineFuseDriverExcept}` and `LinkPasses.{checkRunSub,
   runSub_of_checkRunSub, missingUnboundFns}`.
2. **Exact `hfuel` clock-bound formulas, static `2^55` checker, & parametric `RowCapPin` (Section 2):**
   Matches `IxVMCertChain.{ixvmGroupedClockBound, ixvmInlineFuseClockBound}` term-for-term
   (including the `8×` fused depth factor, `15 * u32D + 22`, `bindSlope + 1`, `bindSlack`, and
   `ptrSlope * romDepth + ptrSlack`), with `checkStaticHfuel55`, `checkStaticHfuelParametric`,
   `RowCapPin`, and proved discharge lemmas.
3. **Complete decided certified-build gate (`CertifiedChecksReport`, `evaluateCertifiedChecks`,
   Sections 3–4):**
   Evaluates every **decidable** hypothesis of `IxVMCertChain`'s unfused and fused headlines
   (`noConstFold`, all 4 `FirPassCompose.FirChain` stages, `bigCoreProgram`, `typedWorldFinalOk`,
   `rawTypedWorldOk`, `runTierEqOk`, `runSubOk`, `kernelPrimWorldOk`, `emptyBindingsOk`, `p4RootOk`,
   `skipNonProgOk`, `skipNonIxVMIOOk`, `checkInlineFuseDriverExcept`, `--params-entry` checks, and
   optional `checkFrontPureVerify`), with formal implication theorem
   `certifiedBuildChecks_implies_decidable_hyps`.
4. **Cutover & strict gates (`CertifiedCutoverReport`, `evaluateCertifiedCutoverChecks`,
   `strictOk`, Section 4b):**
   Adds `BigLoweredWorld`, entry/alias world, `PureVerify` wiring, bindings allowlist
   (`checkTypedLinkedBindingsAllowlist`), and `checkActivePtrEqCtorBounded` (discharging
   `BigPtrEqClockBudgetRelative` decidably via `certifiedCutoverChecks_strict_implies_hyps`).
5. **General (non-`--params-entry`) certified build gate (`GeneralCertifiedReport`,
   `evaluateGeneralCertifiedChecks`, Section 4c):**
   Discharges `GeneralCertifiedHyps` (`generalCertifiedChecks_implies_hyps` and
   `generalCertifiedChecks_withAllowlist_implies_hyps`) for arbitrary certified circuits.
6. **Scope note:**
   Passing `evaluateCertifiedChecks` discharges the decidable compiler/world hypotheses in
   `CertifiedDecidableHyps`; `evaluateCertifiedCutoverChecks.strictOk` additionally discharges
   `BigPtrEqClockBudgetRelative` and cutover wiring, while `checkStaticHfuelParametric` / `RowCapPin`
   discharge parametric `hfuel` bounds. Semantic and trace-time hypotheses (`WitnessIO.IxVMIOWorld`,
   `BigBoundSoundRelative` / `CertifiedBindings23Cert`, `U32WorldSpecBounded`, `CD3RootAgreement`,
   `Physical.Prepared.DepthCertified`, and `rows.length ≤ rowCap`) are discharged at the theorem /
   proof-consumption layer.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CertifiedBuild

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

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

/-! ## Section 1: Definitional-Parity Helpers & Decidable Sub-Checkers -/

section Helpers

/-- Boolean check for whether a symbol name is in the `"IxVMIO::"` module (definitionally
identical to `IxVMCertChain.isIxVMIOQName`). -/
def isIxVMIOQName (nm : String) : Bool :=
  nm.toList.take 8 == "IxVMIO::".toList

/-- Closed list of the 7 `VerifyParams` data IDs in a `ParamsDesc` (definitionally identical to
`IxVMCertChain.paramsDataIds`). -/
def paramsDataIds (desc : ParamsEntry.ParamsDesc) : List Nat :=
  [desc.bytes.dataId, desc.digest.dataId, desc.bytesPair.dataId,
   desc.bytesList.dataId, desc.tagsPair.dataId, desc.tagsList.dataId,
   desc.params.dataId]

/-- Decidable check that `dids` are untouched by `BigNatPlan` upgrades and match `bigFast`
(definitionally identical to `IxVMCertChain.dataIdsBigClean`). -/
def dataIdsBigClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (dids : List Nat) : Bool :=
  let feat := scanFeatures P
  let fast := bigFast P cert
  dids.all fun d =>
    match cert.data? d with
    | none => false
    | some D =>
      (fast.isPtrData d == dataIsPtr P cert feat d) &&
      D.ctors.zipIdx.all fun ((_, fl), ci) =>
        fl.zipIdx.all fun (sh, fi) =>
          !(plan.isBigDataField d ci fi) &&
          (fast.repOf sh == repOf P cert feat sh) &&
          (fast.dataFieldNeedsPtr d (fast.repOf sh) ==
            dataFieldNeedsPtr P cert feat d (repOf P cert feat sh)) &&
          match repOf P cert feat sh with
          | .data d' => dids.any (· == d')
          | _ => true

/-- Decidable check that the 7 `VerifyParams` wrapper types, all parameters of `root`, and
the return value of `root` stay at their base representations under `(cert, plan)`
(definitionally identical to `IxVMCertChain.paramsBigRepClean`). -/
def paramsBigRepClean (P : Program) (cert : ShapeCert) (plan : BigNatPlan)
    (desc : ParamsEntry.ParamsDesc) (root : FunId) : Bool :=
  let feat := scanFeatures P
  let fast := bigFast P cert
  dataIdsBigClean P cert plan (paramsDataIds desc) &&
  match P.fun? root with
  | none => false
  | some fd =>
    (fd.params.map Prod.fst).all (fun p =>
      !(plan.isBigVar root p) &&
      (fast.repOf ((cert.fn root).var p) == repOf P cert feat ((cert.fn root).var p))) &&
    !(plan.isBigRet root) &&
    (fast.repOf (cert.fn root).ret == repOf P cert feat (cert.fn root).ret)

/-- Decidable check for the `P4` / `FuelPlan` root obligations (`hfun`, `hsz`, `hplan`, `hexp0`). -/
def checkP4Root (P0 P4 : Program) (fuelPlan : FuelErase.FuelPlan) (rootIdx : Nat) : Bool :=
  match P0.exports[rootIdx]? with
  | none => false
  | some root =>
    (P4.fun? root).isSome &&
    decide (root < P4.size) &&
    (fuelPlan.get? root).isNone

theorem checkP4Root_sound {P0 P4 : Program} {fuelPlan : FuelErase.FuelPlan} {rootIdx : Nat}
    (h : checkP4Root P0 P4 fuelPlan rootIdx = true) :
    ∃ root fd,
      P0.exports[rootIdx]? = some root ∧
      root ∈ P0.exports ∧
      P4.fun? root = some fd ∧
      root < P4.size ∧
      fuelPlan.get? root = none := by
  unfold checkP4Root at h
  cases hex : P0.exports[rootIdx]? with
  | none => rw [hex] at h; cases h
  | some root =>
    rw [hex] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
      Option.isNone_iff_eq_none] at h
    obtain ⟨⟨⟨fd, hfun⟩, hsz⟩, hplan⟩ := h
    exact ⟨root, fd, rfl, List.mem_of_getElem? hex, hfun, hsz, hplan⟩

/-- Decidable membership check for `paramsEntryFn` and all 6 reader helpers (`hEntryMem`,
`hR1`–`hR6`) in `lpRun.program.functions`. -/
def checkParamsFnsMem (lpRun : TypedLower.LoweredProgram) (desc : ParamsEntry.ParamsDesc)
    (entryLocal : String) (root : FunId) : Bool :=
  LinkPasses.fnMemB (ParamsEntry.paramsEntryFn desc entryLocal (funName root))
    lpRun.program.functions &&
  LinkPasses.fnMemB (WitnessIO.streamToDataByteListFn desc.byteListDesc)
    lpRun.program.functions &&
  LinkPasses.fnMemB ParamsEntry.checkU32Fn lpRun.program.functions &&
  LinkPasses.fnMemB (ParamsEntry.readDigestFn desc) lpRun.program.functions &&
  LinkPasses.fnMemB (ParamsEntry.readKeyedBytesFn desc) lpRun.program.functions &&
  LinkPasses.fnMemB (ParamsEntry.readKeyedTagsFn desc) lpRun.program.functions &&
  LinkPasses.fnMemB (ParamsEntry.readParamsFn desc) lpRun.program.functions

theorem checkParamsFnsMem_sound {lpRun : TypedLower.LoweredProgram}
    {desc : ParamsEntry.ParamsDesc} {entryLocal : String} {root : FunId}
    (h : checkParamsFnsMem lpRun desc entryLocal root = true) :
    ParamsEntry.paramsEntryFn desc entryLocal (funName root) ∈ lpRun.program.functions ∧
    WitnessIO.streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions ∧
    ParamsEntry.checkU32Fn ∈ lpRun.program.functions ∧
    ParamsEntry.readDigestFn desc ∈ lpRun.program.functions ∧
    ParamsEntry.readKeyedBytesFn desc ∈ lpRun.program.functions ∧
    ParamsEntry.readKeyedTagsFn desc ∈ lpRun.program.functions ∧
    ParamsEntry.readParamsFn desc ∈ lpRun.program.functions := by
  simp only [checkParamsFnsMem, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hE, hR1⟩, hR2⟩, hR3⟩, hR4⟩, hR5⟩, hR6⟩ := h
  exact ⟨LinkPasses.mem_of_fnMemB hE, LinkPasses.mem_of_fnMemB hR1, LinkPasses.mem_of_fnMemB hR2,
    LinkPasses.mem_of_fnMemB hR3, LinkPasses.mem_of_fnMemB hR4, LinkPasses.mem_of_fnMemB hR5,
    LinkPasses.mem_of_fnMemB hR6⟩

/-- Decidable check that the 6 Stage-A stream `ParamsEntry` functions appear in `lpRun`. -/
def checkParamsStreamFnsMem (lpRun : TypedLower.LoweredProgram) (desc : ParamsEntry.ParamsDesc)
    (entryLocal : String) (root : FunId) : Bool :=
  LinkPasses.fnMemB (ParamsEntry.paramsEntryStreamFn desc entryLocal (funName root))
    lpRun.program.functions &&
  LinkPasses.fnMemB ParamsEntry.checkU32Fn lpRun.program.functions &&
  LinkPasses.fnMemB (ParamsEntry.readDigestFn desc) lpRun.program.functions &&
  LinkPasses.fnMemB (ParamsEntry.readKeyedBytesStreamFn desc) lpRun.program.functions &&
  LinkPasses.fnMemB (ParamsEntry.readKeyedTagsFn desc) lpRun.program.functions &&
  LinkPasses.fnMemB (ParamsEntry.readParamsStreamFn desc) lpRun.program.functions

theorem checkParamsStreamFnsMem_sound {lpRun : TypedLower.LoweredProgram}
    {desc : ParamsEntry.ParamsDesc} {entryLocal : String} {root : FunId}
    (h : checkParamsStreamFnsMem lpRun desc entryLocal root = true) :
    ParamsEntry.paramsEntryStreamFn desc entryLocal (funName root) ∈ lpRun.program.functions ∧
    ParamsEntry.checkU32Fn ∈ lpRun.program.functions ∧
    ParamsEntry.readDigestFn desc ∈ lpRun.program.functions ∧
    ParamsEntry.readKeyedBytesStreamFn desc ∈ lpRun.program.functions ∧
    ParamsEntry.readKeyedTagsFn desc ∈ lpRun.program.functions ∧
    ParamsEntry.readParamsStreamFn desc ∈ lpRun.program.functions := by
  simp only [checkParamsStreamFnsMem, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hE, hR2⟩, hR3⟩, hR4⟩, hR5⟩, hR6⟩ := h
  exact ⟨LinkPasses.mem_of_fnMemB hE, LinkPasses.mem_of_fnMemB hR2, LinkPasses.mem_of_fnMemB hR3,
    LinkPasses.mem_of_fnMemB hR4, LinkPasses.mem_of_fnMemB hR5, LinkPasses.mem_of_fnMemB hR6⟩

/-- Decidable Stage-A × Stage-B `ByteList → Bytes::Stream` certified bridge gate: computes witnesses
via `StreamElimStageB.computeStageABWitnesses` and verifies `checkParamsDescEnums`,
`checkRootStreamSig`, and `StreamElimStageB.checkStreamElimStageABBridge`. -/
def checkStreamElimStageAGate (s : Aiur.Generic.Source Driver.F) (skip : List String)
    (lpOrig lpRun : TypedLower.LoweredProgram) (desc : ParamsEntry.ParamsDesc)
    (boundFids : List FunId) (root : FunId) : Bool :=
  let boundNames := boundFids.map funName
  let w := StreamElimStageB.computeStageABWitnesses s lpOrig lpRun.program.functions
    desc.byteListDesc boundNames
  StreamElimBridge.checkParamsDescEnums lpOrig.program.enums desc &&
  StreamElimBridge.checkRootStreamSig lpOrig desc boundNames (funName root) &&
  StreamElimStageB.checkStreamElimStageABBridge s skip lpOrig lpRun.program.functions
    desc.byteListDesc boundNames w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2

theorem checkStreamElimStageAGate_sound {s : Aiur.Generic.Source Driver.F} {skip : List String}
    {lpOrig lpRun : TypedLower.LoweredProgram} {desc : ParamsEntry.ParamsDesc}
    {boundFids : List FunId} {root : FunId}
    (h : checkStreamElimStageAGate s skip lpOrig lpRun desc boundFids root = true) :
    let boundNames := boundFids.map funName
    let w := StreamElimStageB.computeStageABWitnesses s lpOrig lpRun.program.functions
      desc.byteListDesc boundNames
    StreamElimBridge.checkParamsDescEnums lpOrig.program.enums desc = true ∧
    StreamElimBridge.checkRootStreamSig lpOrig desc boundNames (funName root) = true ∧
    StreamElimStageB.checkStreamElimStageABBridge s skip lpOrig lpRun.program.functions
      desc.byteListDesc boundNames w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 = true := by
  unfold checkStreamElimStageAGate at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Diagnostic breakdown for `checkStreamElimStageAGate` failures in CLI output. -/
def diagnoseStreamElimStageAGate (s : Aiur.Generic.Source Driver.F) (skip : List String)
    (lpOrig lpRun : TypedLower.LoweredProgram) (desc : ParamsEntry.ParamsDesc)
    (boundFids : List FunId) (root : FunId) : List String :=
  Id.run do
    let boundNames := boundFids.map funName
    let d := desc.byteListDesc
    let fnsRun := lpRun.program.functions
    let (closed, extSet, subNames, cert, f13Spec?, stageBSpecs) :=
      StreamElimStageB.computeStageABWitnesses s lpOrig fnsRun d boundNames
    let mut out : List String :=
      [s!"stageAB: closed={closed.length}, extSet={extSet.length}, subNames={subNames.length}, cert={cert.length}, f13={f13Spec?.map (·.fnName)}, stageB={stageBSpecs.length} ({stageBSpecs.map (·.fnName)})"]
    if !StreamElimBridge.checkParamsDescEnums lpOrig.program.enums desc then
      out := out ++ ["checkParamsDescEnums=false"]
    if !StreamElimBridge.checkRootStreamSig lpOrig desc boundNames (funName root) then
      out := out ++ ["checkRootStreamSig=false"]
    if !CompressionIntrinsics.canElimByteList d lpOrig.program then
      out := out ++ ["canElimByteList=false"]
    if !StreamElimBridge.enumClosureNoD d lpOrig.program.enums closed then
      out := out ++ ["enumClosureNoD=false"]
    if !lpOrig.program.functions.all (fun f => boundNames.contains f.name || StreamElimBridge.exprHintsFieldOnly extSet f.body) then
      let bad := lpOrig.program.functions.filter fun f =>
        !(boundNames.contains f.name || StreamElimBridge.exprHintsFieldOnly extSet f.body)
      out := out ++ [s!"exprHintsFieldOnly=false ({bad.length}): {(bad.map (·.name)).take 10}"]
    if !extSet.all (fun nm => StreamElimBridge.retCertGuaranteesNoD cert nm) then
      let bad := extSet.filter fun nm => !StreamElimBridge.retCertGuaranteesNoD cert nm
      out := out ++ [s!"extRetCert=false ({bad.length}): {bad.take 10}"]
    if !StreamElimBridge.checkCombinedRetSafetyMap s fnsRun d cert then
      out := out ++ ["checkCombinedRetSafetyMap=false"]
    if !StreamElimStageB.checkProgSubClosedAB lpOrig fnsRun d boundNames f13Spec? stageBSpecs subNames then
      out := out ++ ["checkProgSubClosedAB=false"]
    if !StreamElimStageB.checkBoundNonSpecialStageAB lpOrig d closed boundNames subNames cert f13Spec? stageBSpecs then
      let bad := lpOrig.program.functions.filter fun f =>
        boundNames.contains f.name &&
        !(match f13Spec? with | some spec => f.name == spec.fnName | none => false) &&
        !(stageBSpecs.any (·.fnName == f.name)) &&
        !(StreamElimBridge.absTyNoDClosedList d closed
            (CompressionIntrinsics.absTyOfLowerList lpOrig.program.enums (f.params.map Prod.snd)) &&
          StreamElimBridge.absTyNoDClosed d closed
            (CompressionIntrinsics.absTyOfLower lpOrig.program.enums f.result) &&
          subNames.contains (Lower.qualified f.name) &&
          StreamElimBridge.retCertGuaranteesNoD cert (Lower.qualified f.name))
      out := out ++ [s!"checkBoundNonSpecialStageAB=false ({bad.length}): {(bad.map (·.name)).take 10}"]
    if let some spec := f13Spec? then
      if !StreamElimBridge.checkF13StageA lpOrig fnsRun d closed boundNames cert spec then
        out := out ++ [s!"checkF13StageA({spec.fnName})=false"]
    let badSB := stageBSpecs.filter fun sp =>
      !StreamElimStageB.checkStageBSpec lpOrig fnsRun d boundNames f13Spec? sp
    if !badSB.isEmpty then
      out := out ++ [s!"checkStageBSpec=false ({badSB.length}): {badSB.map (·.fnName)}"]
    if !StreamElimBridge.checkU8FromFieldMap s then
      out := out ++ ["checkU8FromFieldMap=false"]
    if skip.contains "UInt8::from_field" then
      out := out ++ ["skipContainsU8FromField=true"]
    if stageBSpecs.any (fun sp => sp.kind.needsBytesPrim) && !BytesPrimSpec.checkBytesPrimWorld s then
      out := out ++ ["checkBytesPrimWorld=false"]
    if stageBSpecs.any (fun sp => sp.kind.needsCodecPrim) && !CodecPrimSpec.checkCodecPrimWorld s then
      out := out ++ ["checkCodecPrimWorld=false"]
    if !stageBSpecs.isEmpty && !StreamElimStageB.checkSkipNoStageBLib skip then
      out := out ++ ["checkSkipNoStageBLib=false"]
    return out

/-- Source constructor CIds for the 7 data constructors forming `IxCCAiur.IxVM.VerifyParams`
(lightweight mirror of `Translate.PureVerifyCIds` without importing `Ix.Cert.*`). -/
structure FrontPureVerifyCIds where
  byteListNil  : IxCC.Src.CId
  byteListCons : IxCC.Src.CId
  digestMk     : IxCC.Src.CId
  listNil      : IxCC.Src.CId
  listCons     : IxCC.Src.CId
  prodMk       : IxCC.Src.CId
  paramsMk     : IxCC.Src.CId
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Check that fields `i, ..., i + n - 1` of source constructor `c` are kept at profile `[]`. -/
def frontAllKeptFrom (I : IxCC.Lam.Erase.Input) (c : IxCC.Src.CId) : Nat → Nat → Bool
  | _, 0 => true
  | i, n + 1 => I.kept c [] i && frontAllKeptFrom I c (i + 1) n

/-- Check one constructor's front-half (`Src → Lam → Anf → Fir`) structured layout. A constructor that
erases to a native array (the pinned `Array.mk` when the table lowers arrays) is refused. -/
def checkFrontCtorOk (front : IxCC.Recheck.FrontFir) (c : IxCC.Src.CId) (nf : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match I.decl? c with
  | some (.ctor _ _ ind _ _ nf' _) =>
    decide (nf' = nf) &&
    decide (I.unbox? ind [] = none) &&
    decide (I.hasArray = true → I.known.arrayMk ≠ some c) &&
    frontAllKeptFrom I c 0 nf &&
    match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c),
          IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
    | some infoA, some infoF => decide (infoA = infoF ∧ infoA.arity = nf)
    | _, _ => false
  | _ => false

/-- Check one constructor's alignment against `ParamsEntry.ctorInfoAt P4 idx`. Refuses the pinned
`Array.mk` when the table lowers arrays natively, as `checkFrontCtorOk` does. -/
def checkFrontCtorMatchesP4 (front : IxCC.Recheck.FrontFir) (P4 : Program)
    (c : IxCC.Src.CId) (idx nf : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match I.decl? c with
  | some (.ctor _ _ ind _ _ nf' _) =>
    decide (nf' = nf) &&
    decide (I.unbox? ind [] = none) &&
    decide (I.hasArray = true → I.known.arrayMk ≠ some c) &&
    frontAllKeptFrom I c 0 nf &&
    match IxCC.Fir.CtorInfo.ofKey front.anf.ctors (I.ctorKey c) with
    | some info => decide (info = ParamsEntry.ctorInfoAt P4 idx ∧ info.arity = nf)
    | none => false
  | _ => false

/-- Decidable front-half check matching `Translate.PureVerifyBridge`: checks `root_arity_9`,
`front_ctors_ok`, and (when `desc? = some desc`) `pureVerifyCtorsMatch` against `P4`. -/
def checkFrontPureVerify (front : IxCC.Recheck.FrontFir) (P4 : Program)
    (rootIdx : Nat) (srcRoot : IxCC.Src.CId)
    (cids : FrontPureVerifyCIds) (desc? : Option ParamsEntry.ParamsDesc := none) : Bool :=
  let arityOk := match front.src.roots[rootIdx]? with
    | some (_, c) => decide (c = srcRoot ∧ IxCC.Recheck.declaredParams front.src srcRoot = some 9)
    | none => false
  let frontCtorsOk :=
    checkFrontCtorOk front cids.byteListNil 0 &&
    checkFrontCtorOk front cids.byteListCons 2 &&
    checkFrontCtorOk front cids.digestMk 8 &&
    checkFrontCtorOk front cids.listNil 0 &&
    checkFrontCtorOk front cids.listCons 2 &&
    checkFrontCtorOk front cids.prodMk 2 &&
    checkFrontCtorOk front cids.paramsMk 7
  let p4CtorsOk := match desc? with
    | none => true
    | some desc =>
      checkFrontCtorMatchesP4 front P4 cids.byteListNil desc.bytes.idxNil 0 &&
      checkFrontCtorMatchesP4 front P4 cids.byteListCons desc.bytes.idxCons 2 &&
      checkFrontCtorMatchesP4 front P4 cids.digestMk desc.digest.idxMk 8 &&
      checkFrontCtorMatchesP4 front P4 cids.prodMk desc.bytesPair.idxMk 2 &&
      checkFrontCtorMatchesP4 front P4 cids.listNil desc.bytesList.idxNil 0 &&
      checkFrontCtorMatchesP4 front P4 cids.listCons desc.bytesList.idxCons 2 &&
      checkFrontCtorMatchesP4 front P4 cids.prodMk desc.tagsPair.idxMk 2 &&
      checkFrontCtorMatchesP4 front P4 cids.listNil desc.tagsList.idxNil 0 &&
      checkFrontCtorMatchesP4 front P4 cids.listCons desc.tagsList.idxCons 2 &&
      checkFrontCtorMatchesP4 front P4 cids.paramsMk desc.params.idxMk 7
  arityOk && frontCtorsOk && p4CtorsOk

/-- Decidable `S3-5` gate on a linked program `l`: accepts iff either no `ptrEq` wrappers
were emitted (`l.ptrEqWrapFns.isEmpty`) OR every candidate discovered on
`(l.firWork, l.lowered.cert)` passes `PtrEqReflect.checkReflEqProgramCtorBounded`. -/
def checkPtrEqCtorBounded (l : Driver.TypedLinked) : Bool :=
  l.ptrEqWrapFns.isEmpty ||
  PtrEqReflect.checkReflEqProgramCtorBounded l.firWork l.lowered.cert
    (PtrEqReflect.discoverPtrEqCands l.firWork l.lowered.cert)

/-- Soundness of `checkPtrEqCtorBounded`: either `l.ptrEqWrapFns = []` or
`PtrEqReflect.checkReflEqProgramCtorBounded` holds on `(l.firWork, l.lowered.cert)` (`S3-5`). -/
theorem checkPtrEqCtorBounded_sound {l : Driver.TypedLinked}
    (h : checkPtrEqCtorBounded l = true) :
    l.ptrEqWrapFns = [] ∨
    PtrEqReflect.checkReflEqProgramCtorBounded l.firWork l.lowered.cert
      (PtrEqReflect.discoverPtrEqCands l.firWork l.lowered.cert) = true := by
  unfold checkPtrEqCtorBounded at h
  rcases (Bool.or_eq_true _ _).mp h with hEmpty | hCtor
  · exact Or.inl (List.isEmpty_iff.mp hEmpty)
  · exact Or.inr hCtor

/-- Candidate list matching `BigNatWholeProof.activePtrEqWraps P cert sched plan` on both
the empty-plan (`TypedLower`) and non-empty-plan (`BigNatLower`) paths. -/
def activePtrEqCands (P : Program) (cert : ShapeCert)
    (sched : Schedule.CircuitSchedule) (plan : BigNatPlan) : List PtrEqReflect.PtrEqCand :=
  if plan.isEmpty then (PtrEqReflect.discoverPtrEqPlan P cert (scanFeatures P) sched).cands
  else PtrEqReflect.discoverPtrEqCands P cert

/-- Program-level decidable `S3-5` gate for `BigNatWholeProof.BigPtrEqClockBudgetRelative`:
accepts iff either `activePtrEqWraps P cert sched plan` is empty OR `activePtrEqCands` passes
`PtrEqReflect.checkReflEqProgramCtorBounded`. -/
def checkActivePtrEqCtorBounded (P : Program) (cert : ShapeCert)
    (sched : Schedule.CircuitSchedule) (plan : BigNatPlan) : Bool :=
  (BigNatWholeProof.activePtrEqWraps P cert sched plan).isEmpty ||
  PtrEqReflect.checkReflEqProgramCtorBounded P cert (activePtrEqCands P cert sched plan)

theorem checkActivePtrEqCtorBounded_sound {P : Program} {cert : ShapeCert}
    {sched : Schedule.CircuitSchedule} {plan : BigNatPlan}
    (h : checkActivePtrEqCtorBounded P cert sched plan = true) :
    BigNatWholeProof.activePtrEqWraps P cert sched plan = [] ∨
    PtrEqReflect.checkReflEqProgramCtorBounded P cert
      (activePtrEqCands P cert sched plan) = true := by
  unfold checkActivePtrEqCtorBounded at h
  rcases (Bool.or_eq_true _ _).mp h with hEmpty | hCtor
  · exact Or.inl (List.isEmpty_iff.mp hEmpty)
  · exact Or.inr hCtor

/-- Static `ptrSlope` paired with `checkActivePtrEqCtorBounded`: `0` when no wrappers are
active, otherwise `PtrEqReflect.ptrSlopeOf` on `activePtrEqCands`. -/
def activePtrEqSlope (P : Program) (cert : ShapeCert)
    (sched : Schedule.CircuitSchedule) (plan : BigNatPlan) : Nat :=
  if (BigNatWholeProof.activePtrEqWraps P cert sched plan).isEmpty then 0
  else PtrEqReflect.ptrSlopeOf P cert (activePtrEqCands P cert sched plan)

/-- Static `ptrSlack` paired with `checkActivePtrEqCtorBounded`: `0` when no wrappers are
active, otherwise `PtrEqReflect.ptrSlackOf` on `activePtrEqCands`. -/
def activePtrEqSlack (P : Program) (cert : ShapeCert)
    (sched : Schedule.CircuitSchedule) (plan : BigNatPlan) : Nat :=
  if (BigNatWholeProof.activePtrEqWraps P cert sched plan).isEmpty then 0
  else PtrEqReflect.ptrSlackOf P cert (activePtrEqCands P cert sched plan)

mutual

private theorem firValCtorDepth_eq_ctorDepth : ∀ v : IxCC.Fir.Val,
    BigNatWholeProof.firValCtorDepth v = PtrEqReflect.ctorDepth v
  | .erased => rfl
  | .lit _ => rfl
  | .ctor _ fs => by
    simp only [BigNatWholeProof.firValCtorDepth, PtrEqReflect.ctorDepth,
      firValCtorDepthList_eq_ctorDepthList fs]

private theorem firValCtorDepthList_eq_ctorDepthList : ∀ fs : List IxCC.Fir.Val,
    BigNatWholeProof.firValCtorDepthList fs = PtrEqReflect.ctorDepthList fs
  | [] => rfl
  | v :: vs => by
    simp only [BigNatWholeProof.firValCtorDepthList, PtrEqReflect.ctorDepthList,
      firValCtorDepth_eq_ctorDepth v, firValCtorDepthList_eq_ctorDepthList vs]

end

/-- **Soundness of `checkActivePtrEqCtorBounded` (`S3-5`)**: directly discharges
`BigNatWholeProof.BigPtrEqClockBudgetRelative` with the statically computable linear budget
`(activePtrEqSlope, activePtrEqSlack)` from `IxCC.Fir.Shape.Checked P cert` and the boolean gate. -/
theorem bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
    {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule} {plan : BigNatPlan}
    (hchk : IxCC.Fir.Shape.Checked P cert)
    (h : checkActivePtrEqCtorBounded P cert sched plan = true) :
    BigNatWholeProof.BigPtrEqClockBudgetRelative P cert sched plan
      (activePtrEqSlope P cert sched plan) (activePtrEqSlack P cert sched plan) := by
  cases hEmpty : (BigNatWholeProof.activePtrEqWraps P cert sched plan).isEmpty with
  | true =>
    simp only [activePtrEqSlope, activePtrEqSlack, hEmpty, ↓reduceIte]
    exact BigNatWholeProof.bigPtrEqClockBudgetRelative_of_wraps_nil (List.isEmpty_iff.mp hEmpty)
  | false =>
    simp only [activePtrEqSlope, activePtrEqSlack, hEmpty, Bool.false_eq_true, ↓reduceIte]
    have hrefl : PtrEqReflect.checkReflEqProgramCtorBounded P cert
        (activePtrEqCands P cert sched plan) = true := by
      unfold checkActivePtrEqCtorBounded at h
      rw [hEmpty, Bool.false_or] at h
      exact h
    intro w hw pfxVals v₁ v₂ hpfx hvs hkeq
    rw [firValCtorDepth_eq_ctorDepth]
    cases hPlanEmpty : plan.isEmpty with
    | true =>
      simp only [BigNatWholeProof.activePtrEqWraps, hPlanEmpty, ↓reduceIte] at hw
      simp only [activePtrEqCands, hPlanEmpty, ↓reduceIte] at hrefl ⊢
      have hPlanOk := PtrEqReflect.discoverPtrEqPlan_checked P cert (scanFeatures P) sched
      unfold PtrEqReflect.checkPtrEqPlan at hPlanOk
      simp only [Bool.and_eq_true] at hPlanOk
      have hwSpec := (List.all_eq_true.mp hPlanOk.2) w hw
      exact PtrEqReflect.evalCall_wrap_refl_of_checkWrapSpec_clocked hchk hrefl hwSpec hpfx hvs hkeq
    | false =>
      simp only [BigNatWholeProof.activePtrEqWraps, hPlanEmpty, Bool.false_eq_true, ↓reduceIte] at hw
      simp only [activePtrEqCands, hPlanEmpty, Bool.false_eq_true, ↓reduceIte] at hrefl ⊢
      unfold BigNatWholeProof.bigPtrEqWraps at hw
      exact PtrEqReflect.evalCall_wrap_refl_of_buildPtrEqWraps_clocked hchk hrefl hw hpfx hvs hkeq

/-- Decidable `S3-4` gate on a checked source program `src`: every Tier-2 guess entry in
`src.table.guess` carries a completeness theorem (`g.comp?.isSome = true`). -/
def checkGuessesComplete (src : IxCC.Src.Program) : Bool :=
  src.table.guess.toList.all fun (_, g) => g.comp?.isSome

/-- Soundness of `checkGuessesComplete` (`S3-4`). -/
theorem checkGuessesComplete_sound {src : IxCC.Src.Program}
    (h : checkGuessesComplete src = true) :
    ∀ c g, src.table.guessOf c = some g → g.comp?.isSome = true := by
  intro c g hg
  exact List.all_eq_true.mp h (c, g) (IxCC.Src.Table.natMap_mem_toList_of_get? hg)

/-- Decidable `S3-4` gate on resolved guess lowering specifications (wrapping
`GuessLower.allGuessesComplete`). -/
def checkResolvedGuessesComplete (specs : List GuessLower.ResolvedGuess) : Bool :=
  GuessLower.allGuessesComplete specs

/-- Soundness of `checkResolvedGuessesComplete` (`S3-4`). -/
theorem checkResolvedGuessesComplete_sound {specs : List GuessLower.ResolvedGuess}
    (h : checkResolvedGuessesComplete specs = true) :
    ∀ g ∈ specs, g.compCId?.isSome = true :=
  (GuessLower.allGuessesComplete_iff specs).mp h

/-- Decidable certified-build gate checking the exact preconditions of
`InlineFuseDriverBridge.u32WorldSpecBounded_of_check` (`S4-05` + `S4-07`):
`checkTypedTier s .u32`, `checkU32ExtraTables s`, `checkU32LibTyped s`, and
`checkU32ProgHelpers s`. -/
def checkU32WorldSpecBoundedOk {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) : Bool :=
  InlineFuseDriverBridge.checkU32WorldSpec s

/-- Decidable gate checking the exact preconditions of
`InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorld_of_check` (`S4-05` + `S4-07`)
for constructing `U32WorldSpecBounded (unfusedWorld s.world fns) u32SpecDepth`. -/
def checkU32WorldSpecUnfusedOk {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) (fns : List Fn) : Bool :=
  checkTypedTier s .u32 &&
  InlineFuseDriverBridge.checkU32ExtraTables s &&
  InlineFuseDriverBridge.checkU32LibTyped s &&
  checkLibNoProgCalls s &&
  decide (fns.map (·.name)).Nodup &&
  InlineFuseDriverBridge.checkU32HelpersInFns fns

/-- Decidable gate checking the exact preconditions of
`InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorldExcept_of_check` (`S4-05` + `S4-07`)
for constructing `U32WorldSpecBounded (unfusedWorldExcept skip s.world fns) u32SpecDepth`. -/
def checkU32WorldSpecUnfusedExceptOk {F : Type} [Field F] [DecidableEq F]
    (skip : List String) (s : Generic.Source F) (fns : List Fn) : Bool :=
  skip.all (fun nm => !InlineFuseDriverBridge.isU32LibQName nm) &&
  checkTypedTier s .u32 &&
  InlineFuseDriverBridge.checkU32ExtraTables s &&
  InlineFuseDriverBridge.checkU32LibTyped s &&
  checkLibNoProgCallsExcept skip s &&
  decide (fns.map (·.name)).Nodup &&
  InlineFuseDriverBridge.checkU32HelpersInFns fns

/-- Decidable certified-build flag guard (`S4-07`): refuses all four legacy uncertified pass flags
(`fieldLower`, `partialEval`, `enableGuesses`, `constFold`). Retained verbatim for
`CertifiedBuildBridges.checkNoUncertifiedPasses_sound`; for builds allowing certified `--const-fold`
(verified by `ConstFoldProof.checkConstFold`), use `checkNoUncertifiedPassesOpt`. -/
def checkNoUncertifiedPasses (fieldLower partialEval enableGuesses constFold : Bool) : Bool :=
  !fieldLower && !partialEval && !enableGuesses && !constFold

/-- Decidable certified-build flag guard allowing certified `--const-fold` (checked by
`ConstFoldProof.checkConstFold`) while refusing uncertified `fieldLower`, `partialEval`,
and `enableGuesses`. -/
def checkNoUncertifiedPassesOpt (fieldLower partialEval enableGuesses : Bool) : Bool :=
  !fieldLower && !partialEval && !enableGuesses

end Helpers

/-! ## Section 2: Exact `hfuel` Clock Bounds & Static `2^55` Discharge -/

section HfuelBounds

/-- Exact arithmetic formula of `IxVMCertChain.ixvmGroupedClockBound` (non-fused build):
`(bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth) +
  max bindSlack (ptrSlope * romDepth + ptrSlack)`. -/
def groupedClockBoundVal (inlinedFnCount maxExpandDepth numRows
    bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat) : Nat :=
  (bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth) +
    Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)

/-- Exact arithmetic formula of `IxVMCertChain.ixvmInlineFuseClockBound` (fused build,
including the `8×` `inlineFuseDepthBound` factor and `15 * u32D + 22` overhead):
`(bindSlope + 1) * inlineFuseDepthBound u32D ((numRows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth) +
  max bindSlack (ptrSlope * romDepth + ptrSlack)`. -/
def inlineFuseClockBoundVal (inlinedFnCount maxExpandDepth u32D numRows
    bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat) : Nat :=
  (bindSlope + 1) *
      inlineFuseDepthBound u32D ((numRows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth) +
    Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)

/-- Exact maximum trace row count satisfying `groupedClockBoundVal ≤ minFuel`. -/
def maxRowsForGroupedHfuel (minFuel inlinedFnCount maxExpandDepth : Nat)
    (bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat := 0) : Nat :=
  let slope := (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
  let slack := (bindSlope + 1) * maxExpandDepth + Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
  if (slope == 0) || decide (minFuel < slack) then 0
  else (minFuel - slack) / slope

/-- Exact maximum trace row count satisfying `inlineFuseClockBoundVal ≤ minFuel`
(accounts for the `8×` fused factor, `15 * u32D + 22`, `bindSlope + 1`, `bindSlack`, and
`ptrSlope * romDepth + ptrSlack`). -/
def maxRowsForInlineFuseHfuel (minFuel inlinedFnCount maxExpandDepth u32D : Nat)
    (bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat := 0) : Nat :=
  let slope := 8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
  let slack := (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
    Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
  if (slope == 0) || decide (minFuel < slack) then 0
  else (minFuel - slack) / slope

/-- Decidable check of the exact static hypotheses of
`IxVMCertChain.ixvmGroupedClockBound_le_two_pow_55` (when `inlineFuse = false`) and
`IxVMCertChain.ixvmInlineFuseClockBound_le_two_pow_55` (when `inlineFuse = true`).
Retained for backwards compatibility; for circuits with `bindSlope ≥ 1` (e.g. `blake3.hash*`
forcing `bindSlope ≥ 63` where `slope > 2^15`), use `checkStaticHfuelParametric`. -/
def checkStaticHfuel55 (inlineFuse : Bool) (minFuel inlinedFnCount maxExpandDepth : Nat)
    (u32D bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat := 0) : Bool :=
  let slope :=
    if inlineFuse then 8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
    else (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
  let slack :=
    if inlineFuse then
      (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
    else
      (bindSlope + 1) * maxExpandDepth +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
  decide (2 ^ 55 ≤ minFuel) && decide (slope ≤ 2 ^ 15) && decide (slack ≤ 2 ^ 54)

/-- Parametric static `hfuel` checker (`S5-11`), matching
`IxVMCertChain.ixvmGroupedClockBound_le_of_rowCap` (when `inlineFuse = false`) and
`IxVMCertChain.ixvmInlineFuseClockBound_le_of_rowCap` (when `inlineFuse = true`) with NO
hardcoded `2^15` slope cap.

Checks the exact linear arithmetic inequality `rowCap * slope + slack ≤ minFuel` directly so
circuits with large precompile slopes (e.g. `blake3.hash*` with `bindSlope = 63` on
`IxVM::verify`) pass cleanly by adjusting `rowCap` (e.g. `2^30`) or raising `minFuel`. -/
def checkStaticHfuelParametric (inlineFuse : Bool)
    (rowCap minFuel inlinedFnCount maxExpandDepth
     bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat)
    (u32D : Nat := 0) (constFold : Bool := false) : Bool :=
  let slope :=
    if inlineFuse then 8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
    else (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)
  let slack :=
    (if inlineFuse then
      (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)
    else
      (bindSlope + 1) * maxExpandDepth +
        Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) +
    ConstFoldProof.constFoldFuelSlack constFold
  decide (rowCap * slope + slack ≤ minFuel)

theorem groupedClockBoundVal_le_of_le_maxRows
    {minFuel inlinedFnCount maxExpandDepth numRows bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hSlopePos : 0 < (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1))
    (hSlackLe : (bindSlope + 1) * maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romDepth + ptrSlack) ≤ minFuel)
    (hRows : numRows ≤ maxRowsForGroupedHfuel minFuel inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth) :
    groupedClockBoundVal inlinedFnCount maxExpandDepth numRows
      bindSlope bindSlack ptrSlope ptrSlack romDepth ≤ minFuel := by
  unfold maxRowsForGroupedHfuel at hRows
  have h1 : ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1) == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt hSlopePos)
  have h2 : decide (minFuel < (bindSlope + 1) * maxExpandDepth +
      Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) = false :=
    decide_eq_false (Nat.not_lt.mpr hSlackLe)
  simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hRows
  unfold groupedClockBoundVal
  rw [Nat.mul_add]
  have hlinEq :
      (bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1)) =
        numRows * ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) := by
    rw [← Nat.mul_assoc (bindSlope + 1), ← Nat.mul_assoc (bindSlope + 1),
      Nat.mul_comm (bindSlope + 1) numRows, Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hmul :
      numRows * ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) ≤
        minFuel - ((bindSlope + 1) * maxExpandDepth +
          Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) := by
    calc numRows * ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1))
        ≤ ((minFuel - ((bindSlope + 1) * maxExpandDepth +
            Nat.max bindSlack (ptrSlope * romDepth + ptrSlack))) /
            ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1))) *
          ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) :=
          Nat.mul_le_mul_right _ hRows
      _ ≤ minFuel - ((bindSlope + 1) * maxExpandDepth +
            Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) :=
          Nat.div_mul_le_self _ _
  rw [hlinEq]
  omega

theorem inlineFuseClockBoundVal_le_of_le_maxRows
    {minFuel inlinedFnCount maxExpandDepth u32D numRows bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hSlopePos : 0 < 8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1))
    (hSlackLe : (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romDepth + ptrSlack) ≤ minFuel)
    (hRows : numRows ≤ maxRowsForInlineFuseHfuel minFuel inlinedFnCount maxExpandDepth u32D
      bindSlope bindSlack ptrSlope ptrSlack romDepth) :
    inlineFuseClockBoundVal inlinedFnCount maxExpandDepth u32D numRows
      bindSlope bindSlack ptrSlope ptrSlack romDepth ≤ minFuel := by
  unfold maxRowsForInlineFuseHfuel at hRows
  have h1 : (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1) == 0) = false :=
    beq_false_of_ne (Nat.ne_of_gt hSlopePos)
  have h2 : decide (minFuel < (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
      Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) = false :=
    decide_eq_false (Nat.not_lt.mpr hSlackLe)
  simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hRows
  unfold inlineFuseClockBoundVal inlineFuseDepthBound
  have hexp :
      (bindSlope + 1) *
          (8 * ((numRows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth) + 15 * u32D + 22) =
        numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) +
        (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) := by
    rw [Nat.mul_add 8, Nat.add_assoc, Nat.add_assoc, Nat.mul_add]
    congr 1
    rw [← Nat.mul_assoc (bindSlope + 1) 8, Nat.mul_comm (bindSlope + 1) 8,
      ← Nat.mul_assoc (8 * (bindSlope + 1)), ← Nat.mul_assoc (8 * (bindSlope + 1)),
      Nat.mul_comm (8 * (bindSlope + 1)) numRows,
      Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hmul :
      numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) ≤
        minFuel - ((bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
          Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) := by
    calc numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1))
        ≤ ((minFuel - ((bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
            Nat.max bindSlack (ptrSlope * romDepth + ptrSlack))) /
            (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1))) *
          (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) :=
          Nat.mul_le_mul_right _ hRows
      _ ≤ minFuel - ((bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) +
            Nat.max bindSlack (ptrSlope * romDepth + ptrSlack)) :=
          Nat.div_mul_le_self _ _
  rw [hexp]
  omega

theorem checkStaticHfuel55_grouped_sound
    {minFuel inlinedFnCount maxExpandDepth u32D numRows bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hchk : checkStaticHfuel55 false minFuel inlinedFnCount maxExpandDepth
      u32D bindSlope bindSlack ptrSlope ptrSlack romDepth = true)
    (hrows : numRows ≤ 2 ^ 39) :
    groupedClockBoundVal inlinedFnCount maxExpandDepth numRows
      bindSlope bindSlack ptrSlope ptrSlack romDepth ≤ minFuel := by
  simp only [checkStaticHfuel55, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] at hchk
  obtain ⟨⟨hminFuel, hSlopeCap⟩, hSlackCap⟩ := hchk
  unfold groupedClockBoundVal
  rw [Nat.mul_add]
  have hlinEq :
      (bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1)) =
        numRows * ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) := by
    rw [← Nat.mul_assoc (bindSlope + 1), ← Nat.mul_assoc (bindSlope + 1),
      Nat.mul_comm (bindSlope + 1) numRows, Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hlinLe :
      (bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1)) ≤ 2 ^ 39 * 2 ^ 15 := by
    rw [hlinEq]
    exact Nat.mul_le_mul hrows hSlopeCap
  omega

theorem checkStaticHfuel55_inlineFuse_sound
    {minFuel inlinedFnCount maxExpandDepth u32D numRows bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hchk : checkStaticHfuel55 true minFuel inlinedFnCount maxExpandDepth
      u32D bindSlope bindSlack ptrSlope ptrSlack romDepth = true)
    (hrows : numRows ≤ 2 ^ 39) :
    inlineFuseClockBoundVal inlinedFnCount maxExpandDepth u32D numRows
      bindSlope bindSlack ptrSlope ptrSlack romDepth ≤ minFuel := by
  simp only [checkStaticHfuel55, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨hminFuel, hSlopeCap⟩, hSlackCap⟩ := hchk
  unfold inlineFuseClockBoundVal inlineFuseDepthBound
  have hexp :
      (bindSlope + 1) *
          (8 * ((numRows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth) + 15 * u32D + 22) =
        numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) +
        (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) := by
    rw [Nat.mul_add 8, Nat.add_assoc, Nat.add_assoc, Nat.mul_add]
    congr 1
    rw [← Nat.mul_assoc (bindSlope + 1) 8, Nat.mul_comm (bindSlope + 1) 8,
      ← Nat.mul_assoc (8 * (bindSlope + 1)), ← Nat.mul_assoc (8 * (bindSlope + 1)),
      Nat.mul_comm (8 * (bindSlope + 1)) numRows,
      Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hlinLe :
      numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) ≤ 2 ^ 39 * 2 ^ 15 :=
    Nat.mul_le_mul hrows hSlopeCap
  rw [hexp]
  omega

/-- Soundness of `checkStaticHfuelParametric` for the unfused grouped clock bound (`S5-11`):
for any trace with `numRows ≤ rowCap`, discharges `groupedClockBoundVal ... ≤ minFuel`
(definitionally identical to `IxVMCertChain.ixvmGroupedClockBound ... ≤ minFuel`). -/
theorem checkStaticHfuelParametric_grouped_sound
    {rowCap minFuel inlinedFnCount maxExpandDepth u32D numRows
     bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hchk : checkStaticHfuelParametric false rowCap minFuel inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D = true)
    (hrows : numRows ≤ rowCap) :
    groupedClockBoundVal inlinedFnCount maxExpandDepth numRows
      bindSlope bindSlack ptrSlope ptrSlack romDepth ≤ minFuel := by
  simp only [checkStaticHfuelParametric, ConstFoldProof.constFoldFuelSlack, Nat.add_zero,
    Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  unfold groupedClockBoundVal
  rw [Nat.mul_add]
  have hlinEq :
      (bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1)) =
        numRows * ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) := by
    rw [← Nat.mul_assoc (bindSlope + 1), ← Nat.mul_assoc (bindSlope + 1),
      Nat.mul_comm (bindSlope + 1) numRows, Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hlinLe :
      (bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1)) ≤
        rowCap * ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) := by
    rw [hlinEq]
    exact Nat.mul_le_mul_right _ hrows
  omega

/-- Soundness of `checkStaticHfuelParametric` for the unfused grouped clock bound with
optional certified `--const-fold` fuel slack (`+1024` when `constFold = true`, `0` when `false`). -/
theorem checkStaticHfuelParametric_grouped_sound_constFold
    {constFold : Bool} {rowCap minFuel inlinedFnCount maxExpandDepth u32D numRows
     bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hchk : checkStaticHfuelParametric false rowCap minFuel inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D constFold = true)
    (hrows : numRows ≤ rowCap) :
    groupedClockBoundVal inlinedFnCount maxExpandDepth numRows
      bindSlope bindSlack ptrSlope ptrSlack romDepth +
      ConstFoldProof.constFoldFuelSlack constFold ≤ minFuel := by
  simp only [checkStaticHfuelParametric, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true_eq] at hchk
  unfold groupedClockBoundVal
  rw [Nat.mul_add]
  have hlinEq :
      (bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1)) =
        numRows * ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) := by
    rw [← Nat.mul_assoc (bindSlope + 1), ← Nat.mul_assoc (bindSlope + 1),
      Nat.mul_comm (bindSlope + 1) numRows, Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hlinLe :
      (bindSlope + 1) * ((numRows * inlinedFnCount) * (maxExpandDepth + 1)) ≤
        rowCap * ((bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) := by
    rw [hlinEq]
    exact Nat.mul_le_mul_right _ hrows
  omega

/-- Soundness of `checkStaticHfuelParametric` for the `InlineFuse` clock bound (`S5-11`):
for any trace with `numRows ≤ rowCap`, discharges `inlineFuseClockBoundVal ... ≤ minFuel`
(definitionally identical to `IxVMCertChain.ixvmInlineFuseClockBound ... ≤ minFuel`). -/
theorem checkStaticHfuelParametric_inlineFuse_sound
    {rowCap minFuel inlinedFnCount maxExpandDepth u32D numRows
     bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hchk : checkStaticHfuelParametric true rowCap minFuel inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D = true)
    (hrows : numRows ≤ rowCap) :
    inlineFuseClockBoundVal inlinedFnCount maxExpandDepth u32D numRows
      bindSlope bindSlack ptrSlope ptrSlack romDepth ≤ minFuel := by
  simp only [checkStaticHfuelParametric, ConstFoldProof.constFoldFuelSlack, Nat.add_zero,
    ↓reduceIte, decide_eq_true_eq] at hchk
  unfold inlineFuseClockBoundVal inlineFuseDepthBound
  have hexp :
      (bindSlope + 1) *
          (8 * ((numRows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth) + 15 * u32D + 22) =
        numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) +
        (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) := by
    rw [Nat.mul_add 8, Nat.add_assoc, Nat.add_assoc, Nat.mul_add]
    congr 1
    rw [← Nat.mul_assoc (bindSlope + 1) 8, Nat.mul_comm (bindSlope + 1) 8,
      ← Nat.mul_assoc (8 * (bindSlope + 1)), ← Nat.mul_assoc (8 * (bindSlope + 1)),
      Nat.mul_comm (8 * (bindSlope + 1)) numRows,
      Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hlinLe :
      numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) ≤
        rowCap * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) :=
    Nat.mul_le_mul_right _ hrows
  rw [hexp]
  omega

/-- Soundness of `checkStaticHfuelParametric` for the `InlineFuse` clock bound with
optional certified `--const-fold` fuel slack (`+1024` when `constFold = true`, `0` when `false`). -/
theorem checkStaticHfuelParametric_inlineFuse_sound_constFold
    {constFold : Bool} {rowCap minFuel inlinedFnCount maxExpandDepth u32D numRows
     bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (hchk : checkStaticHfuelParametric true rowCap minFuel inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D constFold = true)
    (hrows : numRows ≤ rowCap) :
    inlineFuseClockBoundVal inlinedFnCount maxExpandDepth u32D numRows
      bindSlope bindSlack ptrSlope ptrSlack romDepth +
      ConstFoldProof.constFoldFuelSlack constFold ≤ minFuel := by
  simp only [checkStaticHfuelParametric, ↓reduceIte, decide_eq_true_eq] at hchk
  unfold inlineFuseClockBoundVal inlineFuseDepthBound
  have hexp :
      (bindSlope + 1) *
          (8 * ((numRows * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth) + 15 * u32D + 22) =
        numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) +
        (bindSlope + 1) * (8 * maxExpandDepth + 15 * u32D + 22) := by
    rw [Nat.mul_add 8, Nat.add_assoc, Nat.add_assoc, Nat.mul_add]
    congr 1
    rw [← Nat.mul_assoc (bindSlope + 1) 8, Nat.mul_comm (bindSlope + 1) 8,
      ← Nat.mul_assoc (8 * (bindSlope + 1)), ← Nat.mul_assoc (8 * (bindSlope + 1)),
      Nat.mul_comm (8 * (bindSlope + 1)) numRows,
      Nat.mul_assoc numRows, Nat.mul_assoc numRows]
  have hlinLe :
      numRows * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) ≤
        rowCap * (8 * (bindSlope + 1) * inlinedFnCount * (maxExpandDepth + 1)) :=
    Nat.mul_le_mul_right _ hrows
  rw [hexp]
  omega

/-- Monotonicity of `checkStaticHfuelParametric` in `constFold`: passing with `constFold`
implies passing with `constFold = false` (purely constructive, `[propext]` only). -/
theorem checkStaticHfuelParametric_weaken_constFold
    {inlineFuse constFold : Bool} {rowCap minFuel inlinedFnCount maxExpandDepth
     bindSlope bindSlack ptrSlope ptrSlack romDepth u32D : Nat}
    (h : checkStaticHfuelParametric inlineFuse rowCap minFuel inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D constFold = true) :
    checkStaticHfuelParametric inlineFuse rowCap minFuel inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D false = true := by
  unfold checkStaticHfuelParametric at h ⊢
  dsimp only [ConstFoldProof.constFoldFuelSlack] at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.zero_le _) _) _) h

/-- Legacy `checkStaticHfuel55` strictly implies `checkStaticHfuelParametric` at `rowCap = 2^39`. -/
theorem checkStaticHfuel55_implies_parametric
    {inlineFuse : Bool} {minFuel inlinedFnCount maxExpandDepth u32D
     bindSlope bindSlack ptrSlope ptrSlack romDepth : Nat}
    (h : checkStaticHfuel55 inlineFuse minFuel inlinedFnCount maxExpandDepth
      u32D bindSlope bindSlack ptrSlope ptrSlack romDepth = true) :
    checkStaticHfuelParametric inlineFuse (2 ^ 39) minFuel inlinedFnCount maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D = true := by
  unfold checkStaticHfuel55 at h
  unfold checkStaticHfuelParametric
  simp only [Bool.and_eq_true, decide_eq_true_eq, ConstFoldProof.constFoldFuelSlack,
    Nat.add_zero] at h ⊢
  obtain ⟨⟨hminFuel, hSlopeCap⟩, hSlackCap⟩ := h
  have hmul := Nat.mul_le_mul_left (2 ^ 39) hSlopeCap
  exact decide_eq_true (Nat.le_trans (Nat.add_le_add hmul hSlackCap) (by omega))

/-- Concrete `S5-11` non-vacuity witness: on `IxVM::verify` (`inlinedFnCount = 3394`,
`maxExpandDepth = 5`) with `blake3.hash*` slope `bindSlope = 63` (where `checkStaticHfuel55`
fails because `64 * 3394 * 6 = 1303296 > 2^15`), `checkStaticHfuelParametric` succeeds cleanly
at `rowCap = 2^30, minFuel = 2^55`, at `rowCap = 2^39, minFuel = 2^61`, and in `InlineFuse` mode
at `rowCap = 2^27, minFuel = 2^55, u32D = 16`. -/
theorem checkStaticHfuelParametric_ixvm_blake3_ok :
    checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 63 256 0 0 0 = true ∧
    checkStaticHfuelParametric false (2 ^ 39) (2 ^ 61) 3394 5 63 256 0 0 0 = true ∧
    checkStaticHfuelParametric true (2 ^ 27) (2 ^ 55) 3394 5 63 256 0 0 0 16 = true := by
  decide

/-! ### Pinned Parametric `rowCap` Verification Record & Soundness Theorems -/

/-- Goldilocks depth-acyclicity ceiling at `cfg.bits = 24`: `2^39` logical trace rows
(`2^39 * 2^24 = 2^63 < 2^64 - 2^32 + 1`, matching `Aiur.Optimized.Depth.goldilocks_bound`). -/
def goldilocksMaxRowCap : Nat := 2 ^ 39

/-- Goldilocks `natLimit` depth ceiling (`2^56`), matching `CertifiedBindings23.natLimit` and
`IxVMCert.checkStaticHfuelParametric_ptrZero_implies_bounds` (`hDepthCap`). -/
def groupedCallDepthLimit : Nat := 2 ^ 56

/-- Exact grouped call-depth bound `(rowCap * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth`,
matching `IxVMCert.groupedCallDepth` and `IxVMCertChain.ixvmGroupedClockBound`. -/
def groupedCallDepthVal (rowCap inlinedFnCount maxExpandDepth : Nat) : Nat :=
  (rowCap * inlinedFnCount) * (maxExpandDepth + 1) + maxExpandDepth

/-- Decidable `S8-04` depth-cap check (`natLimit = 2^56`):
- When `inlineFuse = false` (default): `groupedCallDepthVal rowCap inlinedFnCount maxExpandDepth + 1 ≤ 2^56`;
- When `inlineFuse = true`: requires `InlineFuseDriverBridge.u32SpecDepth ≤ u32D` (`16 ≤ u32D`) and
  `inlineFuseDepthBound u32D (groupedCallDepthVal rowCap inlinedFnCount maxExpandDepth) + 1 ≤ 2^56`
  (accounting for the `8×` `InlineFuse` depth amplification `8 * d + 15 * u32D + 22`).
Required alongside `checkStaticHfuelParametric` across all certified gates so `hMaxDepth`
(`CertifiedBindings23`) and `hDepthCap` (`IxVMCert` / `CompiledVerifyBridge`) hold without
relying on an unchecked `fuelEraseMin < (bindSlope + 1) * 2^56` assumption. -/
def checkGroupedCallDepthCap (rowCap inlinedFnCount maxExpandDepth : Nat)
    (inlineFuse : Bool := false) (u32D : Nat := 0) : Bool :=
  match inlineFuse with
  | false =>
    decide (groupedCallDepthVal rowCap inlinedFnCount maxExpandDepth + 1 ≤ groupedCallDepthLimit)
  | true =>
    decide (InlineFuseDriverBridge.u32SpecDepth ≤ u32D) &&
    decide (inlineFuseDepthBound u32D
        (groupedCallDepthVal rowCap inlinedFnCount maxExpandDepth) + 1 ≤
      groupedCallDepthLimit)

/-- Consistency check for optional `rom_depth_per_row` against `rowCap`, `ptrSlope`, and `romDepth`:
- `none`: accepted (older pins without `rom_depth_per_row`);
- `some rdpr`: when `ptrSlope == 0`, requires `romDepth = 0 ∧ rdpr = 0`;
  when `ptrSlope > 0`, requires `romDepth = rowCap * rdpr`. -/
def checkRomDepthPerRow (rowCap ptrSlope romDepth : Nat)
    (romDepthPerRow? : Option Nat := none) : Bool :=
  match romDepthPerRow? with
  | none => true
  | some rdpr =>
    if ptrSlope == 0 then decide (romDepth = 0 ∧ rdpr = 0)
    else decide (romDepth = rowCap * rdpr)

/-- Certified artifact row-cap pin parsed from `<artifact>.ixa.pin.json` (`S8-04`).
Pins the exact `rowCap`, `fuelEraseMin`, `inlinedFnCount`, `maxExpandDepth`, `inlineFuse`,
`bindSlope`, `bindSlack`, `ptrSlope`, `ptrSlack`, `romDepth`, `u32D`, `constFold`, and
optional `romDepthPerRow?` checked at certified compile time so every downstream loader
and STARK verifier enforces the exact same `rowCap` as `checkStaticHfuelParametric`. -/
structure RowCapPin where
  rowCap : Nat
  fuelEraseMin : Nat
  inlinedFnCount : Nat
  maxExpandDepth : Nat
  inlineFuse : Bool
  bindSlope : Nat := 0
  bindSlack : Nat := 0
  ptrSlope : Nat := 0
  ptrSlack : Nat := 0
  romDepth : Nat := 0
  u32D : Nat := 0
  certifiedBuild : Bool := true
  certifiedArtifact : Bool := true
  staticHfuelOk : Bool := true
  constFold : Bool := false
  romDepthPerRow? : Option Nat := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse a certified `RowCapPin` from `<artifact>.ixa.pin.json` (`format = "ixcc-aiur-pin/1"`).
Fails closed if any required certified row-cap, `const_fold`, or `S8-04` clock field is missing,
null, or malformed, or if optional `rom_depth_per_row` is malformed or inconsistent with
`(row_cap, ptr_slope, rom_depth)`. -/
def RowCapPin.fromPinJson (j : Lean.Json) : Except String RowCapPin := do
  let fmt ← (j.getObjValAs? String "format").mapError fun _ =>
    "row-cap pin: missing string 'format'"
  unless fmt == "ixcc-aiur-pin/1" do
    throw s!"row-cap pin: unsupported format '{fmt}' (expected 'ixcc-aiur-pin/1')"
  let certifiedBuild ← (j.getObjValAs? Bool "certified_build").mapError fun _ =>
    "row-cap pin: missing boolean 'certified_build'"
  let certifiedArtifact ← (j.getObjValAs? Bool "certified_artifact").mapError fun _ =>
    "row-cap pin: missing boolean 'certified_artifact'"
  let inlineFuse ← (j.getObjValAs? Bool "inline_fuse").mapError fun _ =>
    "row-cap pin: missing boolean 'inline_fuse'"
  let fuelEraseMin ← (j.getObjValAs? Nat "fuel_erase_min").mapError fun _ =>
    "row-cap pin: missing natural 'fuel_erase_min'"
  let inlinedFnCount ← (j.getObjValAs? Nat "inlined_fn_count").mapError fun _ =>
    "row-cap pin: missing natural 'inlined_fn_count'"
  let maxExpandDepth ← (j.getObjValAs? Nat "max_expand_depth").mapError fun _ =>
    "row-cap pin: missing natural 'max_expand_depth'"
  let rowCap ← (j.getObjValAs? Nat "row_cap").mapError fun _ =>
    "row-cap pin: missing natural 'row_cap'"
  let staticHfuelOk ← (j.getObjValAs? Bool "static_hfuel_ok").mapError fun _ =>
    "row-cap pin: missing boolean 'static_hfuel_ok'"
  let bindSlope ← (j.getObjValAs? Nat "bind_slope").mapError fun _ =>
    "row-cap pin: missing natural 'bind_slope'"
  let bindSlack ← (j.getObjValAs? Nat "bind_slack").mapError fun _ =>
    "row-cap pin: missing natural 'bind_slack'"
  let ptrSlope ← (j.getObjValAs? Nat "ptr_slope").mapError fun _ =>
    "row-cap pin: missing natural 'ptr_slope'"
  let ptrSlack ← (j.getObjValAs? Nat "ptr_slack").mapError fun _ =>
    "row-cap pin: missing natural 'ptr_slack'"
  let romDepth ← (j.getObjValAs? Nat "rom_depth").mapError fun _ =>
    "row-cap pin: missing natural 'rom_depth'"
  let u32D ← (j.getObjValAs? Nat "u32_d").mapError fun _ =>
    "row-cap pin: missing natural 'u32_d'"
  let constFold ← (j.getObjValAs? Bool "const_fold").mapError fun _ =>
    "row-cap pin: missing boolean 'const_fold'"
  let romDepthPerRow? ← match j.getObjVal? "rom_depth_per_row" with
    | .error _ | .ok .null => pure none
    | .ok v =>
      match v.getNat? with
      | .ok n => pure (some n)
      | .error _ => throw "row-cap pin: malformed natural 'rom_depth_per_row'"
  unless checkRomDepthPerRow rowCap ptrSlope romDepth romDepthPerRow? do
    throw s!"row-cap pin: inconsistent 'rom_depth_per_row'={reprStr romDepthPerRow?} \
      (row_cap={rowCap}, ptr_slope={ptrSlope}, rom_depth={romDepth})"
  return {
    rowCap, fuelEraseMin, inlinedFnCount, maxExpandDepth, inlineFuse,
    bindSlope, bindSlack, ptrSlope, ptrSlack, romDepth, u32D,
    certifiedBuild, certifiedArtifact, staticHfuelOk, constFold, romDepthPerRow?
  }

/-- Fail-closed validity check on a `RowCapPin` (`S8-04`):
1. Requires `certifiedBuild = true`, `certifiedArtifact = true`, `staticHfuelOk = true`;
2. Requires `1 ≤ rowCap ≤ 2^39` (`goldilocksMaxRowCap`), `0 < inlinedFnCount`, and
   `2^55 ≤ fuelEraseMin` (`FuelErase.minFuel55Bound`);
3. Requires `checkGroupedCallDepthCap` (`groupedCallDepthVal + 1 ≤ 2^56` unfused, or
   `16 ≤ u32D` and `8 * groupedCallDepthVal + 15 * u32D + 22 + 1 ≤ 2^56` when `inlineFuse = true`);
4. Validates optional `romDepthPerRow?` consistency against `(rowCap, ptrSlope, romDepth)`;
5. Re-checks the exact `checkStaticHfuelParametric` inequality directly from the pinned
   arithmetic parameters (including `+1024` fuel slack when `constFold = true`, so a spoofed
   `"static_hfuel_ok": true` in JSON is rejected). -/
def RowCapPin.isValid (p : RowCapPin) : Bool :=
  p.certifiedBuild &&
  p.certifiedArtifact &&
  p.staticHfuelOk &&
  decide (0 < p.rowCap) &&
  decide (p.rowCap ≤ goldilocksMaxRowCap) &&
  decide (0 < p.inlinedFnCount) &&
  decide (FuelErase.minFuel55Bound ≤ p.fuelEraseMin) &&
  checkGroupedCallDepthCap p.rowCap p.inlinedFnCount p.maxExpandDepth p.inlineFuse p.u32D &&
  checkRomDepthPerRow p.rowCap p.ptrSlope p.romDepth p.romDepthPerRow? &&
  checkStaticHfuelParametric p.inlineFuse p.rowCap p.fuelEraseMin
    p.inlinedFnCount p.maxExpandDepth p.bindSlope p.bindSlack
    p.ptrSlope p.ptrSlack p.romDepth p.u32D p.constFold

/-- Decidable verifier check: accept `logicalRows` iff the pin is valid AND `logicalRows ≤ p.rowCap`. -/
def RowCapPin.admitsLogicalRows (p : RowCapPin) (logicalRows : Nat) : Bool :=
  p.isValid && decide (logicalRows ≤ p.rowCap)

/-- Total K-lane weighted logical row count `∑ (physRows * lanes)` across chips. -/
def weightedLogicalRows (chipRowsAndLanes : List (Nat × Nat)) : Nat :=
  chipRowsAndLanes.foldl (fun acc (physRows, lanes) => acc + physRows * lanes) 0

/-- Decidable K-lane weighted verifier check (`S8-04` ↔ `S7-01`/`S7-02`):
accepts a proof whose chips have `(physRows, lanes)` iff `p.admitsLogicalRows (∑ physRows * lanes)`. -/
def RowCapPin.admitsWeightedChipRows (p : RowCapPin) (chipRowsAndLanes : List (Nat × Nat)) : Bool :=
  p.admitsLogicalRows (weightedLogicalRows chipRowsAndLanes)

/-- Total K-lane weighted logical row count `∑ (2^logDeg * lanes)` from STARK per-chip log-degrees. -/
def weightedStarkLogDegreeRows (chipLogDegsAndLanes : List (Nat × Nat)) : Nat :=
  chipLogDegsAndLanes.foldl (fun acc (logDeg, lanes) => acc + (2 ^ logDeg) * lanes) 0

/-- Decidable STARK log-degree verifier check: refuses any per-chip `logDeg > 39` (preventing
unbounded shifts) and checks `∑ 2^logDeg * lanes ≤ p.rowCap`. -/
def RowCapPin.admitsStarkLogDegrees (p : RowCapPin) (chipLogDegsAndLanes : List (Nat × Nat)) : Bool :=
  chipLogDegsAndLanes.all (fun (logDeg, _) => decide (logDeg ≤ 39)) &&
  p.admitsLogicalRows (weightedStarkLogDegreeRows chipLogDegsAndLanes)

/-- Fail-closed loader/verifier gate combining `.ixa.pin.json` parsing, `RowCapPin.isValid`,
and runtime logical-row cap enforcement (`logicalRows ≤ p.rowCap`). -/
def checkPinJsonRowCap (j : Lean.Json) (logicalRows : Nat) : Except String RowCapPin := do
  let p ← RowCapPin.fromPinJson j
  unless p.isValid do
    throw s!"row-cap pin refused: invalid certified row-cap pin \
      (row_cap={p.rowCap}, bind_slope={p.bindSlope}, bind_slack={p.bindSlack}, \
      fuel_erase_min={p.fuelEraseMin}, certified_build={p.certifiedBuild}, \
      certified_artifact={p.certifiedArtifact}, static_hfuel_ok={p.staticHfuelOk})"
  unless decide (logicalRows ≤ p.rowCap) do
    throw s!"row-cap pin refused: logical rows {logicalRows} exceed pinned row_cap {p.rowCap}"
  return p

theorem RowCapPin.isValid_bounds {p : RowCapPin} (h : p.isValid = true) :
    p.certifiedBuild = true ∧
    p.certifiedArtifact = true ∧
    p.staticHfuelOk = true ∧
    0 < p.rowCap ∧
    p.rowCap ≤ 2 ^ 39 ∧
    0 < p.inlinedFnCount ∧
    2 ^ 55 ≤ p.fuelEraseMin ∧
    groupedCallDepthVal p.rowCap p.inlinedFnCount p.maxExpandDepth + 1 ≤ 2 ^ 56 ∧
    checkStaticHfuelParametric p.inlineFuse p.rowCap p.fuelEraseMin
      p.inlinedFnCount p.maxExpandDepth p.bindSlope p.bindSlack
      p.ptrSlope p.ptrSlack p.romDepth p.u32D = true := by
  unfold RowCapPin.isValid goldilocksMaxRowCap FuelErase.minFuel55Bound
    checkGroupedCallDepthCap groupedCallDepthLimit at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hcb, hca⟩, hsh⟩, hpos⟩, hcap⟩, hfn⟩, hfuel⟩, hdepth⟩, _hrom⟩, hparam⟩ := h
  have hdepthBase : groupedCallDepthVal p.rowCap p.inlinedFnCount p.maxExpandDepth + 1 ≤ 2 ^ 56 := by
    cases hif : p.inlineFuse with
    | false =>
      rw [hif] at hdepth
      exact of_decide_eq_true hdepth
    | true =>
      rw [hif] at hdepth
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hdepth
      have hf : inlineFuseDepthBound p.u32D
          (groupedCallDepthVal p.rowCap p.inlinedFnCount p.maxExpandDepth) + 1 ≤ 2 ^ 56 :=
        hdepth.2
      have hle : groupedCallDepthVal p.rowCap p.inlinedFnCount p.maxExpandDepth ≤
          inlineFuseDepthBound p.u32D
            (groupedCallDepthVal p.rowCap p.inlinedFnCount p.maxExpandDepth) := by
        unfold inlineFuseDepthBound
        have h1 : groupedCallDepthVal p.rowCap p.inlinedFnCount p.maxExpandDepth ≤
            8 * groupedCallDepthVal p.rowCap p.inlinedFnCount p.maxExpandDepth :=
          Nat.le_mul_of_pos_left _ (Nat.succ_pos 7)
        exact Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      exact Nat.le_trans (Nat.add_le_add_right hle 1) hf
  exact ⟨hcb, hca, hsh, hpos, hcap, hfn, hfuel, hdepthBase,
    checkStaticHfuelParametric_weaken_constFold hparam⟩

theorem RowCapPin.isValid_bounds_constFold {p : RowCapPin} (h : p.isValid = true) :
    checkStaticHfuelParametric p.inlineFuse p.rowCap p.fuelEraseMin
      p.inlinedFnCount p.maxExpandDepth p.bindSlope p.bindSlack
      p.ptrSlope p.ptrSlack p.romDepth p.u32D p.constFold = true := by
  unfold RowCapPin.isValid at h
  simp only [Bool.and_eq_true] at h
  exact h.2

theorem RowCapPin.isValid_bounds_fused {p : RowCapPin} (h : p.isValid = true)
    (hfuse : p.inlineFuse = true) :
    inlineFuseDepthBound p.u32D
        (groupedCallDepthVal p.rowCap p.inlinedFnCount p.maxExpandDepth) + 1 ≤ 2 ^ 56 ∧
    checkStaticHfuelParametric true p.rowCap p.fuelEraseMin
      p.inlinedFnCount p.maxExpandDepth p.bindSlope p.bindSlack
      p.ptrSlope p.ptrSlack p.romDepth p.u32D p.constFold = true := by
  unfold RowCapPin.isValid checkGroupedCallDepthCap groupedCallDepthLimit at h
  rw [hfuse] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨_, ⟨_, hdepth⟩⟩, _⟩, hparam⟩ := h
  exact ⟨hdepth, hparam⟩

theorem RowCapPin.isValid_u32D_ge_16 {p : RowCapPin} (h : p.isValid = true)
    (hfuse : p.inlineFuse = true) :
    InlineFuseDriverBridge.u32SpecDepth ≤ p.u32D := by
  unfold RowCapPin.isValid checkGroupedCallDepthCap at h
  rw [hfuse] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2.1

theorem RowCapPin.admitsLogicalRows_bounds {p : RowCapPin} {numRows : Nat}
    (h : p.admitsLogicalRows numRows = true) :
    p.isValid = true ∧ numRows ≤ p.rowCap ∧ p.rowCap ≤ 2 ^ 39 ∧ numRows ≤ 2 ^ 39 := by
  unfold RowCapPin.admitsLogicalRows at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, hle⟩ := h
  obtain ⟨_, _, _, _, hcap, _, _, _, _⟩ := RowCapPin.isValid_bounds hv
  exact ⟨hv, hle, hcap, Nat.le_trans hle hcap⟩

/-- **Soundness of `RowCapPin.admitsLogicalRows` (grouped / unfused mode, `S8-04`):**
any trace whose logical row count passes the pinned `rowCap` check automatically satisfies
BOTH `groupedClockBoundVal ... ≤ p.fuelEraseMin` AND Goldilocks `numRows ≤ 2^39`. -/
theorem RowCapPin.admitsLogicalRows_discharges_groupedClockBound {p : RowCapPin} {numRows : Nat}
    (hunf : p.inlineFuse = false)
    (h : p.admitsLogicalRows numRows = true) :
    groupedClockBoundVal p.inlinedFnCount p.maxExpandDepth numRows
      p.bindSlope p.bindSlack p.ptrSlope p.ptrSlack p.romDepth ≤ p.fuelEraseMin ∧
    numRows ≤ 2 ^ 39 := by
  obtain ⟨hv, hle, _, h39⟩ := RowCapPin.admitsLogicalRows_bounds h
  obtain ⟨_, _, _, _, _, _, _, _, hparam⟩ := RowCapPin.isValid_bounds hv
  rw [hunf] at hparam
  exact ⟨checkStaticHfuelParametric_grouped_sound hparam hle, h39⟩

/-- **Soundness of `RowCapPin.admitsLogicalRows` (`InlineFuse` mode, `S8-04`):**
any trace whose logical row count passes the pinned `rowCap` check automatically satisfies
BOTH `inlineFuseClockBoundVal ... ≤ p.fuelEraseMin` AND Goldilocks `numRows ≤ 2^39`. -/
theorem RowCapPin.admitsLogicalRows_discharges_inlineFuseClockBound {p : RowCapPin} {numRows : Nat}
    (hfuse : p.inlineFuse = true)
    (h : p.admitsLogicalRows numRows = true) :
    inlineFuseClockBoundVal p.inlinedFnCount p.maxExpandDepth p.u32D numRows
      p.bindSlope p.bindSlack p.ptrSlope p.ptrSlack p.romDepth ≤ p.fuelEraseMin ∧
    numRows ≤ 2 ^ 39 := by
  obtain ⟨hv, hle, _, h39⟩ := RowCapPin.admitsLogicalRows_bounds h
  obtain ⟨_, _, _, _, _, _, _, _, hparam⟩ := RowCapPin.isValid_bounds hv
  rw [hfuse] at hparam
  exact ⟨checkStaticHfuelParametric_inlineFuse_sound hparam hle, h39⟩

theorem RowCapPin.admitsWeightedChipRows_sound {p : RowCapPin}
    {chips : List (Nat × Nat)} (h : p.admitsWeightedChipRows chips = true) :
    weightedLogicalRows chips ≤ p.rowCap ∧ weightedLogicalRows chips ≤ 2 ^ 39 := by
  obtain ⟨_, hle, _, h39⟩ := RowCapPin.admitsLogicalRows_bounds h
  exact ⟨hle, h39⟩

theorem RowCapPin.admitsStarkLogDegrees_sound {p : RowCapPin}
    {chips : List (Nat × Nat)} (h : p.admitsStarkLogDegrees chips = true) :
    (∀ c ∈ chips, c.1 ≤ 39) ∧
    weightedStarkLogDegreeRows chips ≤ p.rowCap ∧
    weightedStarkLogDegreeRows chips ≤ 2 ^ 39 := by
  unfold RowCapPin.admitsStarkLogDegrees at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hdeg, hadm⟩ := h
  obtain ⟨_, hle, _, h39⟩ := RowCapPin.admitsLogicalRows_bounds hadm
  exact ⟨hdeg, hle, h39⟩

theorem checkPinJsonRowCap_sound {j : Lean.Json} {numRows : Nat} {p : RowCapPin}
    (h : checkPinJsonRowCap j numRows = .ok p) :
    p.admitsLogicalRows numRows = true ∧ numRows ≤ p.rowCap ∧ numRows ≤ 2 ^ 39 := by
  unfold checkPinJsonRowCap at h
  cases hp : RowCapPin.fromPinJson j with
  | error e => rw [hp] at h; cases h
  | ok p0 =>
    rw [hp] at h
    dsimp only [bind, Except.bind] at h
    cases hv : p0.isValid with
    | false => rw [hv] at h; cases h
    | true =>
      rw [hv] at h
      dsimp only [↓reduceIte, pure, Except.pure] at h
      cases hle : decide (numRows ≤ p0.rowCap) with
      | false => rw [hle] at h; cases h
      | true =>
        rw [hle] at h
        simp only [↓reduceIte, Except.ok.injEq] at h
        subst h
        have hadm : p0.admitsLogicalRows numRows = true := by
          simp [RowCapPin.admitsLogicalRows, hv, hle]
        obtain ⟨_, h1, _, h39⟩ := RowCapPin.admitsLogicalRows_bounds hadm
        exact ⟨hadm, h1, h39⟩

section RowCapPinSelfTests

private def ixvmBlake3RowCapPin : RowCapPin := {
  rowCap := 2 ^ 30
  fuelEraseMin := 2 ^ 55
  inlinedFnCount := 3394
  maxExpandDepth := 5
  inlineFuse := false
  bindSlope := 63
  bindSlack := 256
  certifiedBuild := true
  certifiedArtifact := true
  staticHfuelOk := true
}

#guard ixvmBlake3RowCapPin.isValid == true
#guard ixvmBlake3RowCapPin.admitsLogicalRows (2 ^ 30) == true
-- Refuses rows exceeding pinned row_cap even though 2^30 + 1 <= 2^39
#guard ixvmBlake3RowCapPin.admitsLogicalRows (2 ^ 30 + 1) == false
-- K-lane weighted chip rows: 4 * 2^28 = 2^30 passes; 5 * 2^28 > 2^30 fails closed
#guard ixvmBlake3RowCapPin.admitsWeightedChipRows [(2 ^ 28, 4)] == true
#guard ixvmBlake3RowCapPin.admitsWeightedChipRows [(2 ^ 28, 5)] == false
-- STARK log-degrees: 2^29 * 2 = 2^30 passes; 2^30 * 2 > 2^30 fails closed
#guard ixvmBlake3RowCapPin.admitsStarkLogDegrees [(29, 2)] == true
#guard ixvmBlake3RowCapPin.admitsStarkLogDegrees [(30, 2)] == false
-- Forged pin claiming rowCap = 2^39 with blake3 bindSlope = 63 fails checkStaticHfuelParametric
#guard ({ ixvmBlake3RowCapPin with rowCap := 2 ^ 39 }).isValid == false
-- Forged pin exceeding Goldilocks 2^39 fails closed
#guard ({ ixvmBlake3RowCapPin with rowCap := 2 ^ 39 + 1, bindSlope := 0, bindSlack := 0 }).isValid == false
-- Zero rowCap fails closed
#guard ({ ixvmBlake3RowCapPin with rowCap := 0 }).isValid == false
-- Zero inlinedFnCount fails closed (cannot zero the S8-04 clock slope)
#guard ({ ixvmBlake3RowCapPin with inlinedFnCount := 0 }).isValid == false
-- Below-floor fuelEraseMin (< 2^55) fails closed
#guard ({ ixvmBlake3RowCapPin with fuelEraseMin := 2 ^ 55 - 1, bindSlope := 0, bindSlack := 0 }).isValid == false
-- Wave 16 Finding 1A counterexample: checkStaticHfuelParametric passes at fuel_erase_min = 2^63,
-- yet groupedCallDepthVal + 1 = 9 * 2^53 + 9 > 2^56 (violating natLimit), so RowCapPin.isValid rejects!
private def depthOverflowPin : RowCapPin := {
  rowCap := 2 ^ 39
  fuelEraseMin := 2 ^ 63
  inlinedFnCount := 16384
  maxExpandDepth := 8
  inlineFuse := false
  bindSlope := 63
  bindSlack := 256
  certifiedBuild := true
  certifiedArtifact := true
  staticHfuelOk := true
}
#guard checkStaticHfuelParametric false depthOverflowPin.rowCap depthOverflowPin.fuelEraseMin
  depthOverflowPin.inlinedFnCount depthOverflowPin.maxExpandDepth depthOverflowPin.bindSlope
  depthOverflowPin.bindSlack 0 0 0 0 == true
#guard depthOverflowPin.isValid == false

-- RowCapPin.fromPinJson fails closed on omitted, null, or malformed clock / const_fold fields,
-- and validates optional rom_depth_per_row consistency.
private def validRowCapPinFields : List (String × Lean.Json) := [
  ("format", Lean.toJson "ixcc-aiur-pin/1"),
  ("certified_build", Lean.toJson true),
  ("certified_artifact", Lean.toJson true),
  ("const_fold", Lean.toJson false),
  ("inline_fuse", Lean.toJson false),
  ("fuel_erase_min", Lean.toJson (2 ^ 55 : Nat)),
  ("inlined_fn_count", Lean.toJson (3394 : Nat)),
  ("max_expand_depth", Lean.toJson (5 : Nat)),
  ("row_cap", Lean.toJson (2 ^ 30 : Nat)),
  ("static_hfuel_ok", Lean.toJson true),
  ("bind_slope", Lean.toJson (63 : Nat)),
  ("bind_slack", Lean.toJson (256 : Nat)),
  ("ptr_slope", Lean.toJson (0 : Nat)),
  ("ptr_slack", Lean.toJson (0 : Nat)),
  ("rom_depth", Lean.toJson (0 : Nat)),
  ("u32_d", Lean.toJson (0 : Nat))
]
#guard (RowCapPin.fromPinJson (Lean.Json.mkObj validRowCapPinFields)).isOk == true
#guard (["const_fold", "bind_slope", "bind_slack", "ptr_slope", "ptr_slack", "rom_depth", "u32_d"].all fun k =>
  !(RowCapPin.fromPinJson (Lean.Json.mkObj (validRowCapPinFields.filter (·.1 != k)))).isOk &&
  !(RowCapPin.fromPinJson (Lean.Json.mkObj ((validRowCapPinFields.filter (·.1 != k)) ++ [(k, .null)]))).isOk &&
  !(RowCapPin.fromPinJson (Lean.Json.mkObj ((validRowCapPinFields.filter (·.1 != k)) ++ [(k, Lean.toJson "bad")]))).isOk) == true
-- Certified const_fold (+1024 fuel slack) positive, boundary negative, and rom_depth_per_row controls:
#guard ({ ixvmBlake3RowCapPin with constFold := true }).isValid == true
#guard (RowCapPin.fromPinJson (Lean.Json.mkObj ((validRowCapPinFields.filter (·.1 != "const_fold")) ++ [("const_fold", Lean.toJson true)]))).isOk == true
#guard (RowCapPin.fromPinJson (Lean.Json.mkObj (validRowCapPinFields ++ [("rom_depth_per_row", Lean.toJson (0 : Nat))]))).isOk == true
#guard !(RowCapPin.fromPinJson (Lean.Json.mkObj (validRowCapPinFields ++ [("rom_depth_per_row", Lean.toJson (1 : Nat))]))).isOk == true
#guard !(RowCapPin.fromPinJson (Lean.Json.mkObj (validRowCapPinFields ++ [("rom_depth_per_row", Lean.toJson "bad")]))).isOk == true
#guard checkRomDepthPerRow (2 ^ 30) 0 0 (some 0) == true
#guard checkRomDepthPerRow (2 ^ 30) 0 0 (some 1) == false
#guard checkRomDepthPerRow (2 ^ 30) 4 (2 ^ 30 * 7) (some 7) == true
#guard checkRomDepthPerRow (2 ^ 30) 4 (2 ^ 30 * 7) (some 6) == false
#guard ({ ixvmBlake3RowCapPin with romDepthPerRow? := some 0 }).isValid == true
#guard ({ ixvmBlake3RowCapPin with romDepthPerRow? := some 1 }).isValid == false
#guard checkStaticHfuelParametric false (2 ^ 30)
    (groupedClockBoundVal 3394 5 (2 ^ 30) 63 256 0 0 0 + 1024) 3394 5 63 256 0 0 0 0 true == true
#guard checkStaticHfuelParametric false (2 ^ 30)
    (groupedClockBoundVal 3394 5 (2 ^ 30) 63 256 0 0 0 + 1023) 3394 5 63 256 0 0 0 0 true == false
-- Certified fused + const_fold preset pin (rowCap = 2^37, fuelEraseMin = 2^61, u32D = 16):
private def ixvmFusedRowCapPin : RowCapPin := {
  rowCap := 2 ^ 37
  fuelEraseMin := 2 ^ 61
  inlinedFnCount := 3394
  maxExpandDepth := 5
  inlineFuse := true
  bindSlope := 63
  bindSlack := 256
  u32D := 16
  certifiedBuild := true
  certifiedArtifact := true
  staticHfuelOk := true
  constFold := true
}
#guard ixvmFusedRowCapPin.isValid == true
#guard ixvmFusedRowCapPin.admitsLogicalRows (2 ^ 37) == true
#guard ixvmFusedRowCapPin.admitsLogicalRows (2 ^ 37 + 1) == false
-- Negative fused u32_d < 16 controls:
#guard checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 16 == true
#guard checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 15 == false
#guard checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 0 == false
#guard ({ ixvmFusedRowCapPin with u32D := 15 }).isValid == false
#guard ({ ixvmFusedRowCapPin with u32D := 0 }).isValid == false
-- Negative fused 8x depth-cap control: at rowCap = 2^39, ifc = 3394, med = 5, u32D = 16,
-- fuelEraseMin = 2^63 passes checkStaticHfuelParametric, yet 8 * grouped + 263 > 2^56, so rejected!
#guard checkStaticHfuelParametric true (2 ^ 39) (2 ^ 63) 3394 5 63 256 0 0 0 16 true == true
#guard checkGroupedCallDepthCap (2 ^ 39) 3394 5 true 16 == false
#guard ({ ixvmFusedRowCapPin with rowCap := 2 ^ 39, fuelEraseMin := 2 ^ 63 }).isValid == false

end RowCapPinSelfTests

end HfuelBounds

/-! ## Section 3: Complete Decided Certified-Build Checker & Root-Cause Diagnostics -/

section CertifiedChecks

/-- Complete report of every decidable theorem hypothesis evaluated on a `Driver.TypedLinked`. -/
structure CertifiedChecksReport where
  /-- Exact proved-injective `Driver.firProgramEq l.firBase l.firWork` (`PWork = PBase`). -/
  noConstFold : Bool
  /-- Number of Fir functions modified by the two unproved constant folds (`0` required). -/
  constFoldChangedCount : Nat
  /-- True iff `P1 = P0 ∨ FuelErase.eraseProgram? P0 plan fuelEraseMin false = some P1`. -/
  fuelEraseOk : Bool
  /-- True iff `P2 = P1 ∨ DeadFieldErase.eraseProgram? P1 isDead = some P2`. -/
  deadFieldEraseOk : Bool
  /-- True iff `P3 = P2 ∨ PolyFunSpecialize.checkCloneProgram P2 P3 origOf = true`. -/
  polyCloneOk : Bool
  /-- True iff `P4 = P3 ∨ SplitFastpath.checkSplitProgram P3 P4 = true`. -/
  splitProgramOk : Bool
  /-- True iff `BigNatWholeProof.bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true`. -/
  bigCoreOk : Bool
  /-- True iff `Driver.typedWorldReport l` passed. -/
  worldReportOk : Bool
  /-- True iff `TypedWorld.checkTypedWorld s l.lowered = true`. -/
  typedWorldFinalOk : Bool
  /-- True iff `l.loweredRaw? = some lpRaw` and `TypedWorld.checkTypedWorld s lpRaw = true`
  (mandatory when `!inlineFuseEnabled`). -/
  rawTypedWorldOk : Bool
  /-- True iff `l.loweredRaw? = some lpOrig` and `lpRun.tier = lpOrig.tier` (`hRunTier`,
  mandatory when `inlineFuseEnabled`). -/
  runTierEqOk : Bool
  /-- True iff `l.loweredRaw? = some lpOrig` and `LinkPasses.checkRunSub lpOrig lpRun l.boundFunIds`
  (`hRunSub`, mandatory when `inlineFuseEnabled`). -/
  runSubOk : Bool
  /-- True iff `bigNatPlan.isEmpty ∨ KernelPrimSpec.checkKernelPrimWorld s = true` (`hKp`). -/
  kernelPrimWorldOk : Bool
  /-- True iff `bigNatPlan.isEmpty = false ∨ boundFunIds = []` (`hEmpty`). -/
  emptyBindingsOk : Bool
  /-- True iff `checkP4Root l.firInput l.firWork l.fuelErase.plan rootIdx = true`
  (`hfun`, `hsz`, `hplan`, `hexp0`). -/
  p4RootOk : Bool
  /-- True iff every entry wrapper name in `skip` is non-`"Prog::"`. -/
  skipNonProgOk : Bool
  /-- True iff every entry wrapper name in `skip` is non-`"IxVMIO::"` (`hskipIO`). -/
  skipNonIxVMIOOk : Bool
  /-- True iff `InlineFuseDriverBridge.checkNoCallsTo skip s = true`. -/
  noCallsToSkipOk : Bool
  /-- True iff `checkTypedTier s lpRun.tier = true` on retained pre-fusion `lpRun`. -/
  typedTierPreFuseOk : Bool
  /-- True iff `checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions = true`. -/
  inlineFuseSideCondOk : Bool
  /-- True iff `checkPrunedFunctions s roots lpRun.program.functions = true`. -/
  prunedFnsOk : Bool
  /-- True iff `checkOnlyPruned s roots lpRun.program.functions = true`. -/
  onlyPrunedOk : Bool
  /-- True iff `checkNoDollarCalls s = true`. -/
  noDollarCallsOk : Bool
  /-- True iff `checkProgNonGeneric s = true`. -/
  progNonGenericOk : Bool
  /-- True iff `checkNoDollarMaps s = true`. -/
  noDollarMapsOk : Bool
  /-- Strict `checkLibNoProgCalls s` (diagnostic; expected `false` with `IxVM::verify_claim`). -/
  libNoProgCallsStrictOk : Bool
  /-- Wrapper-aware `InlineFuseDriverBridge.checkLibNoProgCallsExcept skip s`. -/
  libNoProgCallsExceptWrapperOk : Bool
  /-- True iff `checkHelpersSelfContained lpRun.program.functions = true` (MANDATORY when fused). -/
  helpersSelfContainedOk : Bool
  /-- Whether structured-parameter `--params-entry` mode is active (`l.paramsDesc?.isSome`). -/
  paramsEntryActive : Bool
  /-- True iff `!paramsEntryActive` or `desc.matches l.firWork l.lowered.cert root = true`. -/
  paramsDescMatchesOk : Bool
  /-- True iff `!paramsEntryActive` or `paramsBigRepClean l.firWork l.lowered.cert l.bigNatPlan desc root = true`. -/
  paramsBigRepCleanOk : Bool
  /-- True iff `!paramsEntryActive` or `checkParamsFnsMem` (fused) / `checkParamsReadersWorld` (unfused). -/
  paramsFnsOrReadersOk : Bool
  /-- Whether `--inline-fuse` was enabled for this build. -/
  inlineFuseEnabled : Bool
  /-- Whether certified link mode (`inlineOps := false`, no whole-program type erasure) ran. -/
  certifiedLinkMode : Bool
  /-- Whether `CompressionIntrinsics` triggered whole-program `ByteList → Bytes::Stream` rewrite. -/
  byteListElimFired : Bool
  /-- Whether `ContainerPrimLink` triggered whole-program opaque-container type rewrite. -/
  opaqueContainerElimFired : Bool
  /-- Exact active `ptrEq` wrapper list: `(fid, label, isRecursive)`. -/
  ptrEqWrapFns : List (Fir.FunId × String × Bool)
  /-- True iff ANY active `ptrEq` wrapper is directly or mutually recursive in `PWork`. -/
  anyPtrEqWrapRecursive : Bool
  /-- Decidable `S3-5` gate: true iff `l.ptrEqWrapFns = []` or `checkReflEqProgramCtorBounded = true`. -/
  ptrEqCtorBoundedOk : Bool
  /-- Total linked intrinsic bindings across all 5 linkers and how many had `canInline = true`. -/
  totalLinkedBindings : Nat
  inlinedBindingsCount : Nat

/-- Fail-closed gate for `--certified-build`: requires EVERY decidable hypothesis of
`IxVMCertChain`'s unfused or fused headline (formally proved in
`certifiedBuildChecks_implies_decidable_hyps`). -/
def CertifiedChecksReport.mandatoryOk (r : CertifiedChecksReport) : Bool :=
  r.noConstFold &&
  r.fuelEraseOk &&
  r.deadFieldEraseOk &&
  r.polyCloneOk &&
  r.splitProgramOk &&
  r.bigCoreOk &&
  r.worldReportOk &&
  r.typedWorldFinalOk &&
  r.kernelPrimWorldOk &&
  r.emptyBindingsOk &&
  r.p4RootOk &&
  r.skipNonProgOk &&
  r.skipNonIxVMIOOk &&
  r.noCallsToSkipOk &&
  r.typedTierPreFuseOk &&
  r.noDollarCallsOk &&
  r.progNonGenericOk &&
  r.noDollarMapsOk &&
  r.libNoProgCallsExceptWrapperOk &&
  (if r.inlineFuseEnabled then
    r.runTierEqOk &&
    r.runSubOk &&
    r.inlineFuseSideCondOk &&
    r.prunedFnsOk &&
    r.onlyPrunedOk &&
    r.helpersSelfContainedOk
  else
    r.rawTypedWorldOk) &&
  (!r.paramsEntryActive ||
    (r.paramsDescMatchesOk && r.paramsBigRepCleanOk && r.paramsFnsOrReadersOk))

/-- Human-readable list of failed mandatory checks for fail-closed CLI diagnostics. -/
def CertifiedChecksReport.failedMandatory (r : CertifiedChecksReport) : List String :=
  let checks : List (String × Bool) :=
    [("noConstFold", r.noConstFold),
     ("fuelErase", r.fuelEraseOk),
     ("deadFieldErase", r.deadFieldEraseOk),
     ("checkCloneProgram", r.polyCloneOk),
     ("checkSplitProgram", r.splitProgramOk),
     ("bigCoreProgram", r.bigCoreOk),
     ("typedWorldReport", r.worldReportOk),
     ("checkTypedWorld", r.typedWorldFinalOk),
     ("checkKernelPrimWorld", r.kernelPrimWorldOk),
     ("emptyBindings", r.emptyBindingsOk),
     ("checkP4Root", r.p4RootOk),
     ("skipNonProg", r.skipNonProgOk),
     ("skipNonIxVMIO", r.skipNonIxVMIOOk),
     ("checkNoCallsTo(skip)", r.noCallsToSkipOk),
     ("checkTypedTier(lpRun)", r.typedTierPreFuseOk),
     ("checkNoDollarCalls", r.noDollarCallsOk),
     ("checkProgNonGeneric", r.progNonGenericOk),
     ("checkNoDollarMaps", r.noDollarMapsOk),
     ("checkLibNoProgCallsExcept", r.libNoProgCallsExceptWrapperOk)] ++
    (if r.inlineFuseEnabled then
      [("runTierEq(lpRun,lpOrig)", r.runTierEqOk),
       ("checkRunSub(lpOrig,lpRun)", r.runSubOk),
       ("checkInlineFuseSideCond(lpRun)", r.inlineFuseSideCondOk),
       ("checkPrunedFunctions(lpRun)", r.prunedFnsOk),
       ("checkOnlyPruned(lpRun)", r.onlyPrunedOk),
       ("checkHelpersSelfContained(lpRun)", r.helpersSelfContainedOk)]
     else
      [("checkTypedWorld(lpRaw)", r.rawTypedWorldOk)]) ++
    (if r.paramsEntryActive then
      [("paramsDesc.matches", r.paramsDescMatchesOk),
       ("paramsBigRepClean", r.paramsBigRepCleanOk),
       ("paramsFnsOrReaders", r.paramsFnsOrReadersOk)]
     else [])
  (checks.filter (!·.2)).map Prod.fst

/-- Evaluate every decidable theorem hypothesis on a linked Goldilocks `Driver.TypedLinked`. -/
def evaluateCertifiedChecks (l : Driver.TypedLinked)
    (fuelEraseMin : Nat := FuelErase.depthRowBound)
    (inlineFuseEnabled : Bool := false)
    (rootIdx : Nat := 0)
    (constFoldEnabled : Bool := false)
    (deadJpEraseEnabled : Bool := false)
    (allowCertifiedInlineFuse : Bool := false)
    (allowByteListElim : Bool := false) : CertifiedChecksReport :=
  let useStreamElim :=
    allowByteListElim && allowCertifiedInlineFuse && inlineFuseEnabled && l.byteListElimFired
  let s := l.prepared.environment.source
  let entryLocal := l.paramsEntryName?.getD (entryName 0)
  let roots := [entryLocal]
  let entryWrappers := match l.aliasSpec? with
    | some spec => [spec.entry]
    | none => []
  let noConstFold := match constFoldEnabled with
    | true =>
      Driver.firProgramEq l.firBase l.firWork ||
      (Driver.firProgramEq (ConstFoldProof.constFoldProg l.firBase l.lowered.cert) l.firWork &&
       ConstFoldProof.checkConstFold l.firBase l.lowered.cert)
    | false => Driver.firProgramEq l.firBase l.firWork
  let fuelEraseOk :=
    Driver.firProgramEq l.firInput l.fuelErase.program ||
    match FuelErase.eraseProgram? l.firInput l.fuelErase.plan fuelEraseMin false with
    | some P1 => Driver.firProgramEq P1 l.fuelErase.program
    | none => false
  let deadFieldEraseOk :=
    Driver.firProgramEq l.fuelErase.program l.firDead ||
    match DeadFieldErase.eraseProgram? l.fuelErase.program l.deadIsDead with
    | some P2 => Driver.firProgramEq P2 l.firDead
    | none => false
  let polyCloneOk :=
    Driver.firProgramEq l.firDead l.firPoly ||
    PolyFunSpecialize.checkCloneProgram l.firDead l.firPoly l.polyOrigOf
  let splitProgramOk := match deadJpEraseEnabled with
    | true =>
      (Driver.firProgramEq l.firPoly l.firSplit ||
       SplitFastpath.checkSplitProgram l.firPoly l.firSplit) &&
      (Driver.firProgramEq l.firSplit l.firBase ||
       Driver.firProgramEq (DeadJpErase.eraseProgram l.firSplit).1 l.firBase)
    | false =>
      Driver.firProgramEq l.firPoly l.firBase ||
      SplitFastpath.checkSplitProgram l.firPoly l.firBase
  let bigCoreOk := bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan
  let worldReportOk := (Driver.typedWorldReport l).ok
  let typedWorldFinalOk := TypedWorld.checkTypedWorld s l.lowered
  let rawTypedWorldOk := match l.loweredRaw? with
    | some lpRaw => TypedWorld.checkTypedWorld s lpRaw
    | none => false
  let lpRun := l.loweredPreFuse?.getD l.lowered
  let runTierEqOk := match l.loweredRaw? with
    | some lpOrig => lpRun.tier == lpOrig.tier
    | none => false
  let runSubOk := match l.loweredRaw? with
    | some lpOrig =>
      match useStreamElim with
      | false => LinkPasses.checkRunSub lpOrig lpRun l.boundFunIds
      | true =>
        match l.paramsDesc? with
        | some desc => LinkPasses.checkRunSubStream lpOrig lpRun desc.byteListDesc l.boundFunIds
        | none => false
    | none => false
  let kernelPrimWorldOk := l.bigNatPlan.isEmpty || KernelPrimSpec.checkKernelPrimWorld s
  let emptyBindingsOk := !l.bigNatPlan.isEmpty || l.boundFunIds.isEmpty
  let p4RootOk := checkP4Root l.firInput l.firWork l.fuelErase.plan rootIdx
  let skipNonProgOk := entryWrappers.all fun nm => !isProgQName nm
  let skipNonIxVMIOOk := entryWrappers.all fun nm => !isIxVMIOQName nm
  let noCallsToSkipOk := checkNoCallsTo entryWrappers s
  let typedTierPreFuseOk := checkTypedTier s lpRun.tier
  let inlineFuseSideCondOk := match allowCertifiedInlineFuse with
    | false => checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions
    | true => InlineFuseNonVac.checkInlineFuseDriverExceptDynamic entryWrappers s roots lpRun l.profileRows
  let prunedFnsOk := checkPrunedFunctions s roots lpRun.program.functions l.profileRows
  let onlyPrunedOk := checkOnlyPruned s roots lpRun.program.functions l.profileRows
  let noDollarCallsOk := checkNoDollarCalls s
  let progNonGenericOk := checkProgNonGeneric s
  let noDollarMapsOk := checkNoDollarMaps s
  let libNoProgCallsStrictOk := checkLibNoProgCalls s
  let libNoProgCallsExceptWrapperOk := checkLibNoProgCallsExcept entryWrappers s
  let helpersSelfContainedOk := match allowCertifiedInlineFuse with
    | false => checkHelpersSelfContained lpRun.program.functions
    | true =>
      checkU32WorldSpecUnfusedExceptOk entryWrappers s
        (InlineFuseNonVac.coreFnsAug lpRun.program.functions l.profileRows)
  let paramsEntryActive := l.paramsDesc?.isSome
  let paramsDescMatchesOk := match l.paramsDesc?, l.firInput.exports[rootIdx]? with
    | some desc, some root => desc.matches l.firWork l.lowered.cert root
    | none, _ => true
    | some _, none => false
  let paramsBigRepCleanOk := match l.paramsDesc?, l.firInput.exports[rootIdx]? with
    | some desc, some root => paramsBigRepClean l.firWork l.lowered.cert l.bigNatPlan desc root
    | none, _ => true
    | some _, none => false
  let paramsFnsOrReadersOk := match l.paramsDesc?, l.firInput.exports[rootIdx]? with
    | some desc, some root =>
      if inlineFuseEnabled then
        match useStreamElim with
        | false => checkParamsFnsMem lpRun desc entryLocal root
        | true => checkParamsStreamFnsMem lpRun desc entryLocal root
      else ParamsEntry.checkParamsReadersWorld s desc
    | none, _ => true
    | some _, none => false
  let anyPtrEqWrapRecursive := l.ptrEqWrapFns.any (·.2.2)
  let ptrEqCtorBoundedOk := checkPtrEqCtorBounded l
  let inlinedBindingsCount := (l.linkedBindings.filter (·.2.2)).length
  { noConstFold
    constFoldChangedCount := l.constFoldChangedFns.length
    fuelEraseOk
    deadFieldEraseOk
    polyCloneOk
    splitProgramOk
    bigCoreOk
    worldReportOk
    typedWorldFinalOk
    rawTypedWorldOk
    runTierEqOk
    runSubOk
    kernelPrimWorldOk
    emptyBindingsOk
    p4RootOk
    skipNonProgOk
    skipNonIxVMIOOk
    noCallsToSkipOk
    typedTierPreFuseOk
    inlineFuseSideCondOk
    prunedFnsOk
    onlyPrunedOk
    noDollarCallsOk
    progNonGenericOk
    noDollarMapsOk
    libNoProgCallsStrictOk
    libNoProgCallsExceptWrapperOk
    helpersSelfContainedOk
    paramsEntryActive
    paramsDescMatchesOk
    paramsBigRepCleanOk
    paramsFnsOrReadersOk
    inlineFuseEnabled
    certifiedLinkMode := l.certifiedLinkMode
    byteListElimFired := l.byteListElimFired
    opaqueContainerElimFired := l.opaqueContainerElimFired
    ptrEqWrapFns := l.ptrEqWrapFns
    anyPtrEqWrapRecursive
    ptrEqCtorBoundedOk
    totalLinkedBindings := l.linkedBindings.length
    inlinedBindingsCount }

/-- Format the empirical `ptrEq` wrap list (answering audit §5 on whether any wrapper is recursive). -/
def formatPtrEqWraps (wraps : List (Fir.FunId × String × Bool)) : String :=
  if wraps.isEmpty then "none (0 wraps)"
  else
    let recCount := (wraps.filter (·.2.2)).length
    let items := wraps.map fun (_, lbl, isRec) =>
      if isRec then s!"{lbl}:REC" else s!"{lbl}:nonrec"
    s!"{wraps.length} wrap(s) ({recCount} recursive): [{", ".intercalate items}]"

/-- Pinpoint the exact failing conjunct(s) of `BigNatWholeProof.bigCoreProgram` on `(P, cert, plan)`. -/
def diagnoseBigCoreProgram (P : Program) (cert : ShapeCert) (plan : BigNatPlan) : List String :=
  Id.run do
    let feat := scanFeatures P
    let fast := bigFast P cert
    let mut out : List String := []
    if !IxCC.Fir.Shape.check P cert then out := out ++ ["Fir.Shape.check=false"]
    if !TypedBackward.noNatBoundNarrowing P cert then out := out ++ ["noNatBoundNarrowing=false"]
    if !TypedBackward.paramsNodup P then out := out ++ ["paramsNodup=false"]
    if !TypedBackward.natPinsDistinct P then out := out ++ ["natPinsDistinct=false"]
    if feat.usesW32 then out := out ++ ["feat.usesW32=true (w32 not in bigCoreProgram)"]
    if !BigNatWholeProof.fastRepEnvOk P cert feat fast then out := out ++ ["fastRepEnvOk=false"]
    let badFns := P.funList.filterMap fun (f, fd) =>
      let fsh := cert.fn f
      let paramsOk := fd.params.all fun (p, _) =>
        (fast.repOf (fsh.var p) == repOf P cert feat (fsh.var p)) &&
        TypedBackward.isNatCoreRep (repOf P cert feat (fsh.var p))
      let retOk :=
        (fast.repOf fsh.ret == repOf P cert feat fsh.ret) &&
        TypedBackward.isNatCoreRep (repOf P cert feat fsh.ret)
      let bodyOk := BigNatWholeProof.codeBigOk P cert feat fast fsh fd.body
      if paramsOk && retOk && bodyOk then none
      else some s!"f{f}(params={paramsOk},ret={retOk},body={bodyOk})"
    if !badFns.isEmpty then
      out := out ++ [s!"funBody/rep fails ({badFns.length}): {badFns.take 12}"]
    if plan.isEmpty then
      if !TypedBackward.noWordPrims P then out := out ++ ["emptyPlan:noWordPrims=false"]
      if !BigNatWholeProof.fastPtrMatch P cert feat plan fast then
        out := out ++ ["emptyPlan:fastPtrMatch=false"]
    return out

mutual

private def collectUnknownCalls (sigs : InlineFuseProof.FnSigs) : Lower.Expr → List String
  | .call nm targs xs =>
    let here :=
      if targs != some [] then [s!"{nm}<generic>"]
      else match sigs (Lower.qualifyName nm) with
        | some _ => []
        | none => [Lower.qualifyName nm]
    here ++ collectUnknownCallsList sigs xs
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => collectUnknownCallsList sigs xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _ | .project x _
  | .store x | .load x | .hint _ x _ | .neg x | .control _ x => collectUnknownCalls sigs x
  | .binary _ x y | .letValue _ x y => collectUnknownCalls sigs x ++ collectUnknownCalls sigs y
  | .matchValue s arms => collectUnknownCalls sigs s ++ collectUnknownCallsArms sigs arms
  | .literal _ | .var _ | .global _ _ => []
termination_by structural e => e

private def collectUnknownCallsList (sigs : InlineFuseProof.FnSigs) : List Lower.Expr → List String
  | [] => []
  | x :: xs => collectUnknownCalls sigs x ++ collectUnknownCallsList sigs xs
termination_by structural xs => xs

private def collectUnknownCallsArms (sigs : InlineFuseProof.FnSigs) :
    List (Lower.Pat × Lower.Expr) → List String
  | [] => []
  | (_, b) :: rest => collectUnknownCalls sigs b ++ collectUnknownCallsArms sigs rest
termination_by structural arms => arms

end

/-- Pinpoint the exact failing conjunct(s) and unknown library callees of
`InlineFuseProof.checkInlineFuseSideCond` on `(enums, fns)`. -/
def diagnoseInlineFuseSideCond (enums : List Aiur.Generic.EnumDecl) (fns : List Fn) : List String :=
  Id.run do
    let sigs := InlineFuseProof.fnSigsOf fns
    let mut out : List String := []
    if !decide ((fns.map (·.name)).Nodup) then out := out ++ ["fnNames.Nodup=false"]
    if !InlineFuseProof.u32SigsOkB fns then out := out ++ ["u32SigsOkB=false"]
    let mut tcFails : List String := []
    let mut shadowFails : List String := []
    let mut prefixFails : List String := []
    let mut litFails : List String := []
    let mut boundedFails : List String := []
    let mut unknownCallees : List String := []
    for f in fns do
      if !InlineFuseProof.fnSideCondOk sigs enums f then
        if !InlineFuseProof.tcCheck sigs enums f.params f.body f.result then
          tcFails := tcFails ++ [f.name]
          unknownCallees := unknownCallees ++ collectUnknownCalls sigs f.body
        if !InlineFuseProof.noLetShadowB (f.params.map Prod.fst) f.body then
          shadowFails := shadowFails ++ [f.name]
        if !decide (∀ v ∈ f.params.map Prod.fst, InlineFuseProof.startsInl v = false) ||
           !decide (∀ v ∈ InlineFuseProof.varOccs f.body ++ InlineFuseProof.boundVarsOf f.body,
             InlineFuseProof.startsInl v = false) then
          prefixFails := prefixFails ++ [f.name]
        if !InlineFuseProof.literalsBounded f.body then
          litFails := litFails ++ [f.name]
        if !InlineFuseProof.noInlinableInBoundedCalls f.body then
          boundedFails := boundedFails ++ [f.name]
    if !tcFails.isEmpty then
      let uniqUnknown := unknownCallees.eraseDups
      out := out ++ [s!"tcCheck fails ({tcFails.length}): {tcFails.take 10}; unknown/generic callees ({uniqUnknown.length}): {uniqUnknown.take 16}"]
    if !shadowFails.isEmpty then out := out ++ [s!"noLetShadow fails ({shadowFails.length}): {shadowFails.take 10}"]
    if !prefixFails.isEmpty then out := out ++ [s!"startsInl fails ({prefixFails.length}): {prefixFails.take 10}"]
    if !litFails.isEmpty then out := out ++ [s!"literalsBounded fails ({litFails.length}): {litFails.take 10}"]
    if !boundedFails.isEmpty then out := out ++ [s!"noInlinableInBoundedCalls fails ({boundedFails.length}): {boundedFails.take 10}"]
    return out

/-- Pinpoint the exact failing conjunct(s) of `InlineFuseNonVac.checkInlineFuseDriverExceptDynamic`. -/
def diagnoseInlineFuseDriverExceptDynamic
    (skip : List String) (sPruned : Aiur.Generic.Source Driver.F)
    (roots : List String) (lpOrig : TypedLower.LoweredProgram)
    (profileRows : Std.HashMap String Nat := {}) : List String :=
  Id.run do
    let enums := lpOrig.program.enums
    let fns := lpOrig.program.functions
    let extraSigs := InlineFuseProof.fnSigsOfSource sPruned
    let extraTrivial := extraSigs.filter fun e => !skip.contains e.1 && InlineFuseProof.isValOkTrivial enums e.2.2
    let fnsCore := InlineFuseNonVac.coreFns fns profileRows
    let fnsCoreAug := InlineFuseNonVac.coreFnsAug fns profileRows
    let coreNames := fnsCore.map (·.name)
    let vcNames := (InlineFuseNonVac.verbatimClosedFns fns profileRows).map (·.name)
    let inlNames := (InlineFuse.buildInlineMap fns (profileRows := profileRows)).map Prod.fst
    let optFull := InlineFuse.optimizeFns fns profileRows
    let sigsWith := InlineFuseProof.fnSigsOfWith extraTrivial fns
    let mut out : List String := [s!"counts: fns={fns.length}, fnsCore={fnsCore.length}, fnsCoreAug={fnsCoreAug.length}, vc={vcNames.length}, extraSigs={extraSigs.length}, extraTrivial={extraTrivial.length}"]
    if !skip.all (fun nm => !InlineFuseProof.isProgQName nm) then out := out ++ ["skipNonProg=false"]
    if !InlineFuseProof.checkInlineFuseSideCondExceptDynamic skip extraSigs enums fns then
      let extraFiltered := extraSigs.filter fun e => !skip.contains e.1
      let baseSigs := InlineFuseProof.fnSigsOf fns
      let badDyn := fns.filter fun f => !InlineFuseProof.fnSideCondOkDynamic extraFiltered baseSigs enums f
      let detail := (badDyn.take 3).map fun f =>
        let tc := InlineFuseProof.tcCheckWithExtra extraFiltered baseSigs enums f.params f.body f.result
        let ns := InlineFuseProof.noLetShadowB (f.params.map Prod.fst) f.body
        let lb := InlineFuseProof.literalsBounded f.body
        let nib := InlineFuseProof.noInlinableInBoundedCalls f.body
        s!"{f.name}(tc={tc},ns={ns},lb={lb},nib={nib},res={reprStr f.result})"
      out := out ++ [s!"dynSideCond=false ({badDyn.length}): {(badDyn.map (·.name)).take 10} detail={detail}"]
    if !checkTypedTier sPruned lpOrig.tier then out := out ++ ["checkTypedTier=false"]
    if !checkPrunedFunctions sPruned roots fns profileRows then out := out ++ ["checkPrunedFunctions=false"]
    if !checkOnlyPruned sPruned roots fns profileRows then out := out ++ ["checkOnlyPruned=false"]
    if !checkNoDollarCalls sPruned then out := out ++ ["checkNoDollarCalls=false"]
    if !checkNoCallsTo skip sPruned then out := out ++ ["checkNoCallsTo=false"]
    if !checkProgNonGeneric sPruned then out := out ++ ["checkProgNonGeneric=false"]
    if !checkNoDollarMaps sPruned then out := out ++ ["checkNoDollarMaps=false"]
    if !checkLibNoProgCallsExcept skip sPruned then out := out ++ ["checkLibNoProgCallsExcept=false"]
    if !InlineFuseProof.checkEmittedHelpersSelfContained sPruned fns then
      let fixedQNames := (fns.filter InlineFuseProof.isFixedHelperCheck).map fun f => qualified f.name
      let badH := (fns.filter fun f =>
        InlineFuseProof.isFixedHelperCheck f &&
        !((InlineFuseNonVac.progCalleesOf f.body).all fun c => fixedQNames.contains (qualified c))).map fun f =>
          let badC := (InlineFuseNonVac.progCalleesOf f.body).filter fun c => !fixedQNames.contains (qualified c)
          s!"{f.name}->{badC.take 4}"
      out := out ++ [s!"checkEmittedHelpersSelfContained=false (bad={badH.take 5})"]
    if !InlineFuseProof.checkInlineFuseSideCondExt extraTrivial enums fnsCoreAug then
      let sigsExt := InlineFuseProof.fnSigsOfExt enums extraTrivial fnsCoreAug
      let badCore := fnsCoreAug.filter fun f => !InlineFuseProof.fnSideCondOk sigsExt enums f
      out := out ++ [s!"coreSideCondExt=false ({badCore.length}): {(badCore.map (·.name)).take 10}"]
    if !checkHelpersSelfContained fnsCoreAug then out := out ++ ["coreHelpersSelfContained=false"]
    if !InlineFuseNonVac.checkCoreClosed fns fnsCore profileRows then out := out ++ ["checkCoreClosed=false"]
    if !InlineFuseNonVac.checkCoreOptAgrees fns fnsCore fnsCoreAug profileRows then out := out ++ ["checkCoreOptAgrees=false"]
    if !InlineFuseNonVac.checkVerbatimClosedOk fns profileRows then out := out ++ ["checkVerbatimClosedOk=false"]
    let badPass := fns.filter fun f =>
      !(coreNames.contains f.name ||
        (InlineFuseNonVac.isVerbatimUnderOptimizePre inlNames optFull f &&
          (InlineFuseProof.tcCheck sigsWith enums f.params f.body f.result ||
           (vcNames.contains f.name && InlineFuseProof.isValOkTrivial enums f.result))))
    if !badPass.isEmpty then
      out := out ++ [s!"passThrough=false ({badPass.length}): {(badPass.map (·.name)).take 10}"]
    return out

/-- Fail-closed FuelErase rejection gate: true iff Phase-1/Phase-2 pruning recorded zero
`extRejects` and zero `memRejects` (ensuring no fuel-erased SCC was silently aborted back to `BigNat`). -/
def checkFuelEraseNoExtRejects (l : Driver.TypedLinked) : Bool :=
  l.fuelErase.extRejects.isEmpty && l.fuelErase.memRejects.isEmpty

end CertifiedChecks

/-! ## Section 4: Formal Implication Theorem (`certifiedBuildChecks_implies_decidable_hyps`) -/

section SoundnessImplication

/-- Bundle of every decidable theorem hypothesis of `IxVMCertChain`'s unfused and fused
headlines formally discharged whenever `(evaluateCertifiedChecks ...).mandatoryOk = true`. -/
structure CertifiedDecidableHyps (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) (rootIdx : Nat) : Prop where
  /-- Zero unproved constant-fold edits: `l.firWork = l.firBase` literally. -/
  constFoldEq : l.firWork = l.firBase
  /-- All 4 certified Fir-to-Fir pass stages (`FuelErase`, `DeadFieldErase`, `PolyFunSpecialize`,
  `SplitFastpath`). -/
  firChain :
    FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firBase
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf
  /-- Decidable `BigNat` fragment predicate (`hbc`). -/
  bigCore : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true
  /-- Final prepared source passes `TypedWorld.checkTypedWorld`. -/
  typedWorldFinal : TypedWorld.checkTypedWorld l.prepared.environment.source l.lowered = true
  /-- `KernelPrim` world check when `bigNatPlan` is non-empty (`hKp`). -/
  kernelPrimWorld :
    l.bigNatPlan.isEmpty = false →
    KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true
  /-- Empty-plan empty-bindings guard (`hEmpty`). -/
  emptyBindings : l.bigNatPlan.isEmpty = true → l.boundFunIds = []
  /-- Entry wrappers are disjoint from `"IxVMIO::"` (`hskipIO`). -/
  skipNonIxVMIO :
    (match l.aliasSpec? with | some spec => [spec.entry] | none => []).all
      (fun nm => !isIxVMIOQName nm) = true
  /-- Exported root exists in `P0.exports`, exists in `P4` within `P4.size`, and is un-erased
  in `fuelPlan` (`hfun`, `hsz`, `hplan`, `hexp0`). -/
  rootInfo :
    ∃ root fd,
      l.firInput.exports[rootIdx]? = some root ∧
      root ∈ l.firInput.exports ∧
      l.firWork.fun? root = some fd ∧
      root < l.firWork.size ∧
      l.fuelErase.plan.get? root = none
  /-- Fused-pipeline decidable hypotheses (`hRunTier`, `hRunSub`, and full
  `InlineFuseDriverBridge.checkInlineFuseDriverExcept` including `skipNonProg`,
  `checkNoCallsTo skip`, `checkLibNoProgCallsExcept skip`, and `checkHelpersSelfContained`). -/
  inlineFuseHyps :
    inlineFuseEnabled = true →
    ∃ lpOrig,
      l.loweredRaw? = some lpOrig ∧
      let lpRun := l.loweredPreFuse?.getD l.lowered
      let skip := match l.aliasSpec? with | some spec => [spec.entry] | none => []
      let roots := [l.paramsEntryName?.getD (entryName 0)]
      lpRun.tier = lpOrig.tier ∧
      (∀ g ∈ lpOrig.program.functions,
        isUnboundFnName l.boundFunIds g.name → g ∈ lpRun.program.functions) ∧
      checkInlineFuseDriverExcept skip l.prepared.environment.source roots lpRun l.profileRows = true
  /-- Unfused-pipeline raw world check (`TypedWorld.checkTypedWorld s lpRaw`). -/
  unfusedHyps :
    inlineFuseEnabled = false →
    ∃ lpRaw,
      l.loweredRaw? = some lpRaw ∧
      TypedWorld.checkTypedWorld l.prepared.environment.source lpRaw = true
  /-- Structured-parameter (`--params-entry`) decidable hypotheses: `desc.matches`,
  `paramsBigRepClean`, and `hEntryMem` + `hR1`–`hR6` (fused) or `ParamsReadersWorld` (unfused). -/
  paramsHyps :
    ∀ desc, l.paramsDesc? = some desc →
    ∀ root, l.firInput.exports[rootIdx]? = some root →
      desc.matches l.firWork l.lowered.cert root = true ∧
      paramsBigRepClean l.firWork l.lowered.cert l.bigNatPlan desc root = true ∧
      (inlineFuseEnabled = true →
        let lpRun := l.loweredPreFuse?.getD l.lowered
        let entryLocal := l.paramsEntryName?.getD (entryName 0)
        ParamsEntry.paramsEntryFn desc entryLocal (funName root) ∈ lpRun.program.functions ∧
        WitnessIO.streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions ∧
        ParamsEntry.checkU32Fn ∈ lpRun.program.functions ∧
        ParamsEntry.readDigestFn desc ∈ lpRun.program.functions ∧
        ParamsEntry.readKeyedBytesFn desc ∈ lpRun.program.functions ∧
        ParamsEntry.readKeyedTagsFn desc ∈ lpRun.program.functions ∧
        ParamsEntry.readParamsFn desc ∈ lpRun.program.functions) ∧
      (inlineFuseEnabled = false →
        ParamsEntry.ParamsReadersWorld l.prepared.environment.source.world desc)

/-- **Soundness of the `--certified-build` boolean gate (`certifiedBuildChecks_implies_decidable_hyps`, `H9`)**:
passing `(evaluateCertifiedChecks l fuelEraseMin inlineFuseEnabled rootIdx).mandatoryOk = true`
formally proves every decidable compiler, Fir-chain, linker (`hRunTier`/`hRunSub`),
`checkInlineFuseDriverExcept`, root, and `ParamsEntry` hypothesis in `CertifiedDecidableHyps`. -/
theorem certifiedBuildChecks_implies_decidable_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) (rootIdx : Nat)
    (h : (evaluateCertifiedChecks l fuelEraseMin inlineFuseEnabled rootIdx).mandatoryOk = true) :
    CertifiedDecidableHyps l fuelEraseMin inlineFuseEnabled rootIdx := by
  unfold CertifiedChecksReport.mandatoryOk evaluateCertifiedChecks at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoCF, hFuel⟩, hDead⟩, hPoly⟩, hSplit⟩, hBC⟩, _hWR⟩, hTWFinal⟩,
    hKpB⟩, hEmptyB⟩, hP4Root⟩, hSkipNP⟩, hSkipIO⟩, hNoCallsSkip⟩, hTierPre⟩, hNoDolC⟩, hProgNG⟩,
    hNoDolM⟩, hLibExc⟩, hFuseBranch⟩, hParamsBranch⟩ := h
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
  refine
    { constFoldEq := hCF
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
      rootInfo := checkP4Root_sound hP4Root
      inlineFuseHyps := fun hIF => by
        simp only [hIF, ↓reduceIte] at hFuseBranch
        simp only [Bool.and_eq_true] at hFuseBranch
        obtain ⟨⟨⟨⟨⟨hTierEq, hSubB⟩, hSC⟩, hPruned⟩, hOnly⟩, hHelp⟩ := hFuseBranch
        cases hRaw : l.loweredRaw? with
        | none => rw [hRaw] at hTierEq; cases hTierEq
        | some lpOrig =>
          rw [hRaw] at hTierEq hSubB
          refine ⟨lpOrig, rfl, beq_iff_eq.mp hTierEq, LinkPasses.runSub_of_checkRunSub hSubB, ?_⟩
          simp only [checkInlineFuseDriverExcept, Bool.and_eq_true]
          exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSkipNP, hSC⟩, hTierPre⟩, hPruned⟩, hOnly⟩, hNoDolC⟩, hNoCallsSkip⟩,
            hProgNG⟩, hNoDolM⟩, hLibExc⟩, hHelp⟩
      unfusedHyps := fun hNIF => by
        rw [hNIF] at hFuseBranch
        simp only [Bool.false_eq_true, ↓reduceIte] at hFuseBranch
        cases hRaw : l.loweredRaw? with
        | none => rw [hRaw] at hFuseBranch; cases hFuseBranch
        | some lpRaw =>
          rw [hRaw] at hFuseBranch
          exact ⟨lpRaw, rfl, hFuseBranch⟩
      paramsHyps := fun desc hDesc root hRoot => by
        rw [hDesc, hRoot] at hParamsBranch
        simp only [Option.isSome_some, Bool.not_true, Bool.false_or, Bool.and_eq_true] at hParamsBranch
        obtain ⟨⟨hMatch, hClean⟩, hFnsOrR⟩ := hParamsBranch
        refine ⟨hMatch, hClean, fun hIF => ?_, fun hNIF => ?_⟩
        · simp only [hIF, ↓reduceIte] at hFnsOrR
          exact checkParamsFnsMem_sound hFnsOrR
        · rw [hNIF] at hFnsOrR
          simp only [Bool.false_eq_true, ↓reduceIte] at hFnsOrR
          exact ParamsEntry.paramsReadersWorld_of_check hFnsOrR }

end SoundnessImplication

/-! ## Section 4b: Certified Cutover Gate (`BigLoweredWorld`, Entry/Alias World & `PureVerify` Wiring) -/

section S6CutoverGate

/-- Check that every unbound function in `lpOrig.program.functions` matches `World.checkFunction s`. -/
def checkUnboundWorldFunctions {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) (lpOrig : TypedLower.LoweredProgram)
    (boundFids : List FunId) : Bool :=
  lpOrig.program.functions.all fun g =>
    !LinkPasses.isUnboundFnNameB boundFids g.name || World.checkFunction s g

/-- Complete decidable unfused `BigLoweredWorld` check supporting bound intrinsics
(`boundFids ≠ []`, e.g. `blake3.hash_words` / `ixvm.prim.*` / `ixvm.bytes.*`):
verifies `checkTypedTier s lpOrig.tier`, `checkKernelPrimWorld s` (when `plan` is non-empty),
and `World.checkFunction s g` on every unbound function `g ∈ lpOrig.program.functions`. -/
def checkUnfusedBigLoweredWorld {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) (lpOrig : TypedLower.LoweredProgram)
    (plan : BigNatPlan) (boundFids : List FunId) : Bool :=
  checkTypedTier s lpOrig.tier &&
  (plan.isEmpty || KernelPrimSpec.checkKernelPrimWorld s) &&
  checkUnboundWorldFunctions s lpOrig boundFids

/-- **Soundness of `checkUnfusedBigLoweredWorld`**: directly constructs
`BigNatWholeProof.BigLoweredWorld P cert sched lp plan s.world boundFids` for any
unfused certified build (with empty or non-empty bound intrinsics). -/
theorem bigLoweredWorld_of_checkUnfused {F : Type} [Field F] [DecidableEq F]
    (fc : TypedGadgets.FieldCompatible64 F)
    {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan} {boundFids : List FunId}
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched true profileRows = .ok (lp, plan))
    (s : Generic.Source F)
    (hchk : checkUnfusedBigLoweredWorld s lp plan boundFids = true) :
    BigNatWholeProof.BigLoweredWorld P cert sched lp plan s.world boundFids := by
  simp only [checkUnfusedBigLoweredWorld, checkUnboundWorldFunctions, Bool.and_eq_true] at hchk
  obtain ⟨⟨htables, hKpB⟩, hfuncs⟩ := hchk
  have hall : ∀ g ∈ lp.program.functions,
      (!LinkPasses.isUnboundFnNameB boundFids g.name || World.checkFunction s g) = true :=
    List.all_eq_true.mp hfuncs
  refine ⟨⟨_, hlow⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro hne
    cases ht : lp.tier with
    | none => exact False.elim (hne ht)
    | byte256 =>
      rw [ht] at htables
      simp only [checkTypedTier] at htables
      exact TypedGadgets.byteCheckSpec_false_of_check htables
    | u32 =>
      rw [ht] at htables
      simp only [checkTypedTier, Bool.and_eq_true] at htables
      exact (TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1 htables.2).u8_from_fields
    | u64 =>
      rw [ht] at htables
      simp only [checkTypedTier, Bool.and_eq_true] at htables
      exact TypedGadgets.byteCheckSpec_true_of_u64LibraryWorld
        (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htables.1.1) htables.2)
  · intro hu64
    rw [hu64] at htables
    simp only [checkTypedTier, Bool.and_eq_true] at htables
    exact Gadgets.U64Contracts.ofLibraryWorld
      (World.u64LibraryWorld_of_check s (World.u8TablesMatch_of_check htables.1.1) htables.2)
      fc.toFieldCompatible
  · intro hu64
    rw [hu64] at htables
    simp only [checkTypedTier, Bool.and_eq_true] at htables
    exact TypedWorld.u32Contracts_of_check fc.toU32Compatible htables.1.1 htables.1.2
  · intro hne
    rw [hne, Bool.false_or] at hKpB
    exact KernelPrimSpec.KernelPrimContracts.ofCheck fc.toFieldCompatible hKpB
  · intro g hg hunb
    have hgb := hall g hg
    rw [LinkPasses.isUnboundFnNameB_of_prop hunb, Bool.not_true, Bool.false_or] at hgb
    obtain ⟨f, hfind, htp, hparams, hbody⟩ := World.checkFunction_sound hgb
    have hnoDollar : (qualified g.name).toList.head? ≠ some '$' := by
      simp [qualified, Lower.moduleName]
    have hwf := Gadgets.worldHasFn_of_findFunction? s hnoDollar hfind htp
    rwa [hparams, hbody] at hwf

/-- Check that `Prog::<entryLocal>` in `s` equals `ParamsEntry.paramsEntryFn desc entryLocal (funName root)`. -/
def checkParamsEntryFnWorld {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) (desc : ParamsEntry.ParamsDesc)
    (entryLocal : String) (root : FunId) : Bool :=
  World.checkFunction s (ParamsEntry.paramsEntryFn desc entryLocal (funName root))

/-- Soundness of `checkParamsEntryFnWorld` (`hentry`). -/
theorem paramsEntryFnWorld_of_check {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} {desc : ParamsEntry.ParamsDesc}
    {entryLocal : String} {root : FunId}
    (h : checkParamsEntryFnWorld s desc entryLocal root = true) :
    Gadgets.WorldHasFn s.world (qualified entryLocal) ParamsEntry.paramsEntryParamNames
      (Lower.qualifyExprF F (ParamsEntry.paramsEntryBody desc (funName root))) := by
  obtain ⟨f, hfind, htp, hparams, hbody⟩ := World.checkFunction_sound h
  have hnoDollar : (qualified entryLocal).toList.head? ≠ some '$' := by
    simp [qualified, Lower.moduleName]
  have hwf := Gadgets.worldHasFn_of_findFunction? s hnoDollar hfind htp
  have hpEq : (ParamsEntry.paramsEntryFn desc entryLocal (funName root)).params.map Prod.fst =
      ParamsEntry.paramsEntryParamNames := rfl
  rw [hparams, hpEq, hbody] at hwf
  exact hwf

/-- Check that an optional passthrough alias wrapper (`spec.entry`, e.g. `"IxVM::verify_claim"`)
exists in `s` with non-`$` name, zero type parameters, `ParamsEntry.paramsEntryParamNames`, and
exact passthrough body `.call (qualified entryLocal) (some []) (paramsEntryParamNames.map .var)`. -/
def checkParamsAliasWorld {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) (aliasSpec? : Option CompressionIntrinsics.AliasSpec)
    (entryLocal : String) : Bool :=
  match aliasSpec? with
  | none => true
  | some spec =>
    (spec.entry.toList.head? != some '$') &&
    match s.program.findFunction? spec.entry with
    | some f =>
      f.typeParams.isEmpty &&
      (f.params.map Prod.fst == ParamsEntry.paramsEntryParamNames) &&
      (f.body == .call (qualified entryLocal) (some [])
        (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := F))))
    | none => false

/-- Soundness of `checkParamsAliasWorld` (`hAlias`). -/
theorem paramsAliasWorld_of_check {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} {spec : CompressionIntrinsics.AliasSpec} {entryLocal : String}
    (h : checkParamsAliasWorld s (some spec) entryLocal = true) :
    Gadgets.WorldHasFn s.world spec.entry ParamsEntry.paramsEntryParamNames
      (.call (qualified entryLocal) (some [])
        (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := F)))) := by
  unfold checkParamsAliasWorld at h
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact World.worldHasFn_of_check s h.1 h.2

/-- Strict version of `checkParamsAliasWorld`: REQUIRES `aliasSpec? = some spec` (refuses `none`),
non-`$` name, zero type params, `ParamsEntry.paramsEntryParamNames`, and exact passthrough body
`.call (qualified entryLocal) (some []) (paramsEntryParamNames.map .var)`. -/
def checkParamsAliasWorldStrict {F : Type} [Field F] [DecidableEq F]
    (s : Generic.Source F) (aliasSpec? : Option CompressionIntrinsics.AliasSpec)
    (entryLocal : String) : Bool :=
  match aliasSpec? with
  | none => false
  | some spec => checkParamsAliasWorld s (some spec) entryLocal

/-- Soundness of `checkParamsAliasWorldStrict`: guarantees `aliasSpec? = some spec` AND `hAlias`. -/
theorem paramsAliasWorldStrict_of_check {F : Type} [Field F] [DecidableEq F]
    {s : Generic.Source F} {aliasSpec? : Option CompressionIntrinsics.AliasSpec} {entryLocal : String}
    (h : checkParamsAliasWorldStrict s aliasSpec? entryLocal = true) :
    ∃ spec, aliasSpec? = some spec ∧
      Gadgets.WorldHasFn s.world spec.entry ParamsEntry.paramsEntryParamNames
        (.call (qualified entryLocal) (some [])
          (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := F)))) := by
  cases aliasSpec? with
  | none => cases h
  | some spec => exact ⟨spec, rfl, paramsAliasWorld_of_check h⟩

/-- Check that `l.aliasSpec? = some spec`, `spec.entry == l.entry`, and `l.prepared.find? l.entry`
selects an entry whose resolved name equals `l.entry`. -/
def checkAliasSelected (l : Driver.TypedLinked) : Bool :=
  match l.aliasSpec? with
  | none => false
  | some spec =>
    (spec.entry == l.entry) &&
    match l.prepared.find? l.entry with
    | some entry => entry.resolved.name == l.entry
    | none => false

/-- Soundness of `checkAliasSelected`: discharges `hAliasSpec`, `selected`, and `hEntryEq`. -/
theorem aliasSelected_of_check {l : Driver.TypedLinked}
    (h : checkAliasSelected l = true) :
    ∃ spec, l.aliasSpec? = some spec ∧ spec.entry = l.entry ∧
      ∃ entry, l.prepared.find? l.entry = some entry ∧ entry.resolved.name = l.entry := by
  unfold checkAliasSelected at h
  cases hSpec : l.aliasSpec? with
  | none => rw [hSpec] at h; cases h
  | some spec =>
    rw [hSpec] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hEqEntry, hFind⟩ := h
    cases hSel : l.prepared.find? l.entry with
    | none => rw [hSel] at hFind; cases hFind
    | some entry =>
      rw [hSel] at hFind
      exact ⟨spec, rfl, hEqEntry, entry, rfl, beq_iff_eq.mp hFind⟩

/-- Canonical 64-byte `B2M16` content-addressed Ixon hash of `IxCCAiur.IxVM.verify`
(Ix 0.6.0 native 64-byte `B2M16` + certified `b2m16.compress64`/`pack16_mod` intrinsics). -/
def canonicalIxvmVerifyRootAddressHex : String :=
  "d7aa6384a0e95092c18a314607a4aa73b41c24eb201891a642271972ea80362b1b88c10a200d1b7872376bd0edff3725d89d2e2a70c1c04f2a53113fd2cc067e"

/-- Parsed canonical content-addressed Ixon `Address` of `IxCCAiur.IxVM.verify`. -/
def canonicalIxvmVerifyRootAddress : IxCC.Ixon.Address :=
  (IxCC.Ixon.Address.fromString canonicalIxvmVerifyRootAddressHex).getD default

/-- Canonical count of audited certified bindings in `tools/ixvm-c.certified-bindings.json`
(29 non-BLAKE3 primitives; all legacy 32-byte BLAKE3 intrinsics retired and unpinned). -/
def canonicalIxvmAllowlistCount : Nat := 29

/-- Canonical 64-byte `B2M16` digest of `tools/ixvm-c.certified-bindings.json`. -/
def canonicalIxvmAllowlistDigestHex : String :=
  "d1f4e8ce82eba4f3319554964f48d8bcb404b9a768bd26311bcfd94462fa9cc66248be5b9c5cf44308e66064f65812e6d64c122e01c59c9e689c105b21ec23bd"

/-- Canonical 64-byte `B2M16` content-addressed Ixon hash for each audited certified binding
(exact 27 non-BLAKE3 hashes from `tools/ixvm-c.certified-bindings.json`). All legacy 32-byte
BLAKE3 intrinsics (`.blake3Hash`, `.blake3HashWords`, `.blake3HashLeaf33`, `.blake3HashNode65`,
`.bytesDigestToStream`) are unpinned (`none`) and fail closed under `--certified-build`. -/
def certifiedBindingCanonicalAddressHex? : CertifiedBindings23.CertifiedBindingKind → Option String
  | .blake3Hash          => none
  | .blake3HashWords     => none
  | .blake3HashLeaf33    => none
  | .blake3HashNode65    => none
  | .bytesDigestWordsEq  => some "b9468a2a59670de6aefbccfc0a07b0d37ae127249668f02250a7648defd27c85ec23ead917088a8303820a6c047a17c414c22c710d23d038b6a4e5a3f773fd5c"
  | .bytesByteCrumbs4    => some "a240bb566a7ce503d992e1fcc2b428b4e97c0986d8a863b018a68bff132acdd76c405ccc54ff169b7fc9dc76fe172bc4c48f2776efd45dc351e59bcb9bfd21a5"
  | .primIntNeg          => some "06bb4c30e9c3054bbebd9eaca8648d8ec2603ef0d045921a0d21b5384a79990b3de07217dd5385add7fbb17df66894295e2e2560d2c45ba83bac908c1f484de9"
  | .primIntNatAbs       => some "53bfa1784738c618127b2c6f18e5110625076c668019130f429f69d39d8ace22cf1195076fb0428cdabaa6f968e4a969c22198805a0d5f49ad03edfe840ae3f0"
  | .primIntAdd          => some "8a524ea28b49e3401adde170715b1823fd365aa32a269ef9646b24490c87159eb98803d9110aa989a9177618d614da2cecb8c25728cbdc0fd31007cdc82ee8af"
  | .primIntSub          => some "2fb664d574e2e998f4ddb3f5fa30fe3fcecf3116cc94fcf4b2964080f499f0bcb74f5d9bfccab9f1c57478100682d1dc3073fe8196bb8433cdf180a2de04e1c7"
  | .primIntMul          => some "bccda407c8e53a37745f561d001494db62e08ba2e5f8bf8a729dd23df89e778a634f103672fb2a047e5c9fd37f359adf8d488057b3e7e3d610ace7fbf68b4ce7"
  | .primIntEdiv         => some "681de7f02d8b1621bf5a693bedaadc18fb5930f5a8b3c227137813bca7910775a04faf83e4aba5d3eb4dffefcae70720efc0ba87d1ff2c83786d8124799414bb"
  | .primIntEmod         => some "fddc5d61a6631fe9b46c854c9d693a7db2733fe6af4bc0dcf22a70e33349312bff57bd9c0b03f5b7887f39e3908f8ca72b3c14711bf4c7f9a6e93a0a5921b4e7"
  | .primIntBdiv         => some "65a74905f9368107acc9b0bae7a51c571c478debbf81c2bf78b3c98cc555797d2b5175a3078070ccfcc3943d8cf7fb23ff4ed1cf43bde45f0e2949a27e460778"
  | .primIntBmod         => some "90b5e31e3d3ee39d444c69aa4a8f875938012da18da3fe3df918f0727d5ce3763cedd092594bc5bb8312e10fa97226a6c8018f85b5ae477852d570cd552ae699"
  | .primIntPow          => some "2dea61eb63d4787572037889c4f20c3c4f0745c6129fe66d6f56e1a9b603cde350da40cec0beb4bb5c358439915856cc6eb98435ec43359fd137e7338db9a981"
  | .primBitVecToNat     => some "64ff31f3e649ad86f4bb95ea135c48e7f922291fa612d2d783b7082f95042847f61dde5bb18bfa19d5bd9b3b82c07d1fd5c1412dfda86172971d14fa8bd29131"
  | .primBitVecUlt       => some "7516e77b16d872f1b1c3815a7cf3f214373ccf4fe820901f9f3818366e07f08abd203612957c555ab86aa75ad5daa129bebf94cf7802974f2f98f641f141f294"
  | .primStrEq           => some "223dac7f5da5628d763c9d8d252edfc4ce348910dd1d939ebdbfc10186324660b8cbc0f3432c14d071c61506dfe04e63951f466f062bdd48601f17df99dc7dec"
  | .primStrAppend       => some "9053c89a19a1aa1747f7ca9c5aac1c7619e34a16e5281e5d60120007bcbaa334f4aa4b2d97853a9d50a46c113804db6639e0702b0aa838c31900f0a15ad238df"
  | .primStrByteSize     => some "0eab8ca1b76f67cf7b0cc7998f7d704ee9ef5ab108176c386ca09122545c5f845d60b6b0c1939183c79526a5b938bae735d12fac43f1eefa67a71caba58e6e4a"
  | .primStrLastChar     => some "ad2aadf83fa2290792d99d48e5c3aa1c9a8bb9ea1b3806738e6e5ce858696c98e1e014688d0062a5255c0bbd373f9bbbb6cea131eba8b6e89afd61cc7f589bcc"
  | .primStrUtf8Encode   => some "a9aa2321abb26808fbadb52eaf35d30c9ec864a71a20dee628b0c2591b07bd69e580b8472c333b9daf63a3b316163bb9040951e770da202823d3f61898aec6ab"
  | .bytesDigestToStream => none
  | .bytesPrependDigest  => some "4488d0626511b401cde7c63bb461af765d7afae71f9bc8d18f9d11b26b562882165cee6cebea33bd4a26ede69f95e7ea3b307c9af087691bbc1dc1ebfeec54ce"
  | .codecReadTag0       => some "8825b19c60ca9882c3250df5188df8322b9400969af0ebd335e2c1efe4ddbd5aa9dfaaa1b1b305c023b461d33bfeaec921c74b9ba4aff0d62845ab14b2da61c1"
  | .codecReadTag2       => some "6e98a12eaa9f2ce7b7d590f7fc88506c8734100d6d0634610e910b922b05ed442f7797e15cc340856e28cf1198dedb65609c16c8a43fc38dcaba61fd4e274e28"
  | .codecReadTag4       => some "4f1811e9d187bd693dbd1e75672c19179e4ee69d0c5f6459eb4e076311158a98753782a5460d48b39b4d39b47210415b117a44ea4103fe5f84bc8581ca1faa7f"
  | .codecReadAddr32     => some "e85b7b9345404372ff8773e5476030f03d53c60adecb2f1ee99e7e9ff89f2e2b5ee96f612cc4cd03b2c6282fdb686b2484a79a566eeaa3bb7856a6a0f047e5c8"
  | .codecReadBytesSlice => some "2653a423112e8e970ee825aee9835ef8390ee6b51a294fe104a906dc8e0db95025bc39e54da5af5d70eafe49701cd3ea34eb71c28f02a5c79cd8b6da8351fcb0"
  | .codecSkipBytesN     => some "cfee3d1edbfc7c1115c4af59d21eaec1797e159e99a52d3f2f7b4f486dd87139444cc3edfd87108acd7e3c68e550624c1fa4a27de3015f87673689b589da7b41"
  | .codecWriteU32Le     => some "20e17ec50f5556329e5ad4d666740a66cf863a7a42c3ae2496da495e0e9576f1481955588e52e714486e5afd5c60830dd0ca011e099ce4bc9b5734a8f3756ae0"
  | .b2m16Compress64     => some "33c4957f7892a6f1bb9a0b9a015d9259b9a272504d54a94d3159ee642997d1e4d331a5acc0657139b8e86fa6ce653c0855d5f2726e87b978e0558e89fc0f8cbb"
  | .bytesPack16Mod      => some "11961bbd99057ad861ec9c31b21b488feafbc8dbd2675c480a822a5a14e40fd021a320ed1835eaf56d9061c0e8735fff2d19f4a8fd35e16ebb05c42dbf26ee20"

/-- Parsed canonical content-addressed Ixon `Address` for each audited certified binding
(`none` for unpinned `.blake3Hash`). -/
def certifiedBindingCanonicalAddress?
    (k : CertifiedBindings23.CertifiedBindingKind) : Option IxCC.Ixon.Address :=
  (certifiedBindingCanonicalAddressHex? k).bind IxCC.Ixon.Address.fromString

/-- True iff `addr` equals the canonical compiled-in content-addressed Ixon hash of `k`
(fail-closed `false` for unpinned `.blake3Hash`). -/
def isCanonicalCertifiedBindingPin (addr : IxCC.Ixon.Address)
    (k : CertifiedBindings23.CertifiedBindingKind) : Bool :=
  certifiedBindingCanonicalAddress? k == some addr

theorem isCanonicalCertifiedBindingPin_iff (addr : IxCC.Ixon.Address)
    (k : CertifiedBindings23.CertifiedBindingKind) :
    isCanonicalCertifiedBindingPin addr k = true ↔
      certifiedBindingCanonicalAddress? k = some addr := by
  unfold isCanonicalCertifiedBindingPin
  exact beq_iff_eq

#guard (IxCC.Ixon.Address.fromString canonicalIxvmVerifyRootAddressHex).isSome
#guard canonicalIxvmVerifyRootAddress.toHex == canonicalIxvmVerifyRootAddressHex
#guard (IxCC.Ixon.Address.fromString canonicalIxvmAllowlistDigestHex).isSome
#guard certifiedBindingCanonicalAddress? .blake3Hash == none
#guard
  let parsed := CertifiedBindings23.all34CertifiedBindings.filterMap certifiedBindingCanonicalAddress?
  parsed.length == canonicalIxvmAllowlistCount &&
  parsed.eraseDups.length == canonicalIxvmAllowlistCount &&
  CertifiedBindings23.all34CertifiedBindings.all fun k =>
    match certifiedBindingCanonicalAddressHex? k, certifiedBindingCanonicalAddress? k with
    | none, none => true
    | some hex, some a => a.toHex == hex
    | _, _ => false

/-- Expected canonical certified verifier root name. -/
def expectedCertifiedRootName : String := "IxCCAiur.IxVM.verify"

/-- Allowlist of audited `--params-entry` 9-argument verifier roots permitted for
`--certified-build --params-entry` cutover checks (`IxVM.verify` and the 4 pure
`IxCCAiur.Frontend` verifiers). -/
def certifiedCutoverRootAllowlist : List String :=
  [ expectedCertifiedRootName
  , "IxCCAiur.Frontend.verifyParsePure"
  , "IxCCAiur.Frontend.verifyElabPure"
  , "IxCCAiur.Frontend.verifyElabStxPure"
  , "IxCCAiur.Frontend.verifyElabIxonLitePure" ]

/-- Resolve the expected root name for `evaluateCertifiedCutoverChecks` from `--root`.
Only exact names in `certifiedCutoverRootAllowlist` are permitted; any other `--root`
(including arbitrary `NAME=ADDR` aliases) falls back to `expectedCertifiedRootName` so
`checkFrontPureVerifyRootName` fails closed. -/
def resolveCertifiedCutoverRoot (rootFlag? : Option String) : String :=
  match rootFlag? with
  | some r =>
    if certifiedCutoverRootAllowlist.contains r then r
    else expectedCertifiedRootName
  | none => expectedCertifiedRootName

/-- Resolve the expected content-addressed Ixon root address for cutover verification
(Wave 18 Finding 47):
- If an explicit `--expected-root-address` (`some expAddr`) is supplied, require `expAddr`;
- Otherwise default `IxCCAiur.IxVM.verify` to `some canonicalIxvmVerifyRootAddress`;
- Otherwise (any non-default cutover root without an explicit `--expected-root-address`) return
  `none` so `checkFrontPureVerifyRootAddress` fails closed. -/
def resolveExpectedCutoverRootAddress (expectedRootName : String)
    (expectedRootAddr? : Option IxCC.Ixon.Address := none) : Option IxCC.Ixon.Address :=
  match expectedRootAddr? with
  | some expAddr => some expAddr
  | none =>
    if expectedRootName == expectedCertifiedRootName then
      some canonicalIxvmVerifyRootAddress
    else
      none

/-- Primary content-addressed root identity check on `(env, src)` (Wave 18 Finding 47):
fails closed on `expectedRootAddr? = none`; otherwise verifies `src.roots[rootIdx]? = some (rootAddr, srcRoot)`,
`rootAddr == expAddr`, `src.lookup expAddr == some srcRoot`, and `env.consts.contains expAddr`. -/
def checkSrcEnvRootAddress (env : IxCC.Ixon.V3.Env) (src : IxCC.Src.Program) (rootIdx : Nat)
    (expectedRootAddr? : Option IxCC.Ixon.Address) : Bool :=
  match expectedRootAddr? with
  | none => false
  | some expAddr =>
    match src.roots[rootIdx]? with
    | some (rootAddr, srcRoot) =>
      (rootAddr == expAddr) &&
      (src.lookup expAddr == some srcRoot) &&
      env.consts.contains expAddr
    | none => false

/-- Primary content-addressed root identity check on `Driver.Front` (Wave 18 Finding 47):
fails closed on `expectedRootAddr? = none`, never relying on unauthenticated `.ixe` §4/§5
name metadata. -/
def checkFrontPureVerifyRootAddress (fr : Driver.Front) (rootIdx : Nat)
    (expectedRootAddr? : Option IxCC.Ixon.Address) : Bool :=
  checkSrcEnvRootAddress fr.input.env fr.levels.src rootIdx expectedRootAddr?

theorem checkFrontPureVerifyRootAddress_sound {fr : Driver.Front} {rootIdx : Nat}
    {expectedRootAddr? : Option IxCC.Ixon.Address}
    (h : checkFrontPureVerifyRootAddress fr rootIdx expectedRootAddr? = true) :
    ∃ expAddr srcRoot,
      expectedRootAddr? = some expAddr ∧
      fr.levels.src.roots[rootIdx]? = some (expAddr, srcRoot) ∧
      fr.levels.src.lookup expAddr = some srcRoot ∧
      fr.input.env.consts.contains expAddr = true := by
  unfold checkFrontPureVerifyRootAddress checkSrcEnvRootAddress at h
  cases expectedRootAddr? with
  | none => cases h
  | some expAddr =>
    dsimp only at h
    cases hRoot : fr.levels.src.roots[rootIdx]? with
    | none => rw [hRoot] at h; cases h
    | some rs =>
      rcases rs with ⟨rootAddr, srcRoot⟩
      rw [hRoot] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨hAddr, hLook⟩, hConst⟩ := h
      subst hAddr
      exact ⟨rootAddr, srcRoot, rfl, rfl, hLook, hConst⟩

/-- Full root identity check on `(env, names, src)` (Wave 18 Finding 47):
enforces content-addressed `checkSrcEnvRootAddress` FIRST (against
`resolveExpectedCutoverRootAddress expectedRootName expectedRootAddr?`), keeping `.ixe` §4/§5
name metadata matching as secondary defense-in-depth only. -/
def checkSrcEnvRootIdentity (env : IxCC.Ixon.V3.Env) (names : List String) (src : IxCC.Src.Program)
    (rootIdx : Nat) (expectedRootName : String := expectedCertifiedRootName)
    (expectedRootAddr? : Option IxCC.Ixon.Address := none) : Bool :=
  let effExpectedAddr? := resolveExpectedCutoverRootAddress expectedRootName expectedRootAddr?
  checkSrcEnvRootAddress env src rootIdx effExpectedAddr? &&
  (names[rootIdx]? == some expectedRootName) &&
  match (IxCC.Src.AutoHints.extractNamedMap env).toOption with
  | none => false
  | some named =>
    match named[expectedRootName]?, src.roots[rootIdx]? with
    | some verifyAddr, some (rootAddr, srcRoot) =>
      (rootAddr == verifyAddr) && (src.lookup verifyAddr == some srcRoot)
    | _, _ => false

/-- Check that root `rootIdx` of `fr` matches its canonical content-addressed Ixon root hash
(`checkFrontPureVerifyRootAddress`, defaulting `"IxCCAiur.IxVM.verify"` to
`canonicalIxvmVerifyRootAddress` and failing closed on non-default roots without
`expectedRootAddr?`), with `.ixe` §4/§5 name matching as secondary defense-in-depth. -/
def checkFrontPureVerifyRootName (fr : Driver.Front) (rootIdx : Nat)
    (expectedRootName : String := expectedCertifiedRootName)
    (expectedRootAddr? : Option IxCC.Ixon.Address := none) : Bool :=
  checkSrcEnvRootIdentity fr.input.env fr.input.names fr.levels.src rootIdx
    expectedRootName expectedRootAddr?

theorem checkFrontPureVerifyRootName_sound {fr : Driver.Front} {rootIdx : Nat}
    {expectedRootName : String} {expectedRootAddr? : Option IxCC.Ixon.Address}
    (h : checkFrontPureVerifyRootName fr rootIdx expectedRootName expectedRootAddr? = true) :
    ∃ expAddr srcRoot,
      resolveExpectedCutoverRootAddress expectedRootName expectedRootAddr? = some expAddr ∧
      fr.levels.src.roots[rootIdx]? = some (expAddr, srcRoot) ∧
      fr.levels.src.lookup expAddr = some srcRoot ∧
      fr.input.env.consts.contains expAddr = true := by
  unfold checkFrontPureVerifyRootName checkSrcEnvRootIdentity at h
  simp only [Bool.and_eq_true] at h
  exact checkFrontPureVerifyRootAddress_sound h.1.1

theorem checkFrontPureVerifyRootName_nonDefault_none_false {fr : Driver.Front} {rootIdx : Nat}
    {expectedRootName : String} (hne : expectedRootName ≠ expectedCertifiedRootName) :
    checkFrontPureVerifyRootName fr rootIdx expectedRootName none = false := by
  unfold checkFrontPureVerifyRootName checkSrcEnvRootIdentity resolveExpectedCutoverRootAddress
    checkSrcEnvRootAddress
  have hbeq : (expectedRootName == expectedCertifiedRootName) = false :=
    beq_false_of_ne hne
  simp [hbeq]

/-- Automatically extract the 7 `VerifyParams` source constructor CIds directly from `(env, src)`
via the `.ixe` §4 name table (`IxCC.Src.AutoHints.extractNamedMap`). -/
def FrontPureVerifyCIds.ofEnvSrc? (env : IxCC.Ixon.V3.Env) (src : IxCC.Src.Program) :
    Option FrontPureVerifyCIds := do
  let named ← (IxCC.Src.AutoHints.extractNamedMap env).toOption
  let lookup (nm : String) : Option IxCC.Src.CId := do
    let addr ← named[nm]?
    src.lookup addr
  let byteListNil  ← lookup "IxCCAiur.IxVM.Wire.ByteList.nil"
  let byteListCons ← lookup "IxCCAiur.IxVM.Wire.ByteList.cons"
  let digestMk     ← lookup "IxCCAiur.IxVM.Wire.DigestWords.mk"
  let listNil      ← lookup "List.nil"
  let listCons     ← lookup "List.cons"
  let prodMk       ← lookup "Prod.mk"
  let paramsMk     ← lookup "IxCCAiur.IxVM.VerifyParams.mk"
  pure { byteListNil, byteListCons, digestMk, listNil, listCons, prodMk, paramsMk }

/-- Check that `front.src.roots[rootIdx]? = some (_, srcRoot)` with declared arity `9`
(mirrors `Translate.pureVerifyRootArityOk`). -/
def checkFrontPureVerifyArity (front : IxCC.Recheck.FrontFir)
    (rootIdx : Nat) (srcRoot : IxCC.Src.CId) : Bool :=
  match front.src.roots[rootIdx]? with
  | some (_, c) => decide (c = srcRoot ∧ IxCC.Recheck.declaredParams front.src srcRoot = some 9)
  | none => false

/-- Check all 7 `VerifyParams` source constructors on `front`
(mirrors `Translate.pureVerifyFrontCtorsOk`). -/
def checkFrontPureVerifyCtors (front : IxCC.Recheck.FrontFir)
    (cids : FrontPureVerifyCIds) : Bool :=
  checkFrontCtorOk front cids.byteListNil 0 &&
  checkFrontCtorOk front cids.byteListCons 2 &&
  checkFrontCtorOk front cids.digestMk 8 &&
  checkFrontCtorOk front cids.listNil 0 &&
  checkFrontCtorOk front cids.listCons 2 &&
  checkFrontCtorOk front cids.prodMk 2 &&
  checkFrontCtorOk front cids.paramsMk 7

/-- Check one constructor's `front.fir.ctors` entry against `ParamsEntry.ctorInfoAt P4 idx`
(mirrors `Translate.ctorFirToP4Ok`). -/
def checkFrontCtorFirToP4 (front : IxCC.Recheck.FrontFir) (P4 : Program)
    (c : IxCC.Src.CId) (idx : Nat) : Bool :=
  let I := IxCC.Lam.Erase.Input.ofProgram front.src front.checked
  match IxCC.Fir.CtorInfo.ofKey front.fir.ctors (I.ctorKey c) with
  | some infoF => decide (infoF = ParamsEntry.ctorInfoAt P4 idx)
  | none => false

/-- Check all 10 `ParamsDesc` constructor indices on `front.fir`
(mirrors `Translate.pureVerifyFrontDescOk`). -/
def checkFrontPureVerifyDesc (front : IxCC.Recheck.FrontFir)
    (desc : ParamsEntry.ParamsDesc) (cids : FrontPureVerifyCIds) : Bool :=
  checkFrontCtorFirToP4 front front.fir cids.byteListNil desc.bytes.idxNil &&
  checkFrontCtorFirToP4 front front.fir cids.byteListCons desc.bytes.idxCons &&
  checkFrontCtorFirToP4 front front.fir cids.digestMk desc.digest.idxMk &&
  checkFrontCtorFirToP4 front front.fir cids.prodMk desc.bytesPair.idxMk &&
  checkFrontCtorFirToP4 front front.fir cids.listNil desc.bytesList.idxNil &&
  checkFrontCtorFirToP4 front front.fir cids.listCons desc.bytesList.idxCons &&
  checkFrontCtorFirToP4 front front.fir cids.prodMk desc.tagsPair.idxMk &&
  checkFrontCtorFirToP4 front front.fir cids.listNil desc.tagsList.idxNil &&
  checkFrontCtorFirToP4 front front.fir cids.listCons desc.tagsList.idxCons &&
  checkFrontCtorFirToP4 front front.fir cids.paramsMk desc.params.idxMk

/-- Check all 10 `ParamsDesc` constructor slots directly against `(front, P4)`
(mirrors `Translate.pureVerifyCtorsMatch`). -/
def checkFrontPureVerifyP4 (front : IxCC.Recheck.FrontFir) (P4 : Program)
    (desc : ParamsEntry.ParamsDesc) (cids : FrontPureVerifyCIds) : Bool :=
  checkFrontCtorMatchesP4 front P4 cids.byteListNil desc.bytes.idxNil 0 &&
  checkFrontCtorMatchesP4 front P4 cids.byteListCons desc.bytes.idxCons 2 &&
  checkFrontCtorMatchesP4 front P4 cids.digestMk desc.digest.idxMk 8 &&
  checkFrontCtorMatchesP4 front P4 cids.prodMk desc.bytesPair.idxMk 2 &&
  checkFrontCtorMatchesP4 front P4 cids.listNil desc.bytesList.idxNil 0 &&
  checkFrontCtorMatchesP4 front P4 cids.listCons desc.bytesList.idxCons 2 &&
  checkFrontCtorMatchesP4 front P4 cids.prodMk desc.tagsPair.idxMk 2 &&
  checkFrontCtorMatchesP4 front P4 cids.listNil desc.tagsList.idxNil 0 &&
  checkFrontCtorMatchesP4 front P4 cids.listCons desc.tagsList.idxCons 2 &&
  checkFrontCtorMatchesP4 front P4 cids.paramsMk desc.params.idxMk 7

/-- Decidable `S8-02` certified-bindings allowlist gate on a linked `Driver.TypedLinked`:
1. Every actually linked intrinsic in `l.linkedBindings` is one of the 32 audited
   `CertifiedBindings23.CertifiedBindingKind` symbols (31 in the shipped `ixvm-c` allowlist);
2. Every `byAddress` intrinsic in `l.resolvedSched` is one of the 32 `CertifiedBindingKind`
   symbols (31 in the shipped `ixvm-c` allowlist), and when an explicit content-address-pinned
   `allowlist` is supplied (`some al`), matches an exact `{ addr, kind }` entry in `al`;
3. Every `byFun` intrinsic in `l.resolvedSched` is one of the 32 `CertifiedBindingKind`
   symbols (31 in the shipped `ixvm-c` allowlist), and when `some al` is supplied, matches a
   pinned kind in `al`;
4. When `some al` is supplied, every actually linked binding in `l.linkedBindings`
   matches a pinned kind in `al` (so an empty allowlist `some []` fails closed on any
   linked intrinsic). -/
def checkTypedLinkedBindingsAllowlist (l : Driver.TypedLinked)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist := none) : Bool :=
  CertifiedBindings23.checkLinkedBindingsOnly23 l.linkedBindings &&
  (l.resolvedSched.byAddress.all fun (addr, fs) =>
    match fs.intrinsic with
    | none => true
    | some sym =>
      match CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym with
      | none => false
      | some k =>
        isCanonicalCertifiedBindingPin addr k &&
        match allowlist? with
        | none => true
        | some al => CertifiedBindings23.allowlistMatches al addr sym) &&
  (l.resolvedSched.byFun.all fun (_, fs) =>
    match fs.intrinsic with
    | none => true
    | some sym =>
      match CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym with
      | none => false
      | some k =>
        (certifiedBindingCanonicalAddress? k).isSome &&
        match allowlist? with
        | none => true
        | some al => al.any fun p => decide (p.kind = k) && isCanonicalCertifiedBindingPin p.addr k) &&
  (l.linkedBindings.all fun (_, sym, _) =>
    match CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym with
    | none => false
    | some k =>
      (certifiedBindingCanonicalAddress? k).isSome &&
      match allowlist? with
      | none => true
      | some al => al.any fun p => decide (p.kind = k) && isCanonicalCertifiedBindingPin p.addr k)

/-- Formal `S8-02` + Wave 18 Finding 47 certified-bindings allowlist invariant discharged by
`checkTypedLinkedBindingsAllowlist l allowlist? = true`, enforcing canonical content-addressed
Ixon pins (`isCanonicalCertifiedBindingPin`) on all scheduled and linked bindings. -/
def CertifiedBindingsAllowlistProp (l : Driver.TypedLinked)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist) : Prop :=
  (∀ b ∈ l.linkedBindings, ∃ k : CertifiedBindings23.CertifiedBindingKind,
    k.symbol = b.2.1 ∧ (certifiedBindingCanonicalAddress? k).isSome = true) ∧
  (∀ p ∈ l.resolvedSched.byAddress, ∀ sym, p.2.intrinsic = some sym →
    ∃ k : CertifiedBindings23.CertifiedBindingKind, k.symbol = sym ∧
      isCanonicalCertifiedBindingPin p.1 k = true ∧
      (∀ al, allowlist? = some al → { addr := p.1, kind := k } ∈ al)) ∧
  (∀ p ∈ l.resolvedSched.byFun, ∀ sym, p.2.intrinsic = some sym →
    ∃ k : CertifiedBindings23.CertifiedBindingKind, k.symbol = sym ∧
      (certifiedBindingCanonicalAddress? k).isSome = true ∧
      (∀ al, allowlist? = some al →
        ∃ a, { addr := a, kind := k } ∈ al ∧ isCanonicalCertifiedBindingPin a k = true)) ∧
  (∀ al, allowlist? = some al →
    ∀ b ∈ l.linkedBindings, ∃ a k,
      { addr := a, kind := k } ∈ al ∧ k.symbol = b.2.1 ∧ isCanonicalCertifiedBindingPin a k = true)

theorem certifiedBindingsAllowlistProp_weaken_none {l : Driver.TypedLinked}
    {allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist}
    (h : CertifiedBindingsAllowlistProp l allowlist?) :
    CertifiedBindingsAllowlistProp l none := by
  obtain ⟨h1, h2, h3, _⟩ := h
  refine ⟨h1, fun p hp sym hsym => ?_, fun p hp sym hsym => ?_, fun _ hnone => by cases hnone⟩
  · obtain ⟨k, hks, hcan, _⟩ := h2 p hp sym hsym
    exact ⟨k, hks, hcan, fun _ hnone => by cases hnone⟩
  · obtain ⟨k, hks, hcan, _⟩ := h3 p hp sym hsym
    exact ⟨k, hks, hcan, fun _ hnone => by cases hnone⟩

theorem checkTypedLinkedBindingsAllowlist_sound {l : Driver.TypedLinked}
    {allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist}
    (h : checkTypedLinkedBindingsAllowlist l allowlist? = true) :
    CertifiedBindingsAllowlistProp l allowlist? := by
  unfold checkTypedLinkedBindingsAllowlist at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨_hLinked, hByAddr⟩, hByFun⟩, hLinkedAl⟩ := h
  rw [List.all_eq_true] at hByAddr hByFun hLinkedAl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    have hOk := hLinkedAl b hb
    cases hk : CertifiedBindings23.CertifiedBindingKind.ofSymbol? b.2.1 with
    | none => rw [hk] at hOk; cases hOk
    | some k =>
      rw [hk] at hOk
      simp only [Bool.and_eq_true] at hOk
      exact ⟨k, ((CertifiedBindings23.CertifiedBindingKind.ofSymbol?_eq_some_iff b.2.1 k).mp hk).symm,
        hOk.1⟩
  · intro p hp sym hsym
    have hOk := hByAddr p hp
    rw [hsym] at hOk
    dsimp only at hOk
    cases hk : CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym with
    | none => rw [hk] at hOk; cases hOk
    | some k =>
      rw [hk] at hOk
      simp only [Bool.and_eq_true] at hOk
      have hks : k.symbol = sym :=
        ((CertifiedBindings23.CertifiedBindingKind.ofSymbol?_eq_some_iff sym k).mp hk).symm
      refine ⟨k, hks, hOk.1, fun al hal => ?_⟩
      rw [hal] at hOk
      obtain ⟨k', hmem, hks'⟩ := (CertifiedBindings23.allowlistMatches_iff al p.1 sym).mp hOk.2
      have hkEq : k' = k := by
        have h1 := CertifiedBindings23.CertifiedBindingKind.ofSymbol?_symbol k'
        rw [hks', hk] at h1
        exact Option.some.inj h1.symm
      subst hkEq
      exact hmem
  · intro p hp sym hsym
    have hOk := hByFun p hp
    rw [hsym] at hOk
    dsimp only at hOk
    cases hk : CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym with
    | none => rw [hk] at hOk; cases hOk
    | some k =>
      rw [hk] at hOk
      simp only [Bool.and_eq_true] at hOk
      have hks : k.symbol = sym :=
        ((CertifiedBindings23.CertifiedBindingKind.ofSymbol?_eq_some_iff sym k).mp hk).symm
      refine ⟨k, hks, hOk.1, fun al hal => ?_⟩
      rw [hal] at hOk
      have hAny := hOk.2
      rw [List.any_eq_true] at hAny
      obtain ⟨pin, hpin, hcond⟩ := hAny
      obtain ⟨hpkB, hcan⟩ := (Bool.and_eq_true _ _).mp hcond
      have hpk : pin.kind = k := of_decide_eq_true hpkB
      cases pin with
      | mk pa pk =>
        dsimp only at hpk hcan
        subst hpk
        exact ⟨pa, hpin, hcan⟩
  · intro al hal b hb
    have hOk := hLinkedAl b hb
    rw [hal] at hOk
    cases hk : CertifiedBindings23.CertifiedBindingKind.ofSymbol? b.2.1 with
    | none => rw [hk] at hOk; cases hOk
    | some k =>
      rw [hk] at hOk
      simp only [Bool.and_eq_true] at hOk
      have hks : k.symbol = b.2.1 :=
        ((CertifiedBindings23.CertifiedBindingKind.ofSymbol?_eq_some_iff b.2.1 k).mp hk).symm
      have hAny := hOk.2
      rw [List.any_eq_true] at hAny
      obtain ⟨pin, hpin, hcond⟩ := hAny
      obtain ⟨hpkB, hcan⟩ := (Bool.and_eq_true _ _).mp hcond
      have hpk : pin.kind = k := of_decide_eq_true hpkB
      cases pin with
      | mk pa pk =>
        dsimp only at hpk hcan
        subst hpk
        exact ⟨pa, pk, hpin, hks, hcan⟩

/-- Certified-cutover report extending `CertifiedChecksReport` with mandatory:
- Inline-fusion mode enforcement (`unfusedOnlyOk`: refuses `inlineFuseEnabled = true` when
  `allowCertifiedInlineFuse = false`; when `allowCertifiedInlineFuse = true`, verifies the dynamic
  `InlineFuse` driver check and `U32WorldSpecBounded` check on `unfusedWorldExcept`),
- `2^55` fuel floor enforcement (`fuelFloor55Ok`: refuses `fuelEraseMin < 2^55`),
- Bound-intrinsic `BigLoweredWorld` checking (`unfusedBigLoweredWorldOk`, covering unfused
  `checkUnfusedBigLoweredWorld` or fused `lpOrig`/`lpRun` tier & `checkRunSub` preservation),
- Decidable `Blake3` + `IxVMIO` world checking (`blake3WorldOk`, `ixvmIOWorldOk`, discharging `hix`),
- Strict alias selection & wrapper checks (`aliasSelectedOk`, `paramsAliasOk` refusing `none`),
- Unconditional `--params-entry` and `front? = some fr` enforcement (no vacuous skip branches),
- Root-identity check against `"IxCCAiur.IxVM.verify"` (`frontPureVerifyRootNameOk`),
- In-band `H3` `PureVerify` front-half checks (`frontFirMatchesInputOk`, `frontPureVerifyCIdsFound`,
  `frontPureVerifyArityOk`, `frontPureVerifyCtorsOk`, `frontPureVerifyDescOk`, `frontPureVerifyP4Ok`),
- Content-address-pinned 23-binding allowlist enforcement (`certifiedBindingsAllowlistOk`). -/
structure CertifiedCutoverReport where
  base : CertifiedChecksReport
  /-- True iff `!inlineFuseEnabled` (when `allowCertifiedInlineFuse = false`) or the certified
  dynamic `InlineFuse` driver and `U32WorldSpecBounded` checks pass (when `allowCertifiedInlineFuse = true`). -/
  unfusedOnlyOk : Bool
  /-- True iff `FuelErase.minFuel55Bound ≤ fuelEraseMin` (`2^55` floor). -/
  fuelFloor55Ok : Bool
  /-- True iff `l.loweredRaw? = some lpRaw` and `checkUnfusedBigLoweredWorld s lpRaw bigNatPlan boundFunIds`. -/
  unfusedBigLoweredWorldOk : Bool
  /-- True iff `Blake3Spec.checkBlake3World s = true` (needed for `IxVMIOWorld`). -/
  blake3WorldOk : Bool
  /-- True iff `WitnessIO.checkIxvmIOFunctions s = true` (discharges `hix : IxVMIOWorld`). -/
  ixvmIOWorldOk : Bool
  /-- True iff `checkAliasSelected l = true` (discharges `hAliasSpec`, `selected`, `hEntryEq`). -/
  aliasSelectedOk : Bool
  /-- True iff `bigCoreProgram { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan = true`. -/
  bigCoreLowOk : Bool
  /-- True iff `l.paramsDesc? = some desc` and `desc.matches { l.firWork with exports := [] } l.lowered.cert root = true`. -/
  paramsDescLowMatchesOk : Bool
  /-- True iff `l.paramsDesc? = some desc` and `paramsBigRepClean { l.firWork with exports := [] } l.lowered.cert l.bigNatPlan desc root = true`. -/
  paramsBigRepCleanLowOk : Bool
  /-- True iff `l.paramsDesc? = some desc` and `checkParamsEntryFnWorld s desc entryLocal root = true`. -/
  paramsEntryFnOk : Bool
  /-- True iff `l.paramsDesc? = some desc` and `checkParamsAliasWorldStrict s l.aliasSpec? entryLocal = true`. -/
  paramsAliasOk : Bool
  /-- Whether `front? = some front` was supplied (REQUIRED by `mandatoryOk`). -/
  frontProvided : Bool
  /-- True iff `front? = some fr` and `Driver.firProgramEq fr.levels.fir l.firInput = true`. -/
  frontFirMatchesInputOk : Bool
  /-- True iff `front? = some fr` and `checkFrontPureVerifyRootName fr rootIdx = true`. -/
  frontPureVerifyRootNameOk : Bool
  /-- True iff `front? = some fr` and `FrontPureVerifyCIds.ofEnvSrc?` extracted all 7 CIds. -/
  frontPureVerifyCIdsFound : Bool
  /-- True iff `front? = some fr` and `checkFrontPureVerifyArity fr.levels rootIdx srcRoot = true`. -/
  frontPureVerifyArityOk : Bool
  /-- True iff `front? = some fr` and `checkFrontPureVerifyCtors fr.levels cids = true`. -/
  frontPureVerifyCtorsOk : Bool
  /-- True iff `front? = some fr`, `l.paramsDesc? = some desc`, and `checkFrontPureVerifyDesc fr.levels desc cids = true`. -/
  frontPureVerifyDescOk : Bool
  /-- True iff `front? = some fr`, `l.paramsDesc? = some desc`, and `checkFrontPureVerifyP4 fr.levels l.firWork desc cids = true`. -/
  frontPureVerifyP4Ok : Bool
  /-- Decidable `S3-5` gate: true iff `checkPtrEqCtorBounded l` and
  `checkActivePtrEqCtorBounded { l.firWork with exports := [] } l.lowered.cert l.resolvedSched l.bigNatPlan`. -/
  ptrEqCtorBoundedOk : Bool
  /-- Decidable `S3-4` gate: true iff `front? = some fr` and every Tier-2 guess entry in
  `fr.levels.src.table.guess` carries a completeness theorem (`comp?.isSome = true`). -/
  guessesCompleteOk : Bool
  /-- Decidable `S5-11` gate: true iff `!BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions ||
  BytesPrimSpec.checkBytesPrimWorld s`. -/
  bytesPrimWorldOk : Bool := true
  /-- Decidable Stage B gate: true iff `!CodecPrimLink.usesCodecPrimLibrary l.lowered.program.functions ||
  CodecPrimSpec.checkCodecPrimWorld s`. -/
  codecPrimWorldOk : Bool := true
  /-- Decidable `S5-11` gate: true iff `!anyPtrEqWrapRecursive || ptrEqCtorBoundedOk` (no recursive
  `ptrEq` wrappers exist, OR every candidate satisfies `checkPtrEqCtorBounded` +
  `checkActivePtrEqCtorBounded`). -/
  noRecursivePtrEqWrapsOk : Bool := true
  /-- Decidable `S8-02` gate (MANDATORY in `mandatoryOk`): true iff every actually linked
  intrinsic and every scheduled `byAddress`/`byFun` intrinsic matches the 32 `CertifiedBindingKind`
  symbols (31 in the shipped `ixvm-c` allowlist, and matching any explicit content-address allowlist
  exactly). -/
  certifiedBindingsAllowlistOk : Bool := true
  /-- Fail-closed FuelErase regression gate: true iff `l.fuelErase.extRejects = []`. -/
  fuelEraseNoExtRejectsOk : Bool := true

/-- Fail-closed certified-cutover gate: refuses uncertified `inlineFuse = true` (unless
`allowCertifiedInlineFuse = true` and the dynamic `InlineFuse` + `U32WorldSpecBounded` checks pass),
`fuelEraseMin < 2^55`, `paramsEntry = false`, `aliasSpec? = none`, missing `front?`, any root
other than `IxCCAiur.IxVM.verify`, or any intrinsic binding outside the 32 `CertifiedBindingKind`
symbols (31 in the shipped `ixvm-c` allowlist) / content-address-pinned allowlist, and checks all decidable hypotheses of the certified cutover
soundness theorems (including `Blake3` + `IxVMIO` + demand-gated `BytesPrim` worlds, recursive
`ptrEq` ctor-boundedness guard, alias selection, `BigLoweredWorld`, `{ firWork with exports := [] }`,
and structural `H3`). -/
def CertifiedCutoverReport.mandatoryOk (r : CertifiedCutoverReport) : Bool :=
  let b := r.base
  b.noConstFold &&
  b.fuelEraseOk &&
  b.deadFieldEraseOk &&
  b.polyCloneOk &&
  b.splitProgramOk &&
  b.bigCoreOk &&
  b.worldReportOk &&
  b.typedWorldFinalOk &&
  b.kernelPrimWorldOk &&
  b.emptyBindingsOk &&
  b.p4RootOk &&
  b.skipNonProgOk &&
  b.skipNonIxVMIOOk &&
  b.noCallsToSkipOk &&
  b.typedTierPreFuseOk &&
  b.noDollarCallsOk &&
  b.progNonGenericOk &&
  b.noDollarMapsOk &&
  b.libNoProgCallsExceptWrapperOk &&
  r.unfusedOnlyOk &&
  r.fuelFloor55Ok &&
  r.unfusedBigLoweredWorldOk &&
  r.blake3WorldOk &&
  r.ixvmIOWorldOk &&
  r.aliasSelectedOk &&
  b.paramsEntryActive &&
  b.paramsDescMatchesOk &&
  b.paramsBigRepCleanOk &&
  b.paramsFnsOrReadersOk &&
  r.bigCoreLowOk &&
  r.paramsDescLowMatchesOk &&
  r.paramsBigRepCleanLowOk &&
  r.paramsEntryFnOk &&
  r.paramsAliasOk &&
  r.frontProvided &&
  r.frontFirMatchesInputOk &&
  r.frontPureVerifyRootNameOk &&
  r.frontPureVerifyCIdsFound &&
  r.frontPureVerifyArityOk &&
  r.frontPureVerifyCtorsOk &&
  r.frontPureVerifyDescOk &&
  r.frontPureVerifyP4Ok &&
  r.bytesPrimWorldOk &&
  r.codecPrimWorldOk &&
  r.noRecursivePtrEqWrapsOk &&
  r.certifiedBindingsAllowlistOk

/-- Human-readable list of failed mandatory S7+S8 certified-cutover checks. -/
def CertifiedCutoverReport.failedMandatory (r : CertifiedCutoverReport) : List String :=
  let b := r.base
  let checks : List (String × Bool) :=
    [("noConstFold", b.noConstFold),
     ("fuelErase", b.fuelEraseOk),
     ("deadFieldErase", b.deadFieldEraseOk),
     ("checkCloneProgram", b.polyCloneOk),
     ("checkSplitProgram", b.splitProgramOk),
     ("bigCoreProgram", b.bigCoreOk),
     ("typedWorldReport", b.worldReportOk),
     ("checkTypedWorld", b.typedWorldFinalOk),
     ("checkKernelPrimWorld", b.kernelPrimWorldOk),
     ("emptyBindings", b.emptyBindingsOk),
     ("checkP4Root", b.p4RootOk),
     ("skipNonProg", b.skipNonProgOk),
     ("skipNonIxVMIO", b.skipNonIxVMIOOk),
     ("checkNoCallsTo(skip)", b.noCallsToSkipOk),
     ("checkTypedTier(lpRun)", b.typedTierPreFuseOk),
     ("checkNoDollarCalls", b.noDollarCallsOk),
     ("checkProgNonGeneric", b.progNonGenericOk),
     ("checkNoDollarMaps", b.noDollarMapsOk),
     ("checkLibNoProgCallsExcept", b.libNoProgCallsExceptWrapperOk),
     ("unfusedOnly(!inlineFuse)", r.unfusedOnlyOk),
     ("fuelFloor>=2^55", r.fuelFloor55Ok),
     ("checkUnfusedBigLoweredWorld(lpRaw)", r.unfusedBigLoweredWorldOk),
     ("checkBlake3World", r.blake3WorldOk),
     ("checkIxvmIOFunctions", r.ixvmIOWorldOk),
     ("checkAliasSelected", r.aliasSelectedOk),
     ("paramsEntryActive", b.paramsEntryActive),
     ("paramsDesc.matches", b.paramsDescMatchesOk),
     ("paramsBigRepClean", b.paramsBigRepCleanOk),
     ("paramsFnsOrReaders", b.paramsFnsOrReadersOk),
     ("bigCoreProgram(exports=[])", r.bigCoreLowOk),
     ("paramsDesc.matches(exports=[])", r.paramsDescLowMatchesOk),
     ("paramsBigRepClean(exports=[])", r.paramsBigRepCleanLowOk),
     ("checkParamsEntryFnWorld", r.paramsEntryFnOk),
     ("checkParamsAliasWorldStrict", r.paramsAliasOk),
     ("frontProvided", r.frontProvided),
     ("h3:frontFirEqInput", r.frontFirMatchesInputOk),
     ("h3:rootNameVerify", r.frontPureVerifyRootNameOk),
     ("h3:pureVerifyCIdsFound", r.frontPureVerifyCIdsFound),
     ("h3:rootArity9", r.frontPureVerifyArityOk),
     ("h3:frontCtorsOk", r.frontPureVerifyCtorsOk),
     ("h3:frontDescOk", r.frontPureVerifyDescOk),
     ("h3:p4CtorsMatch", r.frontPureVerifyP4Ok),
     ("checkBytesPrimWorld", r.bytesPrimWorldOk),
     ("checkCodecPrimWorld", r.codecPrimWorldOk),
     ("noRecursivePtrEqWraps", r.noRecursivePtrEqWrapsOk),
     ("certifiedBindingsAllowlist", r.certifiedBindingsAllowlistOk)]
  (checks.filter (!·.2)).map Prod.fst

/-- Evaluate every decidable certified-cutover check on `(l, front?, allowlist?)`.
Refuses `fuelEraseMin < 2^55`, `l.paramsDesc? = none`, `l.aliasSpec? = none`, `front? = none`,
any root other than `expectedRootName` (default `IxCCAiur.IxVM.verify`), or any intrinsic binding
outside the 32 `CertifiedBindingKind` symbols (31 in the shipped `ixvm-c` allowlist) /
content-address allowlist. When
`allowCertifiedInlineFuse = false` (default), refuses `inlineFuseEnabled = true`; when
`allowCertifiedInlineFuse = true`, validates dynamic `InlineFuse`, `U32WorldSpecBounded`,
optional certified `--const-fold` (`constFoldEnabled`), and certified `DeadJpErase`
(`deadJpEraseEnabled`). -/
def evaluateCertifiedCutoverChecks (l : Driver.TypedLinked)
    (fuelEraseMin : Nat := FuelErase.minFuel55Bound)
    (inlineFuseEnabled : Bool := false)
    (rootIdx : Nat := 0)
    (front? : Option Driver.Front := none)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist := none)
    (expectedRootName : String := expectedCertifiedRootName)
    (constFoldEnabled : Bool := false)
    (deadJpEraseEnabled : Bool := false)
    (allowCertifiedInlineFuse : Bool := false)
    (allowByteListElim : Bool := false)
    (expectedRootAddr? : Option IxCC.Ixon.Address := none) :
    CertifiedCutoverReport :=
  let base := evaluateCertifiedChecks l fuelEraseMin inlineFuseEnabled rootIdx
    constFoldEnabled deadJpEraseEnabled allowCertifiedInlineFuse allowByteListElim
  let useStreamElim :=
    allowByteListElim && allowCertifiedInlineFuse && inlineFuseEnabled && l.byteListElimFired
  let s := l.prepared.environment.source
  let entryLocal := l.paramsEntryName?.getD (entryName 0)
  let firLow : Program := { l.firWork with exports := [] }
  let unfusedOnlyOk := match allowCertifiedInlineFuse with
    | false => !inlineFuseEnabled
    | true =>
      match inlineFuseEnabled with
      | false => true
      | true =>
        match l.loweredPreFuse? with
        | none => false
        | some _ =>
          base.inlineFuseSideCondOk && base.helpersSelfContainedOk
  let fuelFloor55Ok := decide (FuelErase.minFuel55Bound ≤ fuelEraseMin)
  let unfusedBigLoweredWorldOk := match allowCertifiedInlineFuse with
    | false =>
      match l.loweredRaw? with
      | some lpRaw => checkUnfusedBigLoweredWorld s lpRaw l.bigNatPlan l.boundFunIds
      | none => false
    | true =>
      match inlineFuseEnabled with
      | false =>
        match l.loweredRaw? with
        | some lpRaw => checkUnfusedBigLoweredWorld s lpRaw l.bigNatPlan l.boundFunIds
        | none => false
      | true =>
        match l.loweredRaw?, l.loweredPreFuse? with
        | some lpOrig, some lpRun =>
          lpRun.tier == lpOrig.tier &&
          checkTypedTier s lpOrig.tier &&
          (l.bigNatPlan.isEmpty || KernelPrimSpec.checkKernelPrimWorld s) &&
          (match useStreamElim with
           | false => LinkPasses.checkRunSub lpOrig lpRun l.boundFunIds
           | true =>
             match l.paramsDesc?, l.firInput.exports[rootIdx]? with
             | some desc, some root =>
               let entryWrappers := match l.aliasSpec? with | some spec => [spec.entry] | none => []
               LinkPasses.checkRunSubStream lpOrig lpRun desc.byteListDesc l.boundFunIds &&
               checkStreamElimStageAGate s entryWrappers lpOrig lpRun desc l.boundFunIds root
             | _, _ => false)
        | _, _ => false
  let blake3WorldOk := Blake3Spec.checkBlake3World s
  let ixvmIOWorldOk := WitnessIO.checkIxvmIOFunctions s
  let aliasSelectedOk := checkAliasSelected l
  let bigCoreLowOk := bigCoreProgram firLow l.lowered.cert l.bigNatPlan
  let paramsDescLowMatchesOk := match l.paramsDesc?, l.firInput.exports[rootIdx]? with
    | some desc, some root => desc.matches firLow l.lowered.cert root
    | _, _ => false
  let paramsBigRepCleanLowOk := match l.paramsDesc?, l.firInput.exports[rootIdx]? with
    | some desc, some root => paramsBigRepClean firLow l.lowered.cert l.bigNatPlan desc root
    | _, _ => false
  let paramsEntryFnOk := match l.paramsDesc?, l.firInput.exports[rootIdx]? with
    | some desc, some root =>
      match allowCertifiedInlineFuse with
      | false => checkParamsEntryFnWorld s desc entryLocal root
      | true =>
        match inlineFuseEnabled with
        | false => checkParamsEntryFnWorld s desc entryLocal root
        | true =>
          match l.loweredPreFuse? with
          | some lpRun =>
            match useStreamElim with
            | false =>
              LinkPasses.fnMemB (ParamsEntry.paramsEntryFn desc entryLocal (funName root))
                lpRun.program.functions
            | true =>
              LinkPasses.fnMemB (ParamsEntry.paramsEntryStreamFn desc entryLocal (funName root))
                lpRun.program.functions
          | none => false
    | _, _ => false
  let paramsAliasOk := match l.paramsDesc? with
    | some _ => checkParamsAliasWorldStrict s l.aliasSpec? entryLocal
    | none => false
  let frontProvided := front?.isSome
  let frontFirMatchesInputOk := match front? with
    | none => false
    | some fr => Driver.firProgramEq fr.levels.fir l.firInput
  let frontPureVerifyRootNameOk := match front? with
    | none => false
    | some fr => checkFrontPureVerifyRootName fr rootIdx expectedRootName expectedRootAddr?
  let frontCids? : Option FrontPureVerifyCIds := match front? with
    | none => none
    | some fr => FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src
  let frontPureVerifyCIdsFound := frontCids?.isSome
  let frontPureVerifyArityOk := match front? with
    | some fr =>
      match fr.levels.src.roots[rootIdx]? with
      | some (_, srcRoot) => checkFrontPureVerifyArity fr.levels rootIdx srcRoot
      | none => false
    | none => false
  let frontPureVerifyCtorsOk := match front?, frontCids? with
    | some fr, some cids => checkFrontPureVerifyCtors fr.levels cids
    | _, _ => false
  let frontPureVerifyDescOk := match front?, l.paramsDesc?, frontCids? with
    | some fr, some desc, some cids => checkFrontPureVerifyDesc fr.levels desc cids
    | _, _, _ => false
  let frontPureVerifyP4Ok := match front?, l.paramsDesc?, frontCids? with
    | some fr, some desc, some cids => checkFrontPureVerifyP4 fr.levels l.firWork desc cids
    | _, _, _ => false
  let ptrEqCtorBoundedOk :=
    checkPtrEqCtorBounded l &&
    checkActivePtrEqCtorBounded firLow l.lowered.cert l.resolvedSched l.bigNatPlan
  let guessesCompleteOk := match front? with
    | none => false
    | some fr => checkGuessesComplete fr.levels.src
  let bytesPrimWorldOk :=
    !BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions ||
      BytesPrimSpec.checkBytesPrimWorld s
  let codecPrimWorldOk :=
    !CodecPrimLink.usesCodecPrimLibrary l.lowered.program.functions ||
      CodecPrimSpec.checkCodecPrimWorld s
  let noRecursivePtrEqWrapsOk := !base.anyPtrEqWrapRecursive || ptrEqCtorBoundedOk
  let certifiedBindingsAllowlistOk := checkTypedLinkedBindingsAllowlist l allowlist?
  let fuelEraseNoExtRejectsOk := checkFuelEraseNoExtRejects l
  { base
    unfusedOnlyOk
    fuelFloor55Ok
    unfusedBigLoweredWorldOk
    blake3WorldOk
    ixvmIOWorldOk
    aliasSelectedOk
    bigCoreLowOk
    paramsDescLowMatchesOk
    paramsBigRepCleanLowOk
    paramsEntryFnOk
    paramsAliasOk
    frontProvided
    frontFirMatchesInputOk
    frontPureVerifyRootNameOk
    frontPureVerifyCIdsFound
    frontPureVerifyArityOk
    frontPureVerifyCtorsOk
    frontPureVerifyDescOk
    frontPureVerifyP4Ok
    ptrEqCtorBoundedOk
    guessesCompleteOk
    bytesPrimWorldOk
    codecPrimWorldOk
    noRecursivePtrEqWrapsOk
    certifiedBindingsAllowlistOk
    fuelEraseNoExtRejectsOk }

/-- Complete bundle of decidable S7 certified-cutover theorem hypotheses discharged whenever
`(evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?).mandatoryOk = true`. -/
structure CertifiedCutoverHyps (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) (rootIdx : Nat)
    (front? : Option Driver.Front)
    (expectedRootName : String := expectedCertifiedRootName) : Prop where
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
  frontHyps :
    ∀ fr, front? = some fr →
    ∀ desc, l.paramsDesc? = some desc →
      fr.levels.fir = l.firInput ∧
      checkFrontPureVerifyRootName fr rootIdx expectedRootName = true ∧
      ∃ rootAddr srcRoot cids,
        fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot) ∧
        FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids ∧
        checkFrontPureVerifyArity fr.levels rootIdx srcRoot = true ∧
        checkFrontPureVerifyCtors fr.levels cids = true ∧
        checkFrontPureVerifyDesc fr.levels desc cids = true ∧
        checkFrontPureVerifyP4 fr.levels l.firWork desc cids = true
  /-- Demand-gated `BytesPrim` world check (`S5-11`): whenever the linked program invokes any
  `BytesPrim::*` chip, `BytesPrimSpec.checkBytesPrimWorld` holds on the prepared source. -/
  bytesPrimWorld :
    BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = true →
    BytesPrimSpec.checkBytesPrimWorld l.prepared.environment.source = true
  /-- Demand-gated `BytesPrimContracts` (`S5-11`): formally discharged via
  `BytesPrimSpec.BytesPrimContracts.ofCheckGoldilocks` whenever `BytesPrim::*` is used. -/
  bytesPrimContracts :
    BytesPrimLink.usesBytesPrimLibrary l.lowered.program.functions = true →
    BytesPrimSpec.BytesPrimContracts l.prepared.environment.source.world
  /-- Demand-gated `CodecPrim` world check (Stage B): whenever the linked program invokes any
  `IxCodec::*` chip, `CodecPrimSpec.checkCodecPrimWorld` holds on the prepared source. -/
  codecPrimWorld :
    CodecPrimLink.usesCodecPrimLibrary l.lowered.program.functions = true →
    CodecPrimSpec.checkCodecPrimWorld l.prepared.environment.source = true
  /-- Demand-gated `CodecPrimContracts` (Stage B): formally discharged via
  `CodecPrimSpec.CodecPrimContracts.ofCheckGoldilocks` whenever `IxCodec::*` is used. -/
  codecPrimContracts :
    CodecPrimLink.usesCodecPrimLibrary l.lowered.program.functions = true →
    CodecPrimSpec.CodecPrimContracts l.prepared.environment.source.world
  /-- Recursive `ptrEq` wrapper guard (`S5-11`): either no active `ptrEq` wrapper is recursive
  (`∀ w ∈ l.ptrEqWrapFns, w.2.2 = false`), OR `checkPtrEqCtorBounded` holds AND
  `BigNatWholeProof.BigPtrEqClockBudgetRelative` is discharged on `{ l.firWork with exports := [] }`. -/
  noRecursivePtrEqWraps :
    (∀ w ∈ l.ptrEqWrapFns, w.2.2 = false) ∨
    ((l.ptrEqWrapFns = [] ∨
      PtrEqReflect.checkReflEqProgramCtorBounded l.firWork l.lowered.cert
        (PtrEqReflect.discoverPtrEqCands l.firWork l.lowered.cert) = true) ∧
     let firLow : Program := { l.firWork with exports := [] }
     BigNatWholeProof.BigPtrEqClockBudgetRelative firLow l.lowered.cert l.resolvedSched l.bigNatPlan
       (activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan)
       (activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan))
  /-- `S8-02` certified-bindings allowlist invariant: every actually linked intrinsic and every
  `byAddress`/`byFun` intrinsic in `l` belongs exclusively to the 32 `CertifiedBindingKind`
  symbols (31 in the shipped `ixvm-c` allowlist). -/
  certifiedBindingsAllowlist : CertifiedBindingsAllowlistProp l none

private theorem certifiedCutoverChecks_implies_hyps_aux
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    {expectedRootName : String}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? allowlist? expectedRootName).mandatoryOk = true) :
    CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx front? expectedRootName ∧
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

/-- **Soundness of the airtight S7+S8 certified-cutover boolean gate (`certifiedCutoverChecks_implies_hyps`)**:
passing `(evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?).mandatoryOk = true`
formally proves `inlineFuseEnabled = false`, `2^55 ≤ fuelEraseMin`, `FirChain`, unfused
`BigLoweredWorld`, `WitnessIO.IxVMIOWorld` (`hix`), demand-gated `BytesPrimContracts` (`S5-11`),
the recursive `ptrEq` ctor-boundedness guard (`S5-11`), the 23-binding allowlist invariant (`S8-02`),
alias selection (`selected`/`hEntryEq`), `ParamsEntry` (`ParamsReadersWorld` + `hentry` + `hAlias`),
root-name identity against `IxCCAiur.IxVM.verify`, and all structural `H3` front-half checks. -/
theorem certifiedCutoverChecks_implies_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (rootIdx : Nat) (front? : Option Driver.Front)
    {expectedRootName : String}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? none expectedRootName).mandatoryOk = true) :
    CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx front? expectedRootName :=
  (certifiedCutoverChecks_implies_hyps_aux l fuelEraseMin inlineFuseEnabled rootIdx front? none h).1

/-- **Content-address-pinned `S8-02` soundness of `evaluateCertifiedCutoverChecks`**:
when an explicit content-address-pinned `allowlist` is supplied, passing `mandatoryOk = true`
discharges BOTH `CertifiedCutoverHyps` AND the exact pinned allowlist invariant
`CertifiedBindingsAllowlistProp l (some allowlist)`. -/
theorem certifiedCutoverChecks_withAllowlist_implies_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (allowlist : CertifiedBindings23.CertifiedBindingAllowlist)
    {expectedRootName : String}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? (some allowlist) expectedRootName).mandatoryOk = true) :
    CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx front? expectedRootName ∧
      CertifiedBindingsAllowlistProp l (some allowlist) :=
  certifiedCutoverChecks_implies_hyps_aux l fuelEraseMin inlineFuseEnabled rootIdx front? (some allowlist) h

/-- Strict S7+S3 certified-cutover gate adding the decidable `S3-5` (`ptrEqCtorBoundedOk`) and
`S3-4` (`guessesCompleteOk`) gates on top of the 42 mandatory IxVM cutover checks. -/
def CertifiedCutoverReport.strictOk (r : CertifiedCutoverReport) : Bool :=
  r.mandatoryOk && r.ptrEqCtorBoundedOk && r.guessesCompleteOk

/-- Human-readable list of failed checks under `CertifiedCutoverReport.strictOk`. -/
def CertifiedCutoverReport.failedStrict (r : CertifiedCutoverReport) : List String :=
  r.failedMandatory ++
    (if r.ptrEqCtorBoundedOk then [] else ["ptrEqCtorBounded"]) ++
    (if r.guessesCompleteOk then [] else ["guessesComplete"])

/-- Extended cutover hypothesis bundle discharged by `CertifiedCutoverReport.strictOk = true`,
combining all 42 `CertifiedCutoverHyps` with `S3-5` (`BigPtrEqClockBudgetRelative` on `firLow`)
and `S3-4` (guess completeness on `front?`). -/
structure CertifiedCutoverStrictHyps (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) (rootIdx : Nat)
    (front? : Option Driver.Front)
    (expectedRootName : String := expectedCertifiedRootName) : Prop where
  cutover : CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx front? expectedRootName
  ptrEqCtorBounded :
    l.ptrEqWrapFns = [] ∨
    PtrEqReflect.checkReflEqProgramCtorBounded l.firWork l.lowered.cert
      (PtrEqReflect.discoverPtrEqCands l.firWork l.lowered.cert) = true
  ptrEqClockBudget :
    let firLow : Program := { l.firWork with exports := [] }
    BigNatWholeProof.BigPtrEqClockBudgetRelative firLow l.lowered.cert l.resolvedSched l.bigNatPlan
      (activePtrEqSlope firLow l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack firLow l.lowered.cert l.resolvedSched l.bigNatPlan)
  guessesComplete :
    ∀ fr, front? = some fr →
    ∀ c g, fr.levels.src.table.guessOf c = some g → g.comp?.isSome = true

/-- Soundness of `CertifiedCutoverReport.strictOk` (`S3-5` + `S3-4`): discharges all 42
`CertifiedCutoverHyps`, `BigPtrEqClockBudgetRelative` on `{ l.firWork with exports := [] }`, and
guess completeness on `front?`. -/
theorem certifiedCutoverChecks_strict_implies_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (rootIdx : Nat) (front? : Option Driver.Front)
    {expectedRootName : String}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front? none expectedRootName).strictOk = true) :
    CertifiedCutoverStrictHyps l fuelEraseMin inlineFuseEnabled rootIdx front? expectedRootName := by
  unfold CertifiedCutoverReport.strictOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨hMand, hPtrB⟩, hGuessB⟩ := h
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin inlineFuseEnabled rootIdx front? hMand
  unfold evaluateCertifiedCutoverChecks at hPtrB hGuessB
  dsimp only at hPtrB hGuessB
  simp only [Bool.and_eq_true] at hPtrB
  obtain ⟨hPtrWrap, hPtrActive⟩ := hPtrB
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨root, _, hRoot, _, _, _, _⟩ := hCut.rootInfo
  have hBCLow := (hCut.paramsHyps desc hDesc root hRoot).2.2.1
  have hChkLow : IxCC.Fir.Shape.Checked { l.firWork with exports := [] } l.lowered.cert :=
    BigNatWholeProof.bigCoreProgram_checked hBCLow
  refine
    { cutover := hCut
      ptrEqCtorBounded := checkPtrEqCtorBounded_sound hPtrWrap
      ptrEqClockBudget := bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded hChkLow hPtrActive
      guessesComplete := fun fr hFr => by
        rw [hFr] at hGuessB
        exact checkGuessesComplete_sound hGuessB }

/-- Extended certified-cutover hypothesis bundle supporting certified `DeadJpErase` (0 clock slack)
and certified `--const-fold` (`ConstFoldProof.ConstFoldStep`, `+1024` fuel slack when enabled). -/
structure CertifiedCutoverOptHyps (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) (rootIdx : Nat)
    (front? : Option Driver.Front)
    (constFoldEnabled : Bool := false)
    (expectedRootName : String := expectedCertifiedRootName) : Prop where
  unfused : inlineFuseEnabled = false
  fuelFloor55 : FuelErase.minFuel55Bound ≤ fuelEraseMin
  firChain :
    FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firSplit
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf
  deadJpStep : FirPassCompose.DeadJpStep l.firSplit l.firBase
  constFoldStep :
    ConstFoldProof.ConstFoldStep l.firBase l.firWork l.lowered.cert constFoldEnabled
  bigCore : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true
  typedWorldFinal : TypedWorld.checkTypedWorld l.prepared.environment.source l.lowered = true
  kernelPrimWorld :
    l.bigNatPlan.isEmpty = false →
    KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true
  emptyBindings : l.bigNatPlan.isEmpty = true → l.boundFunIds = []
  skipNonIxVMIO :
    (match l.aliasSpec? with | some spec => [spec.entry] | none => []).all
      (fun nm => !isIxVMIOQName nm) = true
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
  frontHyps :
    ∀ fr, front? = some fr →
    ∀ desc, l.paramsDesc? = some desc →
      fr.levels.fir = l.firInput ∧
      checkFrontPureVerifyRootName fr rootIdx expectedRootName = true ∧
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

private theorem certifiedCutoverChecks_opt_implies_hyps_aux
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    {expectedRootName : String} (constFoldEnabled : Bool)
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?
      allowlist? expectedRootName constFoldEnabled true).mandatoryOk = true) :
    CertifiedCutoverOptHyps l fuelEraseMin inlineFuseEnabled rootIdx front?
        constFoldEnabled expectedRootName ∧
      CertifiedBindingsAllowlistProp l allowlist? := by
  unfold CertifiedCutoverReport.mandatoryOk evaluateCertifiedCutoverChecks evaluateCertifiedChecks at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoCF, hFuel⟩, hDead⟩, hPoly⟩, ⟨hSplit, hDeadJp⟩⟩, hBC⟩,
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
  have hCFStep : ConstFoldProof.ConstFoldStep l.firBase l.firWork l.lowered.cert constFoldEnabled := by
    cases constFoldEnabled with
    | false =>
      exact .refl (Driver.firProgramEq_eq hNoCF).symm
    | true =>
      dsimp only at hNoCF
      rcases (Bool.or_eq_true _ _).mp hNoCF with hEq | hFold
      · exact .foldUnchanged (Driver.firProgramEq_eq hEq).symm
      · simp only [Bool.and_eq_true] at hFold
        exact .fold (Driver.firProgramEq_eq hFold.1).symm hFold.2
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
      l.firSplit = l.firPoly ∨
      SplitFastpath.checkSplitProgram l.firPoly l.firSplit = true := by
    rcases (Bool.or_eq_true _ _).mp hSplit with hEq | hChk
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr hChk
  have hDeadJpStep : FirPassCompose.DeadJpStep l.firSplit l.firBase := by
    rcases (Bool.or_eq_true _ _).mp hDeadJp with hEq | hErase
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr (Driver.firProgramEq_eq hErase).symm
  refine ⟨
    { unfused := hNIF
      fuelFloor55 := hFloor
      firChain := ⟨hFuelChain, hDeadChain, hPolyChain, hSplitChain⟩
      deadJpStep := hDeadJpStep
      constFoldStep := hCFStep
      bigCore := hBC
      typedWorldFinal := hTWFinal
      kernelPrimWorld := fun hne => by
        rw [hne, Bool.false_or] at hKpB
        exact hKpB
      emptyBindings := fun he => by
        rw [he, Bool.not_true, Bool.false_or] at hEmptyB
        exact List.isEmpty_iff.mp hEmptyB
      skipNonIxVMIO := hSkipIO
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

/-- Soundness of `evaluateCertifiedCutoverChecks` with certified `DeadJpErase` and optional
certified `--const-fold` (`constFoldEnabled : Bool`). -/
theorem certifiedCutoverChecks_opt_implies_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (constFoldEnabled : Bool) {expectedRootName : String}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?
      none expectedRootName constFoldEnabled true).mandatoryOk = true) :
    CertifiedCutoverOptHyps l fuelEraseMin inlineFuseEnabled rootIdx front?
      constFoldEnabled expectedRootName :=
  (certifiedCutoverChecks_opt_implies_hyps_aux l fuelEraseMin inlineFuseEnabled rootIdx
    front? none constFoldEnabled h).1

/-- Certified-cutover hypothesis bundle for fused builds (`inlineFuseEnabled = true`,
certified `DeadJpErase`, optional certified `--const-fold`, and dynamic `InlineFuse` +
`U32WorldSpecBounded` on `unfusedWorldExcept`). -/
structure CertifiedCutoverFusedHyps (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (rootIdx : Nat) (front? : Option Driver.Front)
    (constFoldEnabled : Bool)
    (expectedRootName : String := expectedCertifiedRootName) : Prop where
  fuelFloor55 : FuelErase.minFuel55Bound ≤ fuelEraseMin
  firChain :
    FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firSplit
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf
  deadJpStep : FirPassCompose.DeadJpStep l.firSplit l.firBase
  constFoldStep : ConstFoldProof.ConstFoldStep l.firBase l.firWork l.lowered.cert constFoldEnabled
  bigCore : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true
  typedWorldFinal : TypedWorld.checkTypedWorld l.prepared.environment.source l.lowered = true
  kernelPrimWorld :
    l.bigNatPlan.isEmpty = false →
    KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true
  emptyBindings : l.bigNatPlan.isEmpty = true → l.boundFunIds = []
  skipNonProg :
    (match l.aliasSpec? with | some spec => [spec.entry] | none => []).all
      (fun nm => !isProgQName nm) = true
  skipNonIxVMIO :
    (match l.aliasSpec? with | some spec => [spec.entry] | none => []).all
      (fun nm => !isIxVMIOQName nm) = true
  libNoProgExcept :
    checkLibNoProgCallsExcept
      (match l.aliasSpec? with | some spec => [spec.entry] | none => [])
      l.prepared.environment.source = true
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
  fusedHyps :
    ∃ lpOrig lpRun,
      l.loweredRaw? = some lpOrig ∧
      l.loweredPreFuse? = some lpRun ∧
      lpRun.tier = lpOrig.tier ∧
      checkTypedTier l.prepared.environment.source lpOrig.tier = true ∧
      (lpRun.program.functions.map (·.name)).Nodup ∧
      (∀ g ∈ lpOrig.program.functions,
        isUnboundFnName l.boundFunIds g.name → g ∈ lpRun.program.functions) ∧
      InlineFuseNonVac.checkInlineFuseDriverExceptDynamic
        (match l.aliasSpec? with | some spec => [spec.entry] | none => [])
        l.prepared.environment.source
        [l.paramsEntryName?.getD (entryName 0)]
        lpRun l.profileRows = true ∧
      InlineFuseDriverBridge.U32WorldSpecBounded
        (InlineFuseDriverBridge.unfusedWorldExcept
          (match l.aliasSpec? with | some spec => [spec.entry] | none => [])
          l.prepared.environment.source.world
          (InlineFuseNonVac.coreFnsAug lpRun.program.functions l.profileRows))
        InlineFuseDriverBridge.u32SpecDepth
  paramsActive : ∃ desc, l.paramsDesc? = some desc
  paramsHyps :
    ∀ desc, l.paramsDesc? = some desc →
    ∀ root, l.firInput.exports[rootIdx]? = some root →
    ∀ lpRun, l.loweredPreFuse? = some lpRun →
      let entryLocal := l.paramsEntryName?.getD (entryName 0)
      let firLow : Program := { l.firWork with exports := [] }
      desc.matches l.firWork l.lowered.cert root = true ∧
      paramsBigRepClean l.firWork l.lowered.cert l.bigNatPlan desc root = true ∧
      bigCoreProgram firLow l.lowered.cert l.bigNatPlan = true ∧
      desc.matches firLow l.lowered.cert root = true ∧
      paramsBigRepClean firLow l.lowered.cert l.bigNatPlan desc root = true ∧
      ParamsEntry.paramsEntryFn desc entryLocal (funName root) ∈ lpRun.program.functions ∧
      WitnessIO.streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions ∧
      ParamsEntry.checkU32Fn ∈ lpRun.program.functions ∧
      ParamsEntry.readDigestFn desc ∈ lpRun.program.functions ∧
      ParamsEntry.readKeyedBytesFn desc ∈ lpRun.program.functions ∧
      ParamsEntry.readKeyedTagsFn desc ∈ lpRun.program.functions ∧
      ParamsEntry.readParamsFn desc ∈ lpRun.program.functions ∧
      (∀ spec, l.aliasSpec? = some spec →
        Gadgets.WorldHasFn l.prepared.environment.source.world spec.entry
          ParamsEntry.paramsEntryParamNames
          (.call (qualified entryLocal) (some [])
            (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := Driver.F)))))
  frontPresent : ∃ fr, front? = some fr
  frontHyps :
    ∀ fr, front? = some fr →
    ∀ desc, l.paramsDesc? = some desc →
      fr.levels.fir = l.firInput ∧
      checkFrontPureVerifyRootName fr rootIdx expectedRootName = true ∧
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

private theorem certifiedCutoverChecks_fused_implies_hyps_aux
    (l : Driver.TypedLinked) (fuelEraseMin : Nat)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    {expectedRootName : String} (constFoldEnabled : Bool)
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx front?
      allowlist? expectedRootName constFoldEnabled true true).mandatoryOk = true) :
    CertifiedCutoverFusedHyps l fuelEraseMin rootIdx front?
        constFoldEnabled expectedRootName ∧
      CertifiedBindingsAllowlistProp l allowlist? := by
  unfold CertifiedCutoverReport.mandatoryOk evaluateCertifiedCutoverChecks evaluateCertifiedChecks at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoCF, hFuel⟩, hDead⟩, hPoly⟩, ⟨hSplit, hDeadJp⟩⟩, hBC⟩,
    _hWR⟩, hTWFinal⟩, hKpB⟩, hEmptyB⟩, hP4Root⟩, hSkipNP⟩, hSkipIO⟩, _hNoCallsSkip⟩,
    _hTierPre⟩, _hNoDolC⟩, _hProgNG⟩, _hNoDolM⟩, hLibExc⟩, hFusedGate⟩, hFloor55⟩, hFusedBig⟩,
    hB3W⟩, hIxIO⟩, hAliasSel⟩, hParamsAct⟩, hMatch⟩, hClean⟩, hFnsOrR⟩, hBCLow⟩, hMatchLow⟩,
    hCleanLow⟩, _hEntryFn⟩, hAliasW⟩, hFrontProv⟩, hFirEq⟩, hRootNm⟩, hCIdsFound⟩, hArity⟩,
    hCtors⟩, hDescOk⟩, hP4Ok⟩, hBytesPrim⟩, hCodecPrim⟩, hNoRecPtr⟩, hAllowlist⟩ := h
  have hAllowProp : CertifiedBindingsAllowlistProp l allowlist? :=
    checkTypedLinkedBindingsAllowlist_sound hAllowlist
  have hFloor : FuelErase.minFuel55Bound ≤ fuelEraseMin := of_decide_eq_true hFloor55
  have hCFStep : ConstFoldProof.ConstFoldStep l.firBase l.firWork l.lowered.cert constFoldEnabled := by
    cases constFoldEnabled with
    | false =>
      exact .refl (Driver.firProgramEq_eq hNoCF).symm
    | true =>
      dsimp only at hNoCF
      rcases (Bool.or_eq_true _ _).mp hNoCF with hEq | hFold
      · exact .foldUnchanged (Driver.firProgramEq_eq hEq).symm
      · simp only [Bool.and_eq_true] at hFold
        exact .fold (Driver.firProgramEq_eq hFold.1).symm hFold.2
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
      l.firSplit = l.firPoly ∨
      SplitFastpath.checkSplitProgram l.firPoly l.firSplit = true := by
    rcases (Bool.or_eq_true _ _).mp hSplit with hEq | hChk
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr hChk
  have hDeadJpStep : FirPassCompose.DeadJpStep l.firSplit l.firBase := by
    rcases (Bool.or_eq_true _ _).mp hDeadJp with hEq | hErase
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr (Driver.firProgramEq_eq hErase).symm
  refine ⟨
    { fuelFloor55 := hFloor
      firChain := ⟨hFuelChain, hDeadChain, hPolyChain, hSplitChain⟩
      deadJpStep := hDeadJpStep
      constFoldStep := hCFStep
      bigCore := hBC
      typedWorldFinal := hTWFinal
      kernelPrimWorld := fun hne => by
        rw [hne, Bool.false_or] at hKpB
        exact hKpB
      emptyBindings := fun he => by
        rw [he, Bool.not_true, Bool.false_or] at hEmptyB
        exact List.isEmpty_iff.mp hEmptyB
      skipNonProg := hSkipNP
      skipNonIxVMIO := hSkipIO
      libNoProgExcept := hLibExc
      ixvmIOWorld := WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check hB3W) hIxIO
      aliasSelected := aliasSelected_of_check hAliasSel
      rootInfo := checkP4Root_sound hP4Root
      fusedHyps := by
        cases hPre : l.loweredPreFuse? with
        | none => rw [hPre] at hFusedGate; cases hFusedGate
        | some lpRun =>
          rw [hPre] at hFusedGate hFusedBig
          dsimp only at hFusedGate hFusedBig
          simp only [Option.getD_some, Bool.and_eq_true] at hFusedGate
          obtain ⟨hDynDrv, hU32Chk⟩ := hFusedGate
          cases hRaw : l.loweredRaw? with
          | none => rw [hRaw] at hFusedBig; cases hFusedBig
          | some lpOrig =>
            rw [hRaw] at hFusedBig
            dsimp only at hFusedBig
            simp only [Bool.and_eq_true, beq_iff_eq] at hFusedBig
            obtain ⟨⟨⟨hTierEq, hTierOrig⟩, _hKpBig⟩, hRunSubB⟩ := hFusedBig
            have hNdRun : (lpRun.program.functions.map (·.name)).Nodup := by
              have hCopy := hDynDrv
              unfold InlineFuseNonVac.checkInlineFuseDriverExceptDynamic at hCopy
              dsimp only at hCopy
              simp only [Bool.and_eq_true, and_assoc] at hCopy
              exact (InlineFuseProof.checkInlineFuseSideCondExceptDynamic_sound hCopy.2.1).nodup
            have hU32Spec : InlineFuseDriverBridge.U32WorldSpecBounded
                (InlineFuseDriverBridge.unfusedWorldExcept
                  (match l.aliasSpec? with | some spec => [spec.entry] | none => [])
                  l.prepared.environment.source.world
                  (InlineFuseNonVac.coreFnsAug lpRun.program.functions l.profileRows))
                InlineFuseDriverBridge.u32SpecDepth := by
              unfold checkU32WorldSpecUnfusedExceptOk at hU32Chk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hU32Chk
              obtain ⟨⟨⟨⟨⟨⟨hSkipU32, hTier32⟩, hExtra⟩, hLibT⟩, hLibNP⟩, hNdAug⟩, hHelpAug⟩ := hU32Chk
              exact InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorldExcept_of_check
                TypedGadgets.fieldCompatible64_goldilocks hSkipU32 hTier32 hExtra hLibT hLibNP
                hNdAug hHelpAug
            exact ⟨lpOrig, lpRun, rfl, rfl, hTierEq, hTierOrig, hNdRun,
              LinkPasses.runSub_of_checkRunSub hRunSubB, hDynDrv, hU32Spec⟩
      paramsActive := by
        cases hD : l.paramsDesc? with
        | none => rw [hD] at hParamsAct; cases hParamsAct
        | some desc => exact ⟨desc, rfl⟩
      paramsHyps := fun desc hDesc root hRoot lpRun hPre => by
        rw [hDesc, hRoot] at hMatch hClean hFnsOrR hMatchLow hCleanLow
        rw [hDesc] at hAliasW
        dsimp only at hMatch hClean hFnsOrR hMatchLow hCleanLow hAliasW
        rw [hPre] at hFnsOrR
        simp only [Option.getD_some, ↓reduceIte] at hFnsOrR
        obtain ⟨hEntryMem, hR1, hR2, hR3, hR4, hR5, hR6⟩ := checkParamsFnsMem_sound hFnsOrR
        refine ⟨hMatch, hClean, hBCLow, hMatchLow, hCleanLow,
          hEntryMem, hR1, hR2, hR3, hR4, hR5, hR6, fun spec hSpec => ?_⟩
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

/-- Soundness of `evaluateCertifiedCutoverChecks` for certified dynamic `--inline-fuse`
with certified `DeadJpErase` and optional certified `--const-fold` (`constFoldEnabled : Bool`). -/
theorem certifiedCutoverChecks_fused_implies_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (constFoldEnabled : Bool) {expectedRootName : String}
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx front?
      none expectedRootName constFoldEnabled true true).mandatoryOk = true) :
    CertifiedCutoverFusedHyps l fuelEraseMin rootIdx front?
      constFoldEnabled expectedRootName :=
  (certifiedCutoverChecks_fused_implies_hyps_aux l fuelEraseMin rootIdx
    front? none constFoldEnabled h).1

/-- Certified-cutover hypothesis bundle for Stage-A zero-copy stream-entry fused builds
(`inlineFuseEnabled = true`, `l.byteListElimFired = true`, certified `DeadJpErase`, optional
certified `--const-fold`, dynamic `InlineFuse` + `U32WorldSpecBounded`, `Blake3` world,
`hRunSubStream`, `checkParamsDescEnums`, `checkRootStreamSig`, and `checkStreamElimStageABridge`). -/
structure CertifiedCutoverFusedStreamHyps (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (rootIdx : Nat) (front? : Option Driver.Front)
    (constFoldEnabled : Bool)
    (expectedRootName : String := expectedCertifiedRootName) : Prop where
  byteListElimFired : l.byteListElimFired = true
  fuelFloor55 : FuelErase.minFuel55Bound ≤ fuelEraseMin
  firChain :
    FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firSplit
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf
  deadJpStep : FirPassCompose.DeadJpStep l.firSplit l.firBase
  constFoldStep : ConstFoldProof.ConstFoldStep l.firBase l.firWork l.lowered.cert constFoldEnabled
  bigCore : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true
  typedWorldFinal : TypedWorld.checkTypedWorld l.prepared.environment.source l.lowered = true
  kernelPrimWorld :
    l.bigNatPlan.isEmpty = false →
    KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true
  emptyBindings : l.bigNatPlan.isEmpty = true → l.boundFunIds = []
  skipNonProg :
    (match l.aliasSpec? with | some spec => [spec.entry] | none => []).all
      (fun nm => !isProgQName nm) = true
  skipNonIxVMIO :
    (match l.aliasSpec? with | some spec => [spec.entry] | none => []).all
      (fun nm => !isIxVMIOQName nm) = true
  libNoProgExcept :
    checkLibNoProgCallsExcept
      (match l.aliasSpec? with | some spec => [spec.entry] | none => [])
      l.prepared.environment.source = true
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
  fusedStreamHyps :
    ∃ lpOrig lpRun,
      l.loweredRaw? = some lpOrig ∧
      l.loweredPreFuse? = some lpRun ∧
      lpRun.tier = lpOrig.tier ∧
      checkTypedTier l.prepared.environment.source lpOrig.tier = true ∧
      (lpRun.program.functions.map (·.name)).Nodup ∧
      (∀ desc, l.paramsDesc? = some desc →
        ∀ root, l.firInput.exports[rootIdx]? = some root →
          (∀ g ∈ lpOrig.program.functions,
            g.name ∉ l.boundFunIds.map funName →
            CompressionIntrinsics.rewriteByteListFn desc.byteListDesc g ∈ lpRun.program.functions) ∧
          let skip := match l.aliasSpec? with | some spec => [spec.entry] | none => []
          let boundNames := l.boundFunIds.map funName
          let w := StreamElimStageB.computeStageABWitnesses l.prepared.environment.source lpOrig
            lpRun.program.functions desc.byteListDesc boundNames
          StreamElimBridge.checkParamsDescEnums lpOrig.program.enums desc = true ∧
          StreamElimBridge.checkRootStreamSig lpOrig desc boundNames (funName root) = true ∧
          StreamElimStageB.checkStreamElimStageABBridge l.prepared.environment.source skip
            lpOrig lpRun.program.functions desc.byteListDesc boundNames
            w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 = true) ∧
      InlineFuseNonVac.checkInlineFuseDriverExceptDynamic
        (match l.aliasSpec? with | some spec => [spec.entry] | none => [])
        l.prepared.environment.source
        [l.paramsEntryName?.getD (entryName 0)]
        lpRun l.profileRows = true ∧
      InlineFuseDriverBridge.U32WorldSpecBounded
        (InlineFuseDriverBridge.unfusedWorldExcept
          (match l.aliasSpec? with | some spec => [spec.entry] | none => [])
          l.prepared.environment.source.world
          (InlineFuseNonVac.coreFnsAug lpRun.program.functions l.profileRows))
        InlineFuseDriverBridge.u32SpecDepth
  paramsActive : ∃ desc, l.paramsDesc? = some desc
  paramsStreamHyps :
    ∀ desc, l.paramsDesc? = some desc →
    ∀ root, l.firInput.exports[rootIdx]? = some root →
    ∀ lpRun, l.loweredPreFuse? = some lpRun →
      let entryLocal := l.paramsEntryName?.getD (entryName 0)
      let firLow : Program := { l.firWork with exports := [] }
      desc.matches l.firWork l.lowered.cert root = true ∧
      paramsBigRepClean l.firWork l.lowered.cert l.bigNatPlan desc root = true ∧
      bigCoreProgram firLow l.lowered.cert l.bigNatPlan = true ∧
      desc.matches firLow l.lowered.cert root = true ∧
      paramsBigRepClean firLow l.lowered.cert l.bigNatPlan desc root = true ∧
      ParamsEntry.paramsEntryStreamFn desc entryLocal (funName root) ∈ lpRun.program.functions ∧
      ParamsEntry.checkU32Fn ∈ lpRun.program.functions ∧
      ParamsEntry.readDigestFn desc ∈ lpRun.program.functions ∧
      ParamsEntry.readKeyedBytesStreamFn desc ∈ lpRun.program.functions ∧
      ParamsEntry.readKeyedTagsFn desc ∈ lpRun.program.functions ∧
      ParamsEntry.readParamsStreamFn desc ∈ lpRun.program.functions ∧
      (∀ spec, l.aliasSpec? = some spec →
        Gadgets.WorldHasFn l.prepared.environment.source.world spec.entry
          ParamsEntry.paramsEntryParamNames
          (.call (qualified entryLocal) (some [])
            (ParamsEntry.paramsEntryParamNames.map (Aiur.Generic.Expr.var (α := Driver.F)))))
  frontPresent : ∃ fr, front? = some fr
  frontHyps :
    ∀ fr, front? = some fr →
    ∀ desc, l.paramsDesc? = some desc →
      fr.levels.fir = l.firInput ∧
      checkFrontPureVerifyRootName fr rootIdx expectedRootName = true ∧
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

private theorem certifiedCutoverChecks_fusedStream_implies_hyps_aux
    (l : Driver.TypedLinked) (fuelEraseMin : Nat)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    {expectedRootName : String} (constFoldEnabled : Bool)
    (hElim : l.byteListElimFired = true)
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx front?
      allowlist? expectedRootName constFoldEnabled true true true).mandatoryOk = true) :
    CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx front?
        constFoldEnabled expectedRootName ∧
      CertifiedBindingsAllowlistProp l allowlist? := by
  unfold CertifiedCutoverReport.mandatoryOk evaluateCertifiedCutoverChecks evaluateCertifiedChecks at h
  dsimp only at h
  rw [hElim] at h
  simp only [Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoCF, hFuel⟩, hDead⟩, hPoly⟩, ⟨hSplit, hDeadJp⟩⟩, hBC⟩,
    _hWR⟩, hTWFinal⟩, hKpB⟩, hEmptyB⟩, hP4Root⟩, hSkipNP⟩, hSkipIO⟩, _hNoCallsSkip⟩,
    _hTierPre⟩, _hNoDolC⟩, _hProgNG⟩, _hNoDolM⟩, hLibExc⟩, hFusedGate⟩, hFloor55⟩, hFusedBig⟩,
    hB3W⟩, hIxIO⟩, hAliasSel⟩, hParamsAct⟩, hMatch⟩, hClean⟩, hFnsOrR⟩, hBCLow⟩, hMatchLow⟩,
    hCleanLow⟩, _hEntryFn⟩, hAliasW⟩, hFrontProv⟩, hFirEq⟩, hRootNm⟩, hCIdsFound⟩, hArity⟩,
    hCtors⟩, hDescOk⟩, hP4Ok⟩, hBytesPrim⟩, hCodecPrim⟩, hNoRecPtr⟩, hAllowlist⟩ := h
  have hAllowProp : CertifiedBindingsAllowlistProp l allowlist? :=
    checkTypedLinkedBindingsAllowlist_sound hAllowlist
  have hFloor : FuelErase.minFuel55Bound ≤ fuelEraseMin := of_decide_eq_true hFloor55
  have hCFStep : ConstFoldProof.ConstFoldStep l.firBase l.firWork l.lowered.cert constFoldEnabled := by
    cases constFoldEnabled with
    | false =>
      exact .refl (Driver.firProgramEq_eq hNoCF).symm
    | true =>
      dsimp only at hNoCF
      rcases (Bool.or_eq_true _ _).mp hNoCF with hEq | hFold
      · exact .foldUnchanged (Driver.firProgramEq_eq hEq).symm
      · simp only [Bool.and_eq_true] at hFold
        exact .fold (Driver.firProgramEq_eq hFold.1).symm hFold.2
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
      l.firSplit = l.firPoly ∨
      SplitFastpath.checkSplitProgram l.firPoly l.firSplit = true := by
    rcases (Bool.or_eq_true _ _).mp hSplit with hEq | hChk
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr hChk
  have hDeadJpStep : FirPassCompose.DeadJpStep l.firSplit l.firBase := by
    rcases (Bool.or_eq_true _ _).mp hDeadJp with hEq | hErase
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr (Driver.firProgramEq_eq hErase).symm
  refine ⟨
    { byteListElimFired := hElim
      fuelFloor55 := hFloor
      firChain := ⟨hFuelChain, hDeadChain, hPolyChain, hSplitChain⟩
      deadJpStep := hDeadJpStep
      constFoldStep := hCFStep
      bigCore := hBC
      typedWorldFinal := hTWFinal
      kernelPrimWorld := fun hne => by
        rw [hne, Bool.false_or] at hKpB
        exact hKpB
      emptyBindings := fun he => by
        rw [he, Bool.not_true, Bool.false_or] at hEmptyB
        exact List.isEmpty_iff.mp hEmptyB
      skipNonProg := hSkipNP
      skipNonIxVMIO := hSkipIO
      libNoProgExcept := hLibExc
      blake3World := hB3W
      ixvmIOWorld := WitnessIO.ixvmIOWorld_of_blake3 (Blake3Spec.blake3LibraryWorld_of_check hB3W) hIxIO
      aliasSelected := aliasSelected_of_check hAliasSel
      rootInfo := checkP4Root_sound hP4Root
      fusedStreamHyps := by
        cases hPre : l.loweredPreFuse? with
        | none => rw [hPre] at hFusedGate; cases hFusedGate
        | some lpRun =>
          rw [hPre] at hFusedGate hFusedBig
          dsimp only at hFusedGate hFusedBig
          simp only [Option.getD_some, Bool.and_eq_true] at hFusedGate
          obtain ⟨hDynDrv, hU32Chk⟩ := hFusedGate
          cases hRaw : l.loweredRaw? with
          | none => rw [hRaw] at hFusedBig; cases hFusedBig
          | some lpOrig =>
            rw [hRaw] at hFusedBig
            dsimp only at hFusedBig
            simp only [Bool.and_eq_true, beq_iff_eq] at hFusedBig
            obtain ⟨⟨⟨hTierEq, hTierOrig⟩, _hKpBig⟩, hStageAB⟩ := hFusedBig
            have hNdRun : (lpRun.program.functions.map (·.name)).Nodup := by
              have hCopy := hDynDrv
              unfold InlineFuseNonVac.checkInlineFuseDriverExceptDynamic at hCopy
              dsimp only at hCopy
              simp only [Bool.and_eq_true, and_assoc] at hCopy
              exact (InlineFuseProof.checkInlineFuseSideCondExceptDynamic_sound hCopy.2.1).nodup
            have hU32Spec : InlineFuseDriverBridge.U32WorldSpecBounded
                (InlineFuseDriverBridge.unfusedWorldExcept
                  (match l.aliasSpec? with | some spec => [spec.entry] | none => [])
                  l.prepared.environment.source.world
                  (InlineFuseNonVac.coreFnsAug lpRun.program.functions l.profileRows))
                InlineFuseDriverBridge.u32SpecDepth := by
              unfold checkU32WorldSpecUnfusedExceptOk at hU32Chk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hU32Chk
              obtain ⟨⟨⟨⟨⟨⟨hSkipU32, hTier32⟩, hExtra⟩, hLibT⟩, hLibNP⟩, hNdAug⟩, hHelpAug⟩ := hU32Chk
              exact InlineFuseDriverBridge.u32WorldSpecBounded_unfusedWorldExcept_of_check
                TypedGadgets.fieldCompatible64_goldilocks hSkipU32 hTier32 hExtra hLibT hLibNP
                hNdAug hHelpAug
            refine ⟨lpOrig, lpRun, rfl, rfl, hTierEq, hTierOrig, hNdRun, ?_, hDynDrv, hU32Spec⟩
            intro desc hDesc root hRoot
            rw [hDesc, hRoot] at hStageAB
            dsimp only at hStageAB
            simp only [Bool.and_eq_true] at hStageAB
            obtain ⟨hDescEn, hRootSig, hBridge⟩ := checkStreamElimStageAGate_sound hStageAB.2
            exact ⟨LinkPasses.runSubStream_of_checkRunSubStream hStageAB.1, hDescEn, hRootSig, hBridge⟩
      paramsActive := by
        cases hD : l.paramsDesc? with
        | none => rw [hD] at hParamsAct; cases hParamsAct
        | some desc => exact ⟨desc, rfl⟩
      paramsStreamHyps := fun desc hDesc root hRoot lpRun hPre => by
        rw [hDesc, hRoot] at hMatch hClean hFnsOrR hMatchLow hCleanLow
        rw [hDesc] at hAliasW
        dsimp only at hMatch hClean hFnsOrR hMatchLow hCleanLow hAliasW
        rw [hPre] at hFnsOrR
        simp only [Option.getD_some, ↓reduceIte] at hFnsOrR
        obtain ⟨hEntryMem, hR2, hR3, hR4, hR5, hR6⟩ := checkParamsStreamFnsMem_sound hFnsOrR
        refine ⟨hMatch, hClean, hBCLow, hMatchLow, hCleanLow,
          hEntryMem, hR2, hR3, hR4, hR5, hR6, fun spec hSpec => ?_⟩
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

/-- Soundness of `evaluateCertifiedCutoverChecks` for Stage-A zero-copy stream-entry fused builds
(`inlineFuse = true`, `l.byteListElimFired = true`, certified `DeadJpErase`, optional certified
`--const-fold`). -/
theorem certifiedCutoverChecks_fusedStream_implies_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (constFoldEnabled : Bool) {expectedRootName : String}
    (hElim : l.byteListElimFired = true)
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx front?
      none expectedRootName constFoldEnabled true true true).mandatoryOk = true) :
    CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx front?
      constFoldEnabled expectedRootName :=
  (certifiedCutoverChecks_fusedStream_implies_hyps_aux l fuelEraseMin rootIdx
    front? none constFoldEnabled hElim h).1

end S6CutoverGate

/-! ## Section 4c: General (Non-`--params-entry`) Certified Build Gate -/

section GeneralCertifiedGate

/-- Complete decidable certified-build gate report for general (non-`--params-entry`) builds
without an IxVM-specific `CD3RootAgreement` proof (`S1-08` + `S1-01` + `S1-05` + `S1-12`):
- `shapeCheckCanonOk`: canonical first-order shape check (`Driver.shapeCheckCanon fr.levels arity`),
  ruling out both stuck sources (`NeverStuck`) and unboxed single-field wrapper spoofing (`S1-05`),
- `noOpaqueOk`: no `opaqueByValue` entries on `fr.levels.src` (`S1-12`),
- `noGuessesOk`: no unverified Tier-2 `guess` entries on `fr.levels.src`,
- `noCsimpOk`: no `.csimp` resolve entries on `fr.levels.src` (matching `Ground.Check.noCsimpB`),
- `noArrayLimbOk`: no native-only `.array`/`.limb` resolve entries on `fr.levels.src`,
- `frontFirMatchesInputOk`: `Driver.firProgramEq fr.levels.fir l.firInput`,
- `noConstFoldOk`: `Driver.firProgramEq l.firBase l.firWork` (no unproved constant folding),
- `fuelEraseOk`, `deadFieldEraseOk`, `polyCloneOk`, `splitProgramOk`: all 4 `FirPassCompose.FirChain` stages,
- `worldOk`: `TypedWorld.checkTypedWorld s l.lowered && (Driver.typedWorldReport l).ok`,
- `unfusedOnlyOk`: `!inlineFuseEnabled`,
- `unfusedBigLoweredWorldOk`: `l.loweredRaw? = some lpRaw` and `checkUnfusedBigLoweredWorld`,
- `rootExportOk`: root 0 is exported in both `fr.levels.fir` and `l.firWork`. -/
structure GeneralCertifiedReport where
  shapeCheckCanonOk : Bool
  noOpaqueOk : Bool
  noGuessesOk : Bool
  noCsimpOk : Bool
  noArrayLimbOk : Bool
  frontFirMatchesInputOk : Bool
  noConstFoldOk : Bool
  fuelEraseOk : Bool
  deadFieldEraseOk : Bool
  polyCloneOk : Bool
  splitProgramOk : Bool
  worldOk : Bool
  unfusedOnlyOk : Bool
  unfusedBigLoweredWorldOk : Bool
  rootExportOk : Bool
  /-- Decidable `S3-5` gate: `l.ptrEqWrapFns = []` or `checkReflEqProgramCtorBounded = true`. -/
  ptrEqCtorBoundedOk : Bool
  /-- Decidable `S3-4` gate: every Tier-2 guess entry in `fr.levels.src.table.guess` has `comp?.isSome`. -/
  guessesCompleteOk : Bool
  /-- `BigNatWholeProof.bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan`: the `hbc`
  hypothesis of the `BigNatClaim` headlines for the lowering the link uses. This fragment
  excludes `.w32`/`.w64` cases. The word-capable proof uses `bigWordCoreProgram`. -/
  bigCoreOk : Bool
  /-- `TypedBackward.exportParamsOk l.firWork l.lowered.cert` (the headlines' `hexpOk`). -/
  exportParamsOk : Bool
  /-- `!l.bigNatPlan.isEmpty || l.boundFunIds.isEmpty` (the headlines' `hEmpty`). -/
  emptyBindingsOk : Bool
  /-- `checkP4Root l.firInput l.firWork l.fuelErase.plan 0` (the headlines' `hplan`, with the
  root present in the final program). -/
  p4RootOk : Bool
  /-- Decidable `S8-02` gate (MANDATORY in `mandatoryOk`): every linked/scheduled intrinsic
  matches the 32 `CertifiedBindingKind` symbols (31 in the shipped `ixvm-c` allowlist) and
  (when supplied) the content-address-pinned allowlist. -/
  certifiedBindingsAllowlistOk : Bool := true
  /-- True iff `FuelErase.minFuel55Bound ≤ fuelEraseMin` (`2^55` floor, Finding 5B). -/
  fuelFloor55Ok : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Fail-closed mandatory gate for general (non-`--params-entry`) `--certified-build` targets
(`S1-08` + `S1-01` + `S3-4` + `S3-5` + `S8-02`), plus the decidable hypotheses of the `BigNatClaim`
headlines (`bigCoreProgram`, `exportParamsOk`, empty bindings, root fuel plan, `2^55` fuel floor,
and certified bindings allowlist). -/
def GeneralCertifiedReport.mandatoryOk (r : GeneralCertifiedReport) : Bool :=
  r.shapeCheckCanonOk &&
  r.noOpaqueOk &&
  r.noGuessesOk &&
  r.noCsimpOk &&
  r.noArrayLimbOk &&
  r.frontFirMatchesInputOk &&
  r.noConstFoldOk &&
  r.fuelEraseOk &&
  r.deadFieldEraseOk &&
  r.polyCloneOk &&
  r.splitProgramOk &&
  r.worldOk &&
  r.unfusedOnlyOk &&
  r.unfusedBigLoweredWorldOk &&
  r.rootExportOk &&
  r.ptrEqCtorBoundedOk &&
  r.guessesCompleteOk &&
  r.bigCoreOk &&
  r.exportParamsOk &&
  r.emptyBindingsOk &&
  r.p4RootOk &&
  r.certifiedBindingsAllowlistOk &&
  r.fuelFloor55Ok

/-- Human-readable list of failed mandatory general certified-build checks. -/
def GeneralCertifiedReport.failedMandatory (r : GeneralCertifiedReport) : List String :=
  let checks : List (String × Bool) :=
    [("shapeCheckCanon", r.shapeCheckCanonOk),
     ("noOpaque", r.noOpaqueOk),
     ("noGuesses", r.noGuessesOk),
     ("noCsimp", r.noCsimpOk),
     ("noArrayLimb", r.noArrayLimbOk),
     ("frontFirEqInput", r.frontFirMatchesInputOk),
     ("noConstFold", r.noConstFoldOk),
     ("fuelErase", r.fuelEraseOk),
     ("deadFieldErase", r.deadFieldEraseOk),
     ("checkCloneProgram", r.polyCloneOk),
     ("checkSplitProgram", r.splitProgramOk),
     ("typedWorld", r.worldOk),
     ("unfusedOnly(!inlineFuse)", r.unfusedOnlyOk),
     ("checkUnfusedBigLoweredWorld(lpRaw)", r.unfusedBigLoweredWorldOk),
     ("rootExport0", r.rootExportOk),
     ("ptrEqCtorBounded", r.ptrEqCtorBoundedOk),
     ("guessesComplete", r.guessesCompleteOk),
     ("bigCoreProgram", r.bigCoreOk),
     ("exportParamsOk", r.exportParamsOk),
     ("emptyBindings", r.emptyBindingsOk),
     ("p4Root", r.p4RootOk),
     ("certifiedBindingsAllowlist", r.certifiedBindingsAllowlistOk),
     ("fuelFloor>=2^55", r.fuelFloor55Ok)]
  (checks.filter (!·.2)).map Prod.fst

/-- Evaluate every decidable general certified-build check on `(l, fr, arity, allowlist?)`
(`S1-08` + `S1-01` + `S8-02`). -/
def evaluateGeneralCertifiedChecks (l : Driver.TypedLinked) (fr : Driver.Front) (arity : Nat)
    (fuelEraseMin : Nat := FuelErase.minFuel55Bound)
    (inlineFuseEnabled : Bool := false)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist := none)
    (constFoldEnabled : Bool := false)
    (deadJpEraseEnabled : Bool := false) :
    GeneralCertifiedReport :=
  let s := l.prepared.environment.source
  let shapeCheckCanonOk := Driver.shapeCheckCanon fr.levels arity
  let noOpaqueOk := fr.levels.src.table.opaqueByValue.toList.isEmpty
  let noGuessesOk := fr.levels.src.table.guess.toList.isEmpty
  let noCsimpOk := fr.levels.src.table.resolve.toList.all fun (_, r) =>
    match r with | .csimp .. => false | _ => true
  let noArrayLimbOk := fr.levels.src.table.resolve.toList.all fun (_, r) =>
    Driver.aiurSupportedResolve r
  let frontFirMatchesInputOk := Driver.firProgramEq fr.levels.fir l.firInput
  let noConstFoldOk := match constFoldEnabled with
    | true =>
      Driver.firProgramEq l.firBase l.firWork ||
      (Driver.firProgramEq (ConstFoldProof.constFoldProg l.firBase l.lowered.cert) l.firWork &&
       ConstFoldProof.checkConstFold l.firBase l.lowered.cert)
    | false => Driver.firProgramEq l.firBase l.firWork
  let fuelEraseOk :=
    Driver.firProgramEq l.firInput l.fuelErase.program ||
    match FuelErase.eraseProgram? l.firInput l.fuelErase.plan fuelEraseMin false with
    | some P1 => Driver.firProgramEq P1 l.fuelErase.program
    | none => false
  let deadFieldEraseOk :=
    Driver.firProgramEq l.fuelErase.program l.firDead ||
    match DeadFieldErase.eraseProgram? l.fuelErase.program l.deadIsDead with
    | some P2 => Driver.firProgramEq P2 l.firDead
    | none => false
  let polyCloneOk :=
    Driver.firProgramEq l.firDead l.firPoly ||
    PolyFunSpecialize.checkCloneProgram l.firDead l.firPoly l.polyOrigOf
  let splitProgramOk := match deadJpEraseEnabled with
    | true =>
      (Driver.firProgramEq l.firPoly l.firSplit ||
       SplitFastpath.checkSplitProgram l.firPoly l.firSplit) &&
      (Driver.firProgramEq l.firSplit l.firBase ||
       Driver.firProgramEq (DeadJpErase.eraseProgram l.firSplit).1 l.firBase)
    | false =>
      Driver.firProgramEq l.firPoly l.firBase ||
      SplitFastpath.checkSplitProgram l.firPoly l.firBase
  let worldOk := TypedWorld.checkTypedWorld s l.lowered && (Driver.typedWorldReport l).ok
  let unfusedOnlyOk := !inlineFuseEnabled
  let unfusedBigLoweredWorldOk := match l.loweredRaw? with
    | some lpRaw => checkUnfusedBigLoweredWorld s lpRaw l.bigNatPlan l.boundFunIds
    | none => false
  let rootExportOk := fr.levels.fir.exports[0]?.isSome && l.firWork.exports[0]?.isSome
  let ptrEqCtorBoundedOk :=
    checkPtrEqCtorBounded l &&
    checkActivePtrEqCtorBounded l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan
  let guessesCompleteOk := checkGuessesComplete fr.levels.src
  let bigCoreOk := bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan
  let exportParamsOk := TypedBackward.exportParamsOk l.firWork l.lowered.cert
  let emptyBindingsOk := !l.bigNatPlan.isEmpty || l.boundFunIds.isEmpty
  let p4RootOk := checkP4Root l.firInput l.firWork l.fuelErase.plan 0
  let certifiedBindingsAllowlistOk := checkTypedLinkedBindingsAllowlist l allowlist?
  let fuelFloor55Ok := decide (FuelErase.minFuel55Bound ≤ fuelEraseMin)
  { shapeCheckCanonOk
    noOpaqueOk
    noGuessesOk
    noCsimpOk
    noArrayLimbOk
    frontFirMatchesInputOk
    noConstFoldOk
    fuelEraseOk
    deadFieldEraseOk
    polyCloneOk
    splitProgramOk
    worldOk
    unfusedOnlyOk
    unfusedBigLoweredWorldOk
    rootExportOk
    ptrEqCtorBoundedOk
    guessesCompleteOk
    bigCoreOk
    exportParamsOk
    emptyBindingsOk
    p4RootOk
    certifiedBindingsAllowlistOk
    fuelFloor55Ok }

/-- Aiur/`FrontFir` view for `IxCC.Correct.groundCheck` (definitionally equal to
`GroundCompose.firView`, without importing the heavy proof/model modules). -/
def firView (src : IxCC.Src.Program) : IxCC.Correct.View
  | some (.nat n) => some (some (.nat n))
  | some (.ctor cid []) =>
    match src.roots.head? with
    | some (_, root) =>
      match (IxCC.Correct.resultCtors src root).idxOf? cid with
      | some t => some (some (.ctor t []))
      | none => some none
    | none => some none
  | _ => some none

/-- Production `Denotes`-free pipeline grounding check on a `Driver.Front` artifact (`B-3`):
runs `IxCC.Correct.groundCheck` at root 0 with `firView fr.levels.src`. -/
def groundCheckFront (fr : Driver.Front) :
    Except String (Ixon.Address × IxCC.Correct.Abi) :=
  match fr.levels.src.roots.head? with
  | none => .error "noRoot: root 0 missing from checked source"
  | some (target, _) =>
    match IxCC.Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked
        fr.cert.relevance (firView fr.levels.src) target with
    | .ok abi => .ok (target, abi)
    | .error reason => .error reason

/-- Specification of `groundCheckFront`: unpacks root 0's target address, root `CId`, and the
successful `IxCC.Correct.groundCheck` witness at `firView fr.levels.src`. -/
theorem groundCheckFront_spec {fr : Driver.Front} {target : Ixon.Address} {abi : IxCC.Correct.Abi}
    (h : groundCheckFront fr = .ok (target, abi)) :
    ∃ root : IxCC.Src.CId,
      fr.levels.src.roots.head? = some (target, root) ∧
      IxCC.Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked
        fr.cert.relevance (firView fr.levels.src) target = .ok abi := by
  unfold groundCheckFront at h
  cases hhd : fr.levels.src.roots.head? with
  | none => rw [hhd] at h; cases h
  | some ar =>
    rcases ar with ⟨addr, root⟩
    rw [hhd] at h
    dsimp only at h
    cases hg : IxCC.Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked
        fr.cert.relevance (firView fr.levels.src) addr with
    | error _ => rw [hg] at h; cases h
    | ok abi' =>
      rw [hg] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨root, rfl, hg⟩

/-- Bundle of decidable soundness hypotheses formally discharged whenever
`(evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled none false deadJpEraseEnabled).mandatoryOk = true`
(`S1-08` + `S1-01` + `S1-05` + `S1-12` + `B-4`).
When `deadJpEraseEnabled = true` (as in `Main.lean`), `firChain` ends at `l.firSplit` and
`deadJpStep` bridges `l.firSplit` to `l.firBase` via `FirPassCompose.DeadJpStep` (zero clock/depth
slack); when `deadJpEraseEnabled = false` (default), `firChain` ends definitionally at `l.firBase`. -/
structure GeneralCertifiedHyps (l : Driver.TypedLinked) (fr : Driver.Front)
    (arity : Nat) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (deadJpEraseEnabled : Bool := false) : Prop where
  shapeCheckCanon : Driver.shapeCheckCanon fr.levels arity = true
  shapeCheck : Driver.shapeCheck fr.levels arity = true
  shapeCanonSpec :
    ∃ addr c,
      fr.levels.src.roots[0]? = some (addr, c) ∧
      (Progress.checkShapeCanonNat fr.levels.src (IxCC.SrcShape.Produce.produce fr.levels.src c) 0 arity = true ∨
        ∃ D, Progress.checkShapeCanonEnum fr.levels.src (IxCC.SrcShape.Produce.produce fr.levels.src c) 0 arity D = true)
  neverStuck :
    ∀ ns : List Nat, ns.length = arity →
      Compose.NeverStuck ⟨fr.levels.src, fr.levels.checked⟩ (0, ns)
  noOpaque : ∀ c, fr.levels.src.table.isOpaqueByValue c = false
  noOpaqueBounded : ∀ c, c < fr.levels.src.size → fr.levels.src.table.isOpaqueByValue c = false
  validateNoOpaque : IxCC.Src.Table.validateNoOpaque fr.levels.src = .ok ()
  noGuesses : ∀ c, fr.levels.src.table.guessOf c = none
  noCsimp : ∀ c g us thm, fr.levels.src.table.resolveOf c ≠ some (.csimp g us thm)
  noArrayLimb : ∀ c r, fr.levels.src.table.resolveOf c = some r → Driver.aiurSupportedResolve r = true
  frontFirEq : fr.levels.fir = l.firInput
  constFoldEq : l.firWork = l.firBase
  firChain :
    FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly
      (cond deadJpEraseEnabled l.firSplit l.firBase)
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf
  deadJpStep :
    FirPassCompose.DeadJpStep
      (cond deadJpEraseEnabled l.firSplit l.firBase)
      l.firBase
  unfused : inlineFuseEnabled = false
  typedWorld : TypedWorld.checkTypedWorld l.prepared.environment.source l.lowered = true
  worldReport : (Driver.typedWorldReport l).ok = true
  kernelPrimWorld :
    l.bigNatPlan.isEmpty = false →
    KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true
  unfusedBigLoweredWorld :
    ∃ lpRaw,
      l.loweredRaw? = some lpRaw ∧
      checkUnfusedBigLoweredWorld l.prepared.environment.source lpRaw l.bigNatPlan l.boundFunIds = true
  rootExport : ∃ g0 g4, fr.levels.fir.exports[0]? = some g0 ∧ l.firWork.exports[0]? = some g4
  ptrEqCtorBounded :
    l.ptrEqWrapFns = [] ∨
    PtrEqReflect.checkReflEqProgramCtorBounded l.firWork l.lowered.cert
      (PtrEqReflect.discoverPtrEqCands l.firWork l.lowered.cert) = true
  ptrEqClockBudget :
    BigNatWholeProof.BigPtrEqClockBudgetRelative l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan
      (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
  guessesComplete : ∀ c g, fr.levels.src.table.guessOf c = some g → g.comp?.isSome = true
  bigCore : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true
  exportParams : TypedBackward.exportParamsOk l.firWork l.lowered.cert = true
  emptyBindings : l.bigNatPlan.isEmpty = true → l.boundFunIds = []
  p4Root : checkP4Root l.firInput l.firWork l.fuelErase.plan 0 = true
  rootInfo :
    ∃ root fd,
      l.firInput.exports[0]? = some root ∧
      root ∈ l.firInput.exports ∧
      l.firWork.fun? root = some fd ∧
      root < l.firWork.size ∧
      l.fuelErase.plan.get? root = none
  certifiedBindingsAllowlist : CertifiedBindingsAllowlistProp l none
  fuelFloor55 : FuelErase.minFuel55Bound ≤ fuelEraseMin

private theorem generalCertifiedChecks_implies_hyps_aux
    (l : Driver.TypedLinked) (fr : Driver.Front) (arity : Nat)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (allowlist? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    {deadJpEraseEnabled : Bool}
    (h : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled allowlist?
      false deadJpEraseEnabled).mandatoryOk = true) :
    GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled deadJpEraseEnabled ∧
      CertifiedBindingsAllowlistProp l allowlist? := by
  unfold GeneralCertifiedReport.mandatoryOk evaluateGeneralCertifiedChecks at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hShapeCanon, hNoOpaque⟩, hNoGuesses⟩, hNoCsimp⟩, hNoArrayLimb⟩,
    hFirEq⟩, hNoCF⟩, hFuel⟩, hDead⟩, hPoly⟩, hSplit⟩, hWorld⟩, hUnfOnly⟩, hUnfBig⟩,
    hRootExp⟩, hPtrCtor⟩, hGuessComp⟩, hBigCore⟩, hExpParams⟩, hEmptyB⟩, hP4Root⟩, hAllowlist⟩, hFuelFloor⟩ := h
  obtain ⟨hPtrWrap, hPtrActive⟩ := hPtrCtor
  have hChkWork : IxCC.Fir.Shape.Checked l.firWork l.lowered.cert :=
    BigNatWholeProof.bigCoreProgram_checked hBigCore
  have hAllowProp : CertifiedBindingsAllowlistProp l allowlist? :=
    checkTypedLinkedBindingsAllowlist_sound hAllowlist
  have hNoOpVal : IxCC.Src.Table.validateNoOpaque fr.levels.src = .ok () := by
    unfold IxCC.Src.Table.validateNoOpaque
    rw [List.isEmpty_iff.mp hNoOpaque]
    rfl
  have hNoOpAll : ∀ c, fr.levels.src.table.isOpaqueByValue c = false :=
    IxCC.Src.Table.validateNoOpaque_spec hNoOpVal
  have hNIF : inlineFuseEnabled = false := by
    cases inlineFuseEnabled with
    | false => rfl
    | true => cases hUnfOnly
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
  have hSplitAndDeadJp :
      (cond deadJpEraseEnabled l.firSplit l.firBase = l.firPoly ∨
        SplitFastpath.checkSplitProgram l.firPoly
          (cond deadJpEraseEnabled l.firSplit l.firBase) = true) ∧
      FirPassCompose.DeadJpStep
        (cond deadJpEraseEnabled l.firSplit l.firBase)
        l.firBase := by
    cases deadJpEraseEnabled with
    | false =>
      dsimp only [cond] at hSplit ⊢
      refine ⟨?_, FirPassCompose.DeadJpStep.refl l.firBase⟩
      rcases (Bool.or_eq_true _ _).mp hSplit with hEq | hChk
      · exact Or.inl (Driver.firProgramEq_eq hEq).symm
      · exact Or.inr hChk
    | true =>
      dsimp only [cond] at hSplit ⊢
      obtain ⟨hSp, hDj⟩ := (Bool.and_eq_true _ _).mp hSplit
      constructor
      · rcases (Bool.or_eq_true _ _).mp hSp with hEq | hChk
        · exact Or.inl (Driver.firProgramEq_eq hEq).symm
        · exact Or.inr hChk
      · rcases (Bool.or_eq_true _ _).mp hDj with hEq | hErase
        · exact Or.inl (Driver.firProgramEq_eq hEq).symm
        · exact Or.inr (Driver.firProgramEq_eq hErase).symm
  simp only [Option.isSome_iff_exists] at hRootExp
  obtain ⟨⟨g0, hg0⟩, ⟨g4, hg4⟩⟩ := hRootExp
  have hUnfEx :
      ∃ lpRaw,
        l.loweredRaw? = some lpRaw ∧
        checkUnfusedBigLoweredWorld l.prepared.environment.source lpRaw l.bigNatPlan l.boundFunIds = true := by
    cases hRaw : l.loweredRaw? with
    | none => rw [hRaw] at hUnfBig; cases hUnfBig
    | some lpRaw =>
      rw [hRaw] at hUnfBig
      exact ⟨lpRaw, rfl, hUnfBig⟩
  have hKpWorld :
      l.bigNatPlan.isEmpty = false →
      KernelPrimSpec.checkKernelPrimWorld l.prepared.environment.source = true := by
    intro hne
    obtain ⟨lpRaw, _, hUnf⟩ := hUnfEx
    simp only [checkUnfusedBigLoweredWorld, Bool.and_eq_true] at hUnf
    have hKpB := hUnf.1.2
    rw [hne, Bool.false_or] at hKpB
    exact hKpB
  refine ⟨
    { shapeCheckCanon := hShapeCanon
      shapeCheck := Driver.shapeCheckCanon_implies_shapeCheck hShapeCanon
      shapeCanonSpec := Driver.shapeCheckCanon_spec hShapeCanon
      neverStuck := fun ns hlen => Driver.shapeCheckCanon_neverStuck (hlen ▸ hShapeCanon)
      noOpaque := hNoOpAll
      noOpaqueBounded := fun c _ => hNoOpAll c
      validateNoOpaque := hNoOpVal
      noGuesses := fun c => by
        cases hg : fr.levels.src.table.guessOf c with
        | none => rfl
        | some g =>
          have hmem := IxCC.Src.Table.natMap_mem_toList_of_get? hg
          rw [List.isEmpty_iff.mp hNoGuesses] at hmem
          cases hmem
      noCsimp := fun c g us thm hres => by
        have hmem := IxCC.Src.Table.natMap_mem_toList_of_get? hres
        have hok := List.all_eq_true.mp hNoCsimp (c, .csimp g us thm) hmem
        cases hok
      noArrayLimb := fun c r hres =>
        List.all_eq_true.mp hNoArrayLimb (c, r) (IxCC.Src.Table.natMap_mem_toList_of_get? hres)
      frontFirEq := Driver.firProgramEq_eq hFirEq
      constFoldEq := hCF
      firChain := ⟨hFuelChain, hDeadChain, hPolyChain, hSplitAndDeadJp.1⟩
      deadJpStep := hSplitAndDeadJp.2
      unfused := hNIF
      typedWorld := hWorld.1
      worldReport := hWorld.2
      kernelPrimWorld := hKpWorld
      unfusedBigLoweredWorld := hUnfEx
      rootExport := ⟨g0, g4, hg0, hg4⟩
      ptrEqCtorBounded := checkPtrEqCtorBounded_sound hPtrWrap
      ptrEqClockBudget := bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded hChkWork hPtrActive
      guessesComplete := checkGuessesComplete_sound hGuessComp
      bigCore := hBigCore
      exportParams := hExpParams
      emptyBindings := fun hE => by
        rw [hE] at hEmptyB
        simp only [Bool.not_true, Bool.false_or] at hEmptyB
        exact List.isEmpty_iff.mp hEmptyB
      p4Root := hP4Root
      rootInfo := checkP4Root_sound hP4Root
      certifiedBindingsAllowlist := certifiedBindingsAllowlistProp_weaken_none hAllowProp
      fuelFloor55 := of_decide_eq_true hFuelFloor },
    hAllowProp⟩

/-- **Soundness of the general (non-`--params-entry`) certified-build gate
(`generalCertifiedChecks_implies_hyps`, `S1-08` + `S1-01` + `S3-4` + `S3-5` + `B-4` + `S8-02`)**:
passing `(evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true`
formally proves canonical first-order shape progress (`shapeCheckCanon`, `NeverStuck`), absence of
`opaqueByValue` / `.guess` / `.csimp` / `.array` / `.limb` entries, `FirChain`, `TypedWorld`,
`KernelPrimWorld`, unfused `BigLoweredWorld`, `ptrEqCtorBounded`, `BigPtrEqClockBudgetRelative`,
`guessesComplete`, `bigCoreProgram`, `exportParamsOk`, empty bindings, `checkP4Root`, `rootInfo`,
and the 23-binding allowlist invariant. -/
theorem generalCertifiedChecks_implies_hyps
    (l : Driver.TypedLinked) (fr : Driver.Front) (arity : Nat)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    {deadJpEraseEnabled : Bool}
    (h : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled none false
      deadJpEraseEnabled).mandatoryOk = true) :
    GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled deadJpEraseEnabled :=
  (generalCertifiedChecks_implies_hyps_aux l fr arity fuelEraseMin inlineFuseEnabled none h).1

/-- **Content-address-pinned `S8-02` soundness of `evaluateGeneralCertifiedChecks`**. -/
theorem generalCertifiedChecks_withAllowlist_implies_hyps
    (l : Driver.TypedLinked) (fr : Driver.Front) (arity : Nat)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (allowlist : CertifiedBindings23.CertifiedBindingAllowlist)
    {deadJpEraseEnabled : Bool}
    (h : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled (some allowlist)
      false deadJpEraseEnabled).mandatoryOk = true) :
    GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled deadJpEraseEnabled ∧
      CertifiedBindingsAllowlistProp l (some allowlist) :=
  generalCertifiedChecks_implies_hyps_aux l fr arity fuelEraseMin inlineFuseEnabled (some allowlist) h

end GeneralCertifiedGate

/-! ## Section 5: Standard Axiom Fences -/

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedBuildChecks_implies_decidable_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBuildChecks_implies_decidable_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.bigLoweredWorld_of_checkUnfused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigLoweredWorld_of_checkUnfused

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutoverChecks_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.groupedClockBoundVal_le_of_le_maxRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms groupedClockBoundVal_le_of_le_maxRows

/-- info: 'IxCC.AiurBackend.CertifiedBuild.inlineFuseClockBoundVal_le_of_le_maxRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuseClockBoundVal_le_of_le_maxRows

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55_grouped_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuel55_grouped_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55_inlineFuse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuel55_inlineFuse_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric_grouped_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuelParametric_grouped_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric_inlineFuse_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuelParametric_inlineFuse_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55_implies_parametric' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuel55_implies_parametric

/-- info: 'IxCC.AiurBackend.CertifiedBuild.groundCheckFront_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms groundCheckFront_spec

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertifiedChecks_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertifiedChecks_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkPtrEqCtorBounded_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPtrEqCtorBounded_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkGuessesComplete_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkGuessesComplete_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkResolvedGuessesComplete_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkResolvedGuessesComplete_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_strict_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutoverChecks_strict_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_opt_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutoverChecks_opt_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_fused_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutoverChecks_fused_implies_hyps

/-- info: 'IxCC.AiurBackend.Driver.linkTypedWithEnv_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Driver.linkTypedWithEnv_firChain

/-- info: 'IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Driver.linkTypedWithEnv_certified_firChain

/-- info: 'IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_preserves_unbound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Driver.linkTypedWithEnv_certified_preserves_unbound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkTypedLinkedBindingsAllowlist_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkTypedLinkedBindingsAllowlist_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_withAllowlist_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutoverChecks_withAllowlist_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertifiedChecks_withAllowlist_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertifiedChecks_withAllowlist_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.RowCapPin.admitsLogicalRows_discharges_groupedClockBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RowCapPin.admitsLogicalRows_discharges_groupedClockBound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.RowCapPin.admitsLogicalRows_discharges_inlineFuseClockBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RowCapPin.admitsLogicalRows_discharges_inlineFuseClockBound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.RowCapPin.isValid_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RowCapPin.isValid_bounds

/-- info: 'IxCC.AiurBackend.CertifiedBuild.RowCapPin.isValid_u32D_ge_16' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RowCapPin.isValid_u32D_ge_16

/-- info: 'IxCC.AiurBackend.CertifiedBuild.RowCapPin.admitsWeightedChipRows_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms RowCapPin.admitsWeightedChipRows_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.RowCapPin.admitsStarkLogDegrees_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RowCapPin.admitsStarkLogDegrees_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkPinJsonRowCap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkPinJsonRowCap_sound

/-! ## Section 11: `--certified-bindings-allowlist` Canonical Identity, Arity & Digest Validation (`P1-2`) -/

/-- Exact expected parameter arity of each of the 32 certified bindings in Lean / `Src` / `Fir`
(`P1-2` + Stage B, matching `IxVM/PureVerify.lean`, `IxVM/Wire.lean`,
`IxCK/Kernel/Checker/PrimOps.lean`, `Blake3Link`, `BytesPrimLink`, `CodecPrimLink`, and
`KernelPrimLink`). -/
def certifiedBindingExpectedArity : CertifiedBindings23.CertifiedBindingKind → Nat
  | .blake3Hash          => 1
  | .blake3HashWords     => 1
  | .blake3HashLeaf33    => 1
  | .blake3HashNode65    => 2
  | .bytesDigestWordsEq  => 2
  | .bytesByteCrumbs4    => 1
  | .primIntNeg          => 1
  | .primIntNatAbs       => 1
  | .primIntAdd          => 2
  | .primIntSub          => 2
  | .primIntMul          => 2
  | .primIntEdiv         => 2
  | .primIntEmod         => 2
  | .primIntBdiv         => 2
  | .primIntBmod         => 2
  | .primIntPow          => 2
  | .primBitVecToNat     => 2
  | .primBitVecUlt       => 3
  | .primStrEq           => 2
  | .primStrAppend       => 2
  | .primStrByteSize     => 1
  | .primStrLastChar     => 1
  | .primStrUtf8Encode   => 2
  | .bytesDigestToStream => 1
  | .bytesPrependDigest  => 2
  | .codecReadTag0       => 1
  | .codecReadTag2       => 1
  | .codecReadTag4       => 1
  | .codecReadAddr32     => 1
  | .codecReadBytesSlice => 2
  | .codecSkipBytesN     => 2
  | .codecWriteU32Le     => 2
  | .b2m16Compress64     => 9
  | .bytesPack16Mod      => 16

/-- Canonical pure Lean specification declaration name for each of the 32 certified bindings
under `--certified-build` (`P1-2` + Stage B). Strictly excludes placeholder circuit stubs
(`Wire.blake3Hash`, `Wire.blake3HashWords`). -/
def certifiedBindingCanonicalLeanName : CertifiedBindings23.CertifiedBindingKind → String
  | .blake3Hash          => "IxCCAiur.IxVM.blake3PureBytes"
  | .blake3HashWords     => "IxCCAiur.IxVM.blake3PureWords"
  | .blake3HashLeaf33    => "IxCCAiur.IxVM.hashLeaf33Pure"
  | .blake3HashNode65    => "IxCCAiur.IxVM.hashNode65Pure"
  | .bytesDigestWordsEq  => "IxCCAiur.IxVM.Wire.digestWordsEq"
  | .bytesByteCrumbs4    => "Ix.Kernel.byteCrumbs4"
  | .primIntNeg          => "Ix.Kernel.primIntNeg"
  | .primIntNatAbs       => "Ix.Kernel.primIntNatAbs"
  | .primIntAdd          => "Ix.Kernel.primIntAdd"
  | .primIntSub          => "Ix.Kernel.primIntSub"
  | .primIntMul          => "Ix.Kernel.primIntMul"
  | .primIntEdiv         => "Ix.Kernel.primIntEdiv"
  | .primIntEmod         => "Ix.Kernel.primIntEmod"
  | .primIntBdiv         => "Ix.Kernel.primIntBdiv"
  | .primIntBmod         => "Ix.Kernel.primIntBmod"
  | .primIntPow          => "Ix.Kernel.primIntPow"
  | .primBitVecToNat     => "Ix.Kernel.primBitVecToNat"
  | .primBitVecUlt       => "Ix.Kernel.primBitVecUlt"
  | .primStrEq           => "Ix.Kernel.primBytesEq"
  | .primStrAppend       => "Ix.Kernel.primBytesAppend"
  | .primStrByteSize     => "Ix.Kernel.primBytesLen"
  | .primStrLastChar     => "Ix.Kernel.primUtf8LastChar"
  | .primStrUtf8Encode   => "Ix.Kernel.primUtf8EncodePrepend"
  | .bytesDigestToStream => "IxCCAiur.IxVM.Wire.digestWordsToByteList"
  | .bytesPrependDigest  => "IxCCAiur.IxVM.Wire.prependDigestWords"
  | .codecReadTag0       => "IxCCAiur.IxVM.Wire.parseTagN0"
  | .codecReadTag2       => "IxCCAiur.IxVM.Wire.parseTagN2"
  | .codecReadTag4       => "IxCCAiur.IxVM.Wire.parseTagN4"
  | .codecReadAddr32     => "IxCCAiur.IxVM.Wire.parseAddrWords"
  | .codecReadBytesSlice => "IxCCAiur.IxVM.Wire.parseBytesN"
  | .codecSkipBytesN     => "IxCCAiur.IxVM.Wire.skipBytesN"
  | .codecWriteU32Le     => "IxCCAiur.IxVM.Wire.prependWordLE"
  | .b2m16Compress64     => "IxCCAiur.IxVM.B2M16Linear.compress64Words32"
  | .bytesPack16Mod      => "IxCCAiur.IxVM.B2M16Linear.pack16BytesMod"

theorem certifiedBindingCanonicalLeanName_mem_leanNames
    (k : CertifiedBindings23.CertifiedBindingKind) :
    certifiedBindingCanonicalLeanName k ∈ k.leanNames := by
  cases k <;> simp [certifiedBindingCanonicalLeanName, CertifiedBindings23.CertifiedBindingKind.leanNames]

theorem certifiedBindingCanonicalLeanNames_nodup :
    (CertifiedBindings23.all34CertifiedBindings.map certifiedBindingCanonicalLeanName).Nodup := by
  decide

/-- Parse a strict 128-hex (64-byte `B2M16`) Ixon address / digest pin. -/
def parseHexDigest64 (flag : String) (hex : String) : Except String IxCC.Ixon.Address :=
  if hex.length != 128 then
    .error s!"{flag}: invalid 128-hex digest '{hex}' (length {hex.length})"
  else
    match IxCC.Ixon.Address.fromString hex with
    | some a => .ok a
    | none => .error s!"{flag}: invalid hex digit in digest '{hex}'"

/-- Verify raw allowlist bytes against an optional expected BLAKE3 digest pin, returning the
canonical lowercase 64-hex `certified_bindings_allowlist_blake3` digest on success. -/
def checkAllowlistDigest (allowlistBytes : ByteArray)
    (expected? : Option IxCC.Ixon.Address) : Except String String :=
  let actual := IxCC.Ixon.Address.blake3Pure allowlistBytes
  match expected? with
  | none => .ok actual.toHex
  | some exp =>
    if actual == exp then .ok actual.toHex
    else .error s!"--certified-bindings-allowlist-digest mismatch (expected {exp.toHex}, got {actual.toHex})"

theorem checkAllowlistDigest_sound {bs : ByteArray} {exp? : Option IxCC.Ixon.Address} {hex : String}
    (h : checkAllowlistDigest bs exp? = .ok hex) :
    hex = (IxCC.Ixon.Address.blake3Pure bs).toHex ∧
    ∀ exp, exp? = some exp → IxCC.Ixon.Address.blake3Pure bs = exp := by
  unfold checkAllowlistDigest at h
  generalize IxCC.Ixon.Address.blake3Pure bs = actual at h ⊢
  cases exp? with
  | none =>
    cases h
    exact ⟨rfl, fun _ hnone => by cases hnone⟩
  | some exp =>
    dsimp only at h
    split at h
    · rename_i heq
      cases h
      exact ⟨rfl, fun exp' hsome => by cases hsome; exact beq_iff_eq.mp heq⟩
    · cases h

/-- Decidable uniqueness check for a `CertifiedBindingAllowlist`: true iff all addresses are
pairwise distinct AND all `CertifiedBindingKind` symbols are pairwise distinct. -/
def checkAllowlistUnique : CertifiedBindings23.CertifiedBindingAllowlist → Bool
  | [] => true
  | p :: rest =>
    !(rest.any fun q => q.addr == p.addr || q.kind == p.kind) && checkAllowlistUnique rest

theorem checkAllowlistUnique_sound :
    ∀ {al : CertifiedBindings23.CertifiedBindingAllowlist},
      checkAllowlistUnique al = true →
      (al.map (·.addr)).Nodup ∧
      (al.map (·.kind)).Nodup ∧
      (al.map fun p => p.kind.symbol).Nodup
  | [], _ => ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  | p :: rest, h => by
    unfold checkAllowlistUnique at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, Bool.or_eq_true,
      beq_iff_eq, not_or] at h
    obtain ⟨hNoDup, hRest⟩ := h
    obtain ⟨hAddrNd, hKindNd, hSymNd⟩ := checkAllowlistUnique_sound hRest
    refine ⟨List.nodup_cons.mpr ⟨?_, hAddrNd⟩, List.nodup_cons.mpr ⟨?_, hKindNd⟩,
      List.nodup_cons.mpr ⟨?_, hSymNd⟩⟩
    · intro hMem
      obtain ⟨q, hq, hqAddr⟩ := List.mem_map.mp hMem
      exact (hNoDup q hq).1 hqAddr
    · intro hMem
      obtain ⟨q, hq, hqKind⟩ := List.mem_map.mp hMem
      dsimp only at hqKind
      have hBeq : (q.kind == p.kind) = true := by
        rw [hqKind]; cases p.kind <;> rfl
      exact (hNoDup q hq).2 hBeq
    · intro hMem
      obtain ⟨q, hq, hqSym⟩ := List.mem_map.mp hMem
      have hKindEq : q.kind = p.kind := by
        have h1 := CertifiedBindings23.CertifiedBindingKind.ofSymbol?_symbol q.kind
        rw [hqSym, CertifiedBindings23.CertifiedBindingKind.ofSymbol?_symbol] at h1
        exact Option.some.inj h1.symm
      have hBeq : (q.kind == p.kind) = true := by
        rw [hKindEq]; cases p.kind <;> rfl
      exact (hNoDup q hq).2 hBeq

/-- Strict fail-closed JSON parser for `--certified-bindings-allowlist <FILE.json>` (`P1-2`):
1. Validates `"format" == "ixcc-aiur-certified-bindings/1"` and rejects unknown top-level/entry keys;
2. Validates every 64-hex 32-byte Ixon `"address"` and requires `"intrinsic"` to be one of the 23
   audited `CertifiedBindings23.all23CertifiedBindings` symbols;
3. If optional `"lean_name"` is present on an entry, requires it to be a string matching
   `certifiedBindingCanonicalLeanName kind` (rejecting placeholder stubs and mismatched names);
4. Fails closed on ANY duplicate address (whether identical or conflicting) AND on ANY duplicate
   intrinsic symbol. -/
def parseCertifiedBindingsAllowlistStrictJson (j : Lean.Json) :
    Except String CertifiedBindings23.CertifiedBindingAllowlist := do
  let obj ← match j.getObj? with
    | .ok m => .ok m.toList
    | .error _ => .error "certified-bindings-allowlist: expected top-level JSON object"
  for (k, _) in obj do
    if k != "format" && k != "bindings" then
      throw s!"certified-bindings-allowlist: unknown top-level key '{k}'"
  let fmt ← match (obj.find? (·.1 == "format")).map Prod.snd with
    | some (.str s) => .ok s
    | _ => .error "certified-bindings-allowlist: missing string 'format' field"
  unless fmt == CertifiedBindings23.certifiedBindingsAllowlistFormat do
    throw s!"certified-bindings-allowlist: unsupported format '{fmt}' (expected '{CertifiedBindings23.certifiedBindingsAllowlistFormat}')"
  let arr ← match (obj.find? (·.1 == "bindings")).map Prod.snd with
    | some (.arr a) => .ok a
    | _ => .error "certified-bindings-allowlist: missing array 'bindings' field"
  let mut acc : List CertifiedBindings23.CertifiedBindingPin := []
  for item in arr.toList do
    let fields ← match item.getObj? with
      | .ok m => .ok m.toList
      | .error _ => .error "certified-bindings-allowlist: binding entry must be a JSON object"
    for (k, _) in fields do
      if k != "address" && k != "intrinsic" && k != "lean_name" then
        throw s!"certified-bindings-allowlist: unknown key '{k}' in binding entry"
    let addrHex ← match (fields.find? (·.1 == "address")).map Prod.snd with
      | some (.str s) => .ok s
      | _ => .error "certified-bindings-allowlist: binding entry missing string 'address'"
    let sym ← match (fields.find? (·.1 == "intrinsic")).map Prod.snd with
      | some (.str s) => .ok s
      | _ => .error "certified-bindings-allowlist: binding entry missing string 'intrinsic'"
    let addr ← parseHexDigest64 "certified-bindings-allowlist" addrHex
    let some kind := CertifiedBindings23.CertifiedBindingKind.ofSymbol? sym
      | throw s!"certified-bindings-allowlist: intrinsic '{sym}' is not one of the 23 certified bindings"
    if let some lnJson := (fields.find? (·.1 == "lean_name")).map Prod.snd then
      match lnJson with
      | .str ln =>
        let canon := certifiedBindingCanonicalLeanName kind
        unless ln == canon do
          throw s!"certified-bindings-allowlist: entry for '{sym}' ({addr.toHex}) has lean_name '{ln}', expected canonical spec '{canon}'"
      | _ =>
        throw s!"certified-bindings-allowlist: entry for '{sym}' ({addr.toHex}) has non-string 'lean_name'"
    if let some prev := acc.find? (fun p => p.addr == addr) then
      throw s!"certified-bindings-allowlist: duplicate address {addr.toHex} ('{prev.kind.symbol}' and '{kind.symbol}')"
    if let some prev := acc.find? (fun p => p.kind == kind) then
      throw s!"certified-bindings-allowlist: duplicate intrinsic symbol '{kind.symbol}' ({prev.addr.toHex} and {addr.toHex})"
    acc := { addr, kind } :: acc
  return acc.reverse

/-- Strict UTF-8 JSON text parser for `--certified-bindings-allowlist <FILE.json>` (`P1-2`). -/
def parseCertifiedBindingsAllowlistStrict (text : String) :
    Except String CertifiedBindings23.CertifiedBindingAllowlist := do
  let j ← (Lean.Json.parse text).mapError fun e =>
    s!"certified-bindings-allowlist: JSON parse error: {e}"
  parseCertifiedBindingsAllowlistStrictJson j

/-- Check that every `Fir` function in `matches` has exact parameter arity `expectedArity`. -/
def checkFirMatchesArity (addr : IxCC.Ixon.Address) (sym : String) (expectedArity : Nat) :
    List (IxCC.Fir.FunId × IxCC.Fir.Fun) → Except String Unit
  | [] => .ok ()
  | (fid, fd) :: rest =>
    if fd.params.length == expectedArity then
      checkFirMatchesArity addr sym expectedArity rest
    else
      .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}', Fir f{fid}) has parameter arity {fd.params.length}, expected {expectedArity}"

private theorem checkFirMatchesArity_sound {addr : IxCC.Ixon.Address} {sym : String} {expectedArity : Nat} :
    ∀ {xs : List (IxCC.Fir.FunId × IxCC.Fir.Fun)},
      checkFirMatchesArity addr sym expectedArity xs = .ok () →
      ∀ p ∈ xs, p.2.params.length = expectedArity
  | [], _, _, hp => nomatch hp
  | (fid, fd) :: rest, h, p, hp => by
    unfold checkFirMatchesArity at h
    split at h
    · rename_i hlen
      cases hp with
      | head => exact beq_iff_eq.mp hlen
      | tail _ htl => exact checkFirMatchesArity_sound h p htl
    · cases h

/-- Validate a single allowlisted binding pin `{ addr, kind }` against `(env, src, fir)` and
mandatory `.ixe` Lean declaration name metadata (`P1-2`, Wave 16 Finding 5A, Wave 18 Finding 47):
enforces canonical content-addressed Ixon hash `isCanonicalCertifiedBindingPin addr kind` AND
`env.consts.contains addr` FIRST before checking `src`/`fir` arity and §4/§5 name metadata. -/
def validateAllowlistPinAgainstFront
    (env : IxCC.Ixon.V3.Env)
    (src : IxCC.Src.Program) (fir : IxCC.Fir.Program)
    (namedMap : Std.HashMap String IxCC.Ixon.Address)
    (addrToNames : Std.HashMap IxCC.Ixon.Address (List String))
    (hasNameMeta : Bool)
    (pin : CertifiedBindings23.CertifiedBindingPin) : Except String Unit :=
  let addr := pin.addr
  let kind := pin.kind
  let sym := kind.symbol
  let expectedArity := certifiedBindingExpectedArity kind
  if !isCanonicalCertifiedBindingPin addr kind then
    match certifiedBindingCanonicalAddressHex? kind with
    | some expectedHex =>
      .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}') does not match canonical content-addressed Ixon hash {expectedHex}"
    | none =>
      .error s!"certified-bindings-allowlist: intrinsic '{sym}' ({addr.toHex}) has no canonical content-addressed Ixon pin (refused under --certified-build)"
  else if !env.consts.contains addr then
    .error s!"certified-bindings-allowlist: canonical address {addr.toHex} ('{sym}') is absent from content-addressed Ixon env.consts"
  else
    match src.lookup addr with
    | none =>
      .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}') does not exist in translated Src program"
    | some cid =>
      match IxCC.Recheck.declaredParams src cid with
      | none =>
        .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}', cid {cid}) has no Src declaration"
      | some srcArity =>
        if srcArity != expectedArity then
          .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}') has Src declared arity {srcArity}, expected {expectedArity}"
        else
          let firMatches := fir.funList.filter fun (_, fd) => Driver.funAddress? src fd == some addr
          if firMatches.isEmpty then
            .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}') does not exist in translated Fir program"
          else
            match checkFirMatchesArity addr sym expectedArity firMatches with
            | .error e => .error e
            | .ok () =>
              let canonName := certifiedBindingCanonicalLeanName kind
              if !hasNameMeta then
                .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}') cannot verify canonical Lean identity '{canonName}': .ixe carries no §4/§5 name metadata (anonymous closure refused under --certified-build)"
              else
                let namesAtAddr := addrToNames.getD addr []
                match namedMap[canonName]? with
                | some canonAddr =>
                  if canonAddr == addr && namesAtAddr.contains canonName then .ok ()
                  else
                    let foundDesc := if namesAtAddr.isEmpty then "<unnamed>" else ", ".intercalate namesAtAddr
                    .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}') resolves to Lean name(s) [{foundDesc}], expected canonical spec '{canonName}' (at {canonAddr.toHex})"
                | none =>
                  let foundDesc := if namesAtAddr.isEmpty then "<unnamed>" else ", ".intercalate namesAtAddr
                  .error s!"certified-bindings-allowlist: address {addr.toHex} ('{sym}') resolves to Lean name(s) [{foundDesc}], but canonical spec '{canonName}' is absent from .ixe name metadata"

/-- Validate a list of allowlisted pins against `(env, src, fir)` and `.ixe` name metadata
(`P1-2`, Wave 18 Finding 47). -/
def validateAllowlistPinsAgainstFront
    (env : IxCC.Ixon.V3.Env)
    (src : IxCC.Src.Program) (fir : IxCC.Fir.Program)
    (namedMap : Std.HashMap String IxCC.Ixon.Address)
    (addrToNames : Std.HashMap IxCC.Ixon.Address (List String))
    (hasNameMeta : Bool) :
    CertifiedBindings23.CertifiedBindingAllowlist → Except String Unit
  | [] => .ok ()
  | pin :: rest =>
    match validateAllowlistPinAgainstFront env src fir namedMap addrToNames hasNameMeta pin with
    | .error e => .error e
    | .ok () => validateAllowlistPinsAgainstFront env src fir namedMap addrToNames hasNameMeta rest

/-- Fail-closed program-level validation of `--certified-bindings-allowlist` under
`--certified-build` (`P1-2`, Wave 16 Finding 5A, Wave 18 Finding 47):
1. Enforces pairwise distinct addresses and pairwise distinct intrinsic symbols (`checkAllowlistUnique`);
2. Verifies FIRST that EVERY allowlisted `(addr, kind)` matches its canonical compiled-in
   content-addressed Ixon hash (`isCanonicalCertifiedBindingPin addr kind = true`, failing closed
   on wrong-bodied spoofs and on unpinned `.blake3Hash`) AND is present in `env.consts`;
3. Verifies EVERY allowlisted `addr` exists in `src` (`src.lookup addr = some cid`) with exact
   `declaredParams src cid = some (certifiedBindingExpectedArity kind)`;
4. Verifies EVERY allowlisted `addr` exists in `fir` (`fir.funList` has ≥ 1 matching function) and
   EVERY matching `Fir` function has exact parameter arity `certifiedBindingExpectedArity kind`;
5. Requires non-empty `.ixe` §4/§5 Lean declaration name metadata (`extractNamedMap env = .ok namedMap`
   with `!namedMap.isEmpty`) and verifies as secondary defense-in-depth that EVERY allowlisted
   `addr` resolves to its exact canonical pure Lean spec name `certifiedBindingCanonicalLeanName kind`. -/
def validateAllowlistAgainstFront (allowlist : CertifiedBindings23.CertifiedBindingAllowlist)
    (env : IxCC.Ixon.V3.Env) (src : IxCC.Src.Program) (fir : IxCC.Fir.Program) :
    Except String Unit :=
  if allowlist.isEmpty then
    .ok ()
  else if !checkAllowlistUnique allowlist then
    .error "certified-bindings-allowlist: duplicate address or duplicate intrinsic symbol"
  else
    match IxCC.Src.AutoHints.extractNamedMap env with
    | .error e =>
      .error s!"certified-bindings-allowlist: failed to decode .ixe name metadata ({e})"
    | .ok namedMap =>
      let hasNameMeta := !namedMap.isEmpty
      let addrToNames : Std.HashMap IxCC.Ixon.Address (List String) :=
        if hasNameMeta then
          namedMap.fold (init := {}) fun m nm a =>
            m.insert a (nm :: m.getD a [])
        else {}
      validateAllowlistPinsAgainstFront env src fir namedMap addrToNames hasNameMeta allowlist

private theorem validateAllowlistPinAgainstFront_sound
    {env : IxCC.Ixon.V3.Env} {src : IxCC.Src.Program} {fir : IxCC.Fir.Program}
    {namedMap : Std.HashMap String IxCC.Ixon.Address}
    {addrToNames : Std.HashMap IxCC.Ixon.Address (List String)}
    {hasNameMeta : Bool} {pin : CertifiedBindings23.CertifiedBindingPin}
    (h : validateAllowlistPinAgainstFront env src fir namedMap addrToNames hasNameMeta pin = .ok ()) :
    isCanonicalCertifiedBindingPin pin.addr pin.kind = true ∧
    env.consts.contains pin.addr = true ∧
    (∃ cid, src.lookup pin.addr = some cid ∧
      IxCC.Recheck.declaredParams src cid = some (certifiedBindingExpectedArity pin.kind)) ∧
    (fir.funList.filter fun (_, fd) => Driver.funAddress? src fd == some pin.addr) ≠ [] ∧
    (∀ fid fd, (fid, fd) ∈ fir.funList → Driver.funAddress? src fd = some pin.addr →
      fd.params.length = certifiedBindingExpectedArity pin.kind) ∧
    hasNameMeta = true ∧
    namedMap[certifiedBindingCanonicalLeanName pin.kind]? = some pin.addr := by
  unfold validateAllowlistPinAgainstFront at h
  dsimp only at h
  cases hCan : isCanonicalCertifiedBindingPin pin.addr pin.kind with
  | false =>
    rw [hCan] at h
    simp only [Bool.not_false, ↓reduceIte] at h
    split at h <;> cases h
  | true =>
    rw [hCan] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hInEnv : env.consts.contains pin.addr with
    | false =>
      rw [hInEnv] at h
      simp only [Bool.not_false, ↓reduceIte] at h
      cases h
    | true =>
      rw [hInEnv] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hLook : src.lookup pin.addr with
      | none => rw [hLook] at h; cases h
      | some cid =>
        rw [hLook] at h; dsimp only at h
        cases hDecl : IxCC.Recheck.declaredParams src cid with
        | none => rw [hDecl] at h; cases h
        | some srcArity =>
          rw [hDecl] at h; dsimp only at h
          split at h
          · cases h
          · rename_i hArityNe
            have hArityEq : srcArity = certifiedBindingExpectedArity pin.kind := by
              simpa using hArityNe
            split at h
            · cases h
            · rename_i hNonEmpty
              have hFilterNe :
                  (fir.funList.filter fun (_, fd) => Driver.funAddress? src fd == some pin.addr) ≠ [] := by
                intro hNil
                rw [hNil] at hNonEmpty
                exact hNonEmpty rfl
              cases hChk : checkFirMatchesArity pin.addr pin.kind.symbol
                  (certifiedBindingExpectedArity pin.kind)
                  (fir.funList.filter fun (_, fd) => Driver.funAddress? src fd == some pin.addr) with
              | error e => rw [hChk] at h; cases h
              | ok u =>
                rw [hChk] at h; dsimp only at h
                have hArities := checkFirMatchesArity_sound hChk
                cases hMeta : hasNameMeta with
                | false =>
                  rw [hMeta] at h
                  simp only [Bool.not_false, ↓reduceIte] at h
                  cases h
                | true =>
                  rw [hMeta] at h
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                  cases hNm : namedMap[certifiedBindingCanonicalLeanName pin.kind]? with
                  | none => rw [hNm] at h; cases h
                  | some canonAddr =>
                    rw [hNm] at h; dsimp only at h
                    split at h
                    · rename_i hCond
                      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                      refine ⟨rfl, rfl, ⟨cid, rfl, by rw [hDecl, hArityEq]⟩, hFilterNe, ?_, rfl, ?_⟩
                      · intro fid fd hMem hAddr
                        have hInFilter :
                            (fid, fd) ∈ fir.funList.filter fun (_, fd) => Driver.funAddress? src fd == some pin.addr :=
                          List.mem_filter.mpr ⟨hMem, beq_iff_eq.mpr hAddr⟩
                        exact hArities (fid, fd) hInFilter
                      · rw [hCond.1]
                    · cases h

private theorem validateAllowlistPinsAgainstFront_sound
    {env : IxCC.Ixon.V3.Env} {src : IxCC.Src.Program} {fir : IxCC.Fir.Program}
    {namedMap : Std.HashMap String IxCC.Ixon.Address}
    {addrToNames : Std.HashMap IxCC.Ixon.Address (List String)}
    {hasNameMeta : Bool} :
    ∀ {al : CertifiedBindings23.CertifiedBindingAllowlist},
      validateAllowlistPinsAgainstFront env src fir namedMap addrToNames hasNameMeta al = .ok () →
      ∀ pin ∈ al,
        isCanonicalCertifiedBindingPin pin.addr pin.kind = true ∧
        env.consts.contains pin.addr = true ∧
        (∃ cid, src.lookup pin.addr = some cid ∧
          IxCC.Recheck.declaredParams src cid = some (certifiedBindingExpectedArity pin.kind)) ∧
        (fir.funList.filter fun (_, fd) => Driver.funAddress? src fd == some pin.addr) ≠ [] ∧
        (∀ fid fd, (fid, fd) ∈ fir.funList → Driver.funAddress? src fd = some pin.addr →
          fd.params.length = certifiedBindingExpectedArity pin.kind) ∧
        hasNameMeta = true ∧
        namedMap[certifiedBindingCanonicalLeanName pin.kind]? = some pin.addr
  | [], _, _, hMem => nomatch hMem
  | p :: rest, h, pin, hMem => by
    unfold validateAllowlistPinsAgainstFront at h
    cases h1 : validateAllowlistPinAgainstFront env src fir namedMap addrToNames hasNameMeta p with
    | error e => rw [h1] at h; cases h
    | ok u =>
      rw [h1] at h
      cases hMem with
      | head => exact validateAllowlistPinAgainstFront_sound h1
      | tail _ htl => exact validateAllowlistPinsAgainstFront_sound h pin htl

/-- **Soundness of `validateAllowlistAgainstFront` (`P1-2`, Wave 16 Finding 5A, Wave 18 Finding 47):**
acceptance formally guarantees pairwise-unique addresses and symbols, canonical compiled-in
content-addressed Ixon hash pinning (`isCanonicalCertifiedBindingPin`), membership in
`env.consts`, `Src` existence + exact declared arity, `Fir` existence + exact parameter arity for
every matching `Fir` function, AND non-empty `.ixe` §4/§5 name metadata resolving every allowlisted
binding to its exact canonical Lean spec name. -/
theorem validateAllowlistAgainstFront_sound
    {al : CertifiedBindings23.CertifiedBindingAllowlist}
    {env : IxCC.Ixon.V3.Env} {src : IxCC.Src.Program} {fir : IxCC.Fir.Program}
    (h : validateAllowlistAgainstFront al env src fir = .ok ()) :
    (al.map (·.addr)).Nodup ∧
    (al.map (·.kind)).Nodup ∧
    (al.map fun p => p.kind.symbol).Nodup ∧
    ∀ pin ∈ al,
      isCanonicalCertifiedBindingPin pin.addr pin.kind = true ∧
      env.consts.contains pin.addr = true ∧
      (∃ cid, src.lookup pin.addr = some cid ∧
        IxCC.Recheck.declaredParams src cid = some (certifiedBindingExpectedArity pin.kind)) ∧
      (fir.funList.filter fun (_, fd) => Driver.funAddress? src fd == some pin.addr) ≠ [] ∧
      (∀ fid fd, (fid, fd) ∈ fir.funList → Driver.funAddress? src fd = some pin.addr →
        fd.params.length = certifiedBindingExpectedArity pin.kind) ∧
      (∃ namedMap, IxCC.Src.AutoHints.extractNamedMap env = .ok namedMap ∧
        namedMap.isEmpty = false ∧
        namedMap[certifiedBindingCanonicalLeanName pin.kind]? = some pin.addr) := by
  unfold validateAllowlistAgainstFront at h
  split at h
  · rename_i hEmpty
    have hNil : al = [] := List.isEmpty_iff.mp hEmpty
    subst hNil
    exact ⟨List.nodup_nil, List.nodup_nil, List.nodup_nil, fun _ hm => nomatch hm⟩
  · split at h
    · cases h
    · rename_i hUniqNotFalse
      have hUniq : checkAllowlistUnique al = true := by
        simpa using hUniqNotFalse
      obtain ⟨hAddrNd, hKindNd, hSymNd⟩ := checkAllowlistUnique_sound hUniq
      cases hNamed : IxCC.Src.AutoHints.extractNamedMap env with
      | error e => rw [hNamed] at h; cases h
      | ok namedMap =>
        rw [hNamed] at h
        dsimp only at h
        have hPins := validateAllowlistPinsAgainstFront_sound h
        refine ⟨hAddrNd, hKindNd, hSymNd, fun pin hMem => ?_⟩
        obtain ⟨hCan, hInEnv, hSrc, hFirNe, hFirAr, hNotEmptyB, hCanon⟩ := hPins pin hMem
        have hNotEmpty : namedMap.isEmpty = false := by
          simpa using hNotEmptyB
        exact ⟨hCan, hInEnv, hSrc, hFirNe, hFirAr, ⟨namedMap, rfl, hNotEmpty, hCanon⟩⟩

section AllowlistHardeningTests

private def p12AddrA : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "p12-addr-a".toUTF8
private def p12AddrB : IxCC.Ixon.Address := IxCC.Ixon.Address.blake3Pure "p12-addr-b".toUTF8

-- Valid allowlist with canonical lean_name passes strict parser (Hazard B: canonical hash check
-- lives in `validateAllowlistAgainstFront` and `checkTypedLinkedBindingsAllowlist`, not JSON parse).
#guard (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
  ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
  ("bindings", Lean.Json.arr #[
    Lean.Json.mkObj [
      ("address", .str p12AddrA.toHex),
      ("intrinsic", .str "blake3.hash"),
      ("lean_name", .str "IxCCAiur.IxVM.blake3PureBytes")
    ],
    Lean.Json.mkObj [
      ("address", .str p12AddrB.toHex),
      ("intrinsic", .str "blake3.hash_words"),
      ("lean_name", .str "IxCCAiur.IxVM.blake3PureWords")
    ]
  ])
])).isOk == true

-- Identical duplicate address fails closed
#guard (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
  ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
  ("bindings", Lean.Json.arr #[
    Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash")],
    Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash")]
  ])
])).isOk == false

-- Conflicting duplicate address fails closed
#guard (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
  ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
  ("bindings", Lean.Json.arr #[
    Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash")],
    Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash_words")]
  ])
])).isOk == false

-- Duplicate intrinsic symbol across distinct addresses fails closed
#guard (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
  ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
  ("bindings", Lean.Json.arr #[
    Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash")],
    Lean.Json.mkObj [("address", .str p12AddrB.toHex), ("intrinsic", .str "blake3.hash")]
  ])
])).isOk == false

-- Unknown symbol outside all23CertifiedBindings fails closed
#guard (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
  ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
  ("bindings", Lean.Json.arr #[
    Lean.Json.mkObj [("address", .str p12AddrA.toHex), ("intrinsic", .str "blake3.hash_proj")]
  ])
])).isOk == false

-- Placeholder stub lean_name fails closed
#guard (parseCertifiedBindingsAllowlistStrictJson (Lean.Json.mkObj [
  ("format", .str CertifiedBindings23.certifiedBindingsAllowlistFormat),
  ("bindings", Lean.Json.arr #[
    Lean.Json.mkObj [
      ("address", .str p12AddrA.toHex),
      ("intrinsic", .str "blake3.hash"),
      ("lean_name", .str "IxCCAiur.IxVM.Wire.blake3Hash")
    ]
  ])
])).isOk == false

-- Digest pin matching & mismatching
#guard (checkAllowlistDigest "p12-allowlist-bytes".toUTF8
  (some (IxCC.Ixon.Address.blake3Pure "p12-allowlist-bytes".toUTF8))).isOk == true
#guard (checkAllowlistDigest "p12-allowlist-bytes".toUTF8 (some p12AddrA)).isOk == false
#guard (parseHexDigest64 "--certified-bindings-allowlist-digest" p12AddrA.toHex).isOk == true
#guard (parseHexDigest64 "--certified-bindings-allowlist-digest" "deadbeef").isOk == false

-- Helper: encode minimal §4/§5 metadata tagging constant rank 0 with `nm` (`nm.toUTF8.size < 128`).
private def mkSingleNameMeta (nm : String) : ByteArray :=
  let z64 : ByteArray := ByteArray.mk (Array.replicate 64 0)
  let sBytes := nm.toUTF8
  ByteArray.mk #[1] ++ z64 ++ ByteArray.mk #[1] ++ z64 ++
    ByteArray.mk #[UInt8.ofNat sBytes.size] ++ sBytes ++
    ByteArray.mk #[1, 0, 0, 0, 0]

private def mkSingleConstEnv (addr : IxCC.Ixon.Address) (nm? : Option String) : IxCC.Ixon.V3.Env :=
  { consts := ({} : IxCC.Src.AddrMap ByteArray).insert addr ByteArray.empty
    metadata := match nm? with | some nm => mkSingleNameMeta nm | none => ByteArray.empty }

private def mkArity2Src (addr : IxCC.Ixon.Address) : IxCC.Src.Program :=
  { IxCC.Src.Program.ofConsts [
      { ref := default
        addr := addr
        decl := .axio true 0 (.pi {} (.sort .zero) (.pi {} (.sort .zero) (.sort .zero))) }
    ] with roots := [(addr, 0)] }

private def mkArity2Fir : IxCC.Fir.Program :=
  { funs := IxCC.Src.NatMap.ofDense [
      { key := .const 0 []
        params := [(0, default), (1, default)]
        body := .ret .erased }
    ]
    size := 1
    exports := [0]
    ctors := []
    known := default }

private def mkArity1Src (addr : IxCC.Ixon.Address) : IxCC.Src.Program :=
  { IxCC.Src.Program.ofConsts [
      { ref := default
        addr := addr
        decl := .axio true 0 (.pi {} (.sort .zero) (.sort .zero)) }
    ] with roots := [(addr, 0)] }

private def mkArity1Fir : IxCC.Fir.Program :=
  { funs := IxCC.Src.NatMap.ofDense [
      { key := .const 0 []
        params := [(0, default)]
        body := .ret .erased }
    ]
    size := 1
    exports := [0]
    ctors := []
    known := default }

-- Wave 18 Finding 47 + Wave 16 Finding 5A controls on certified bindings:
private def f47CanonPrimIntAddAddr : IxCC.Ixon.Address :=
  (certifiedBindingCanonicalAddress? .primIntAdd).getD default

private def f47CanonPrimIntAddPin : CertifiedBindings23.CertifiedBindingPin :=
  { addr := f47CanonPrimIntAddAddr, kind := .primIntAdd }

private def f47EvilAddAddr : IxCC.Ixon.Address :=
  IxCC.Ixon.Address.blake3Pure "f47-evil-add-body".toUTF8

private def f47EvilAddPin : CertifiedBindings23.CertifiedBindingPin :=
  { addr := f47EvilAddAddr, kind := .primIntAdd }

private def f47UnpinnedBlake3Pin : CertifiedBindings23.CertifiedBindingPin :=
  { addr := p12AddrA, kind := .blake3Hash }

private def f47CanonAddEnvNamed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47CanonPrimIntAddAddr (some "Ix.Kernel.primIntAdd")

private def f47CanonAddEnvAnon : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47CanonPrimIntAddAddr none

private def f47EvilAddEnvSpoofed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47EvilAddAddr (some "Ix.Kernel.primIntAdd")

private def f47UnpinnedBlake3EnvSpoofed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv p12AddrA (some "IxCCAiur.IxVM.blake3PureBytes")

private def f47CanonAddNamedMap : Std.HashMap String IxCC.Ixon.Address :=
  (({} : Std.HashMap String IxCC.Ixon.Address).insert "Ix.Kernel.primIntAdd" f47CanonPrimIntAddAddr)

private def f47CanonAddAddrToNames : Std.HashMap IxCC.Ixon.Address (List String) :=
  (({} : Std.HashMap IxCC.Ixon.Address (List String)).insert f47CanonPrimIntAddAddr ["Ix.Kernel.primIntAdd"])

private def f47EvilNameNamedMap : Std.HashMap String IxCC.Ixon.Address :=
  (({} : Std.HashMap String IxCC.Ixon.Address).insert "Evil.spoofed" f47CanonPrimIntAddAddr)

private def f47EvilNameAddrToNames : Std.HashMap IxCC.Ixon.Address (List String) :=
  (({} : Std.HashMap IxCC.Ixon.Address (List String)).insert f47CanonPrimIntAddAddr ["Evil.spoofed"])

-- Sanity: synthetic §4/§5 metadata decodes cleanly
#guard ((IxCC.Src.AutoHints.extractNamedMap f47CanonAddEnvNamed).toOption.bind (·["Ix.Kernel.primIntAdd"]?)) ==
  some f47CanonPrimIntAddAddr
#guard ((IxCC.Src.AutoHints.extractNamedMap f47EvilAddEnvSpoofed).toOption.bind (·["Ix.Kernel.primIntAdd"]?)) ==
  some f47EvilAddAddr

-- (a) Negative: wrong-bodied `evilAdd` tagged `"Ix.Kernel.primIntAdd"` in §4/§5 is REJECTED!
#guard (validateAllowlistAgainstFront [f47EvilAddPin] f47EvilAddEnvSpoofed
  (mkArity2Src f47EvilAddAddr) mkArity2Fir).isOk == false
#guard (isCanonicalCertifiedBindingPin f47EvilAddAddr .primIntAdd) == false

-- (a') Negative: unpinned `.blake3Hash` is REJECTED even when tagged `"IxCCAiur.IxVM.blake3PureBytes"` in §4/§5!
#guard (validateAllowlistAgainstFront [f47UnpinnedBlake3Pin] f47UnpinnedBlake3EnvSpoofed
  (mkArity1Src p12AddrA) mkArity1Fir).isOk == false
#guard (isCanonicalCertifiedBindingPin p12AddrA .blake3Hash) == false

-- (a'') Positive: canonical `primIntAdd` with present `env.consts`, Src/Fir arity 2, and canonical §4/§5 name ACCEPTED!
#guard (validateAllowlistAgainstFront [f47CanonPrimIntAddPin] f47CanonAddEnvNamed
  (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir).isOk == true
#guard (validateAllowlistPinAgainstFront f47CanonAddEnvNamed
  (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir f47CanonAddNamedMap f47CanonAddAddrToNames true
  f47CanonPrimIntAddPin).isOk == true
-- (a'') Negative: canonical `primIntAdd` REJECTED when absent from `env.consts`!
#guard (validateAllowlistPinAgainstFront {} (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir
  f47CanonAddNamedMap f47CanonAddAddrToNames true f47CanonPrimIntAddPin).isOk == false

-- (a''') Stage B canonical pin controls (`codecReadAddr32` / `IxCCAiur.IxVM.Wire.parseAddrWords`):
private def f47CanonCodecAddr32Addr : IxCC.Ixon.Address :=
  (certifiedBindingCanonicalAddress? .codecReadAddr32).getD default

private def f47CanonCodecAddr32Pin : CertifiedBindings23.CertifiedBindingPin :=
  { addr := f47CanonCodecAddr32Addr, kind := .codecReadAddr32 }

private def f47CanonCodecAddr32EnvNamed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47CanonCodecAddr32Addr (some "IxCCAiur.IxVM.Wire.parseAddrWords")

private def f47EvilCodecAddr32EnvSpoofed : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47EvilAddAddr (some "IxCCAiur.IxVM.Wire.parseAddrWords")

#guard (validateAllowlistAgainstFront [f47CanonCodecAddr32Pin] f47CanonCodecAddr32EnvNamed
  (mkArity1Src f47CanonCodecAddr32Addr) mkArity1Fir).isOk == true
#guard (validateAllowlistAgainstFront [{ addr := f47EvilAddAddr, kind := .codecReadAddr32 }]
  f47EvilCodecAddr32EnvSpoofed (mkArity1Src f47EvilAddAddr) mkArity1Fir).isOk == false

-- Wave 16 Finding 5A secondary defense-in-depth checks still hold on canonical pin:
#guard (validateAllowlistPinAgainstFront f47CanonAddEnvAnon
  (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir {} {} false f47CanonPrimIntAddPin).isOk == false
#guard (validateAllowlistAgainstFront [f47CanonPrimIntAddPin] f47CanonAddEnvAnon
  (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir).isOk == false
#guard (validateAllowlistPinAgainstFront f47CanonAddEnvNamed
  (mkArity2Src f47CanonPrimIntAddAddr) mkArity2Fir f47EvilNameNamedMap f47EvilNameAddrToNames true
  f47CanonPrimIntAddPin).isOk == false

-- Wave 18 Finding 47 controls on root authentication (`resolveExpectedCutoverRootAddress`,
-- `checkSrcEnvRootAddress`, `checkSrcEnvRootIdentity`):
private def f47AcceptAllAddr : IxCC.Ixon.Address :=
  IxCC.Ixon.Address.blake3Pure "f47-trivial-acceptAll".toUTF8

private def f47FrontendParseAddr : IxCC.Ixon.Address :=
  IxCC.Ixon.Address.blake3Pure "f47-frontend-verifyParsePure".toUTF8

private def f47CanonVerifyEnv : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv canonicalIxvmVerifyRootAddress (some expectedCertifiedRootName)

private def f47AcceptAllSpoofedEnv : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47AcceptAllAddr (some expectedCertifiedRootName)

private def f47FrontendParseEnv : IxCC.Ixon.V3.Env :=
  mkSingleConstEnv f47FrontendParseAddr (some "IxCCAiur.Frontend.verifyParsePure")

-- (b) Negative: trivial `acceptAll` tagged `"IxCCAiur.IxVM.verify"` in §4/§5 is REJECTED!
#guard checkSrcEnvRootAddress f47AcceptAllSpoofedEnv (mkArity1Src f47AcceptAllAddr) 0
  (some canonicalIxvmVerifyRootAddress) == false
#guard checkSrcEnvRootIdentity f47AcceptAllSpoofedEnv [expectedCertifiedRootName]
  (mkArity1Src f47AcceptAllAddr) 0 expectedCertifiedRootName none == false

-- (b') Negative: non-default cutover root without explicit `--expected-root-address` is REJECTED!
#guard resolveExpectedCutoverRootAddress "IxCCAiur.Frontend.verifyParsePure" none == none
#guard checkSrcEnvRootIdentity f47FrontendParseEnv ["IxCCAiur.Frontend.verifyParsePure"]
  (mkArity1Src f47FrontendParseAddr) 0 "IxCCAiur.Frontend.verifyParsePure" none == false
#guard checkSrcEnvRootAddress f47CanonVerifyEnv (mkArity1Src canonicalIxvmVerifyRootAddress) 0 none == false

-- (b'') Positive: canonical `IxCCAiur.IxVM.verify` root accepted by default AND with matching explicit override;
-- non-default root accepted with matching explicit override; mismatching override & missing `env.consts` REJECTED!
#guard resolveExpectedCutoverRootAddress expectedCertifiedRootName none == some canonicalIxvmVerifyRootAddress
#guard checkSrcEnvRootAddress f47CanonVerifyEnv (mkArity1Src canonicalIxvmVerifyRootAddress) 0
  (some canonicalIxvmVerifyRootAddress) == true
#guard checkSrcEnvRootIdentity f47CanonVerifyEnv [expectedCertifiedRootName]
  (mkArity1Src canonicalIxvmVerifyRootAddress) 0 expectedCertifiedRootName none == true
#guard checkSrcEnvRootIdentity f47CanonVerifyEnv [expectedCertifiedRootName]
  (mkArity1Src canonicalIxvmVerifyRootAddress) 0 expectedCertifiedRootName
  (some canonicalIxvmVerifyRootAddress) == true
#guard checkSrcEnvRootIdentity f47FrontendParseEnv ["IxCCAiur.Frontend.verifyParsePure"]
  (mkArity1Src f47FrontendParseAddr) 0 "IxCCAiur.Frontend.verifyParsePure"
  (some f47FrontendParseAddr) == true
-- Negative: mismatching explicit override rejected
#guard checkSrcEnvRootIdentity f47CanonVerifyEnv [expectedCertifiedRootName]
  (mkArity1Src canonicalIxvmVerifyRootAddress) 0 expectedCertifiedRootName
  (some f47AcceptAllAddr) == false
#guard checkSrcEnvRootIdentity f47FrontendParseEnv ["IxCCAiur.Frontend.verifyParsePure"]
  (mkArity1Src f47FrontendParseAddr) 0 "IxCCAiur.Frontend.verifyParsePure"
  (some f47AcceptAllAddr) == false
-- Negative: canonical root absent from `env.consts` rejected
#guard checkSrcEnvRootAddress {} (mkArity1Src canonicalIxvmVerifyRootAddress) 0
  (some canonicalIxvmVerifyRootAddress) == false
#guard checkSrcEnvRootIdentity { metadata := mkSingleNameMeta expectedCertifiedRootName }
  [expectedCertifiedRootName] (mkArity1Src canonicalIxvmVerifyRootAddress) 0
  expectedCertifiedRootName none == false

-- Universal negative controls on `checkTypedLinkedBindingsAllowlist` (Wave 18 Finding 47):
theorem checkTypedLinkedBindingsAllowlist_rejects_nonCanonical_byAddress
    (l : Driver.TypedLinked) (al? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    (addr : IxCC.Ixon.Address) (fs : Schedule.FnSchedule)
    (hMem : (addr, fs) ∈ l.resolvedSched.byAddress)
    (hIntr : fs.intrinsic = some "ixvm.prim.int_add")
    (hNonCan : isCanonicalCertifiedBindingPin addr .primIntAdd = false) :
    checkTypedLinkedBindingsAllowlist l al? = false := by
  cases h : checkTypedLinkedBindingsAllowlist l al? with
  | false => rfl
  | true =>
    have hp := checkTypedLinkedBindingsAllowlist_sound h
    obtain ⟨k, hks, hcan, _⟩ := hp.2.1 (addr, fs) hMem "ixvm.prim.int_add" hIntr
    have hk : k = .primIntAdd := by
      have h1 := CertifiedBindings23.CertifiedBindingKind.ofSymbol?_symbol k
      rw [hks] at h1
      exact Option.some.inj h1.symm
    subst hk
    rw [hNonCan] at hcan
    cases hcan

theorem checkTypedLinkedBindingsAllowlist_rejects_unpinned_blake3Hash
    (l : Driver.TypedLinked) (al? : Option CertifiedBindings23.CertifiedBindingAllowlist)
    (addr : IxCC.Ixon.Address) (fs : Schedule.FnSchedule)
    (hMem : (addr, fs) ∈ l.resolvedSched.byAddress)
    (hIntr : fs.intrinsic = some "blake3.hash") :
    checkTypedLinkedBindingsAllowlist l al? = false := by
  cases h : checkTypedLinkedBindingsAllowlist l al? with
  | false => rfl
  | true =>
    have hp := checkTypedLinkedBindingsAllowlist_sound h
    obtain ⟨k, hks, hcan, _⟩ := hp.2.1 (addr, fs) hMem "blake3.hash" hIntr
    have hk : k = .blake3Hash := by
      have h1 := CertifiedBindings23.CertifiedBindingKind.ofSymbol?_symbol k
      rw [hks] at h1
      exact Option.some.inj h1.symm
    subst hk
    simp [isCanonicalCertifiedBindingPin, certifiedBindingCanonicalAddress?,
      certifiedBindingCanonicalAddressHex?] at hcan

-- Wave 16 Finding 5B: `GeneralCertifiedReport.mandatoryOk` enforces `fuelFloor55Ok`
private def f5bPassingGeneral : GeneralCertifiedReport :=
  { shapeCheckCanonOk := true, noOpaqueOk := true, noGuessesOk := true, noCsimpOk := true,
    noArrayLimbOk := true, frontFirMatchesInputOk := true, noConstFoldOk := true,
    fuelEraseOk := true, deadFieldEraseOk := true, polyCloneOk := true, splitProgramOk := true,
    worldOk := true, unfusedOnlyOk := true, unfusedBigLoweredWorldOk := true, rootExportOk := true,
    ptrEqCtorBoundedOk := true, guessesCompleteOk := true, bigCoreOk := true,
    exportParamsOk := true, emptyBindingsOk := true, p4RootOk := true,
    certifiedBindingsAllowlistOk := true, fuelFloor55Ok := true }

#guard f5bPassingGeneral.mandatoryOk == true
#guard ({ f5bPassingGeneral with fuelFloor55Ok := false }).mandatoryOk == false
#guard ({ f5bPassingGeneral with fuelFloor55Ok := false }).failedMandatory == ["fuelFloor>=2^55"]

end AllowlistHardeningTests

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedBindingCanonicalLeanName_mem_leanNames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindingCanonicalLeanName_mem_leanNames

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedBindingCanonicalLeanNames_nodup' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedBindingCanonicalLeanNames_nodup

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkAllowlistUnique_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkAllowlistUnique_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkAllowlistDigest_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkAllowlistDigest_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.validateAllowlistAgainstFront_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms validateAllowlistAgainstFront_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.certifiedCutoverChecks_fusedStream_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedCutoverChecks_fusedStream_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkFrontPureVerifyRootAddress_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkFrontPureVerifyRootAddress_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkFrontPureVerifyRootName_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkFrontPureVerifyRootName_sound

end IxCC.AiurBackend.CertifiedBuild
