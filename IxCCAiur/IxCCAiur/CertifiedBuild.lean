import IxCCAiur.Driver
import IxCCAiur.LinkPasses
import IxCCAiur.FirPassCompose
import IxCCAiur.BigNatWholeProof
import IxCCAiur.BigNatClaim
import IxCCAiur.InlineFuseDriverBridge
import IxCCAiur.ParamsEntrySound
import IxCCAiur.KernelPrimSpec
import IxCC.Recheck.Declared
import IxCC.Recheck.Proof.FrontSound

/-! # Certified Build Gate, Exact `hfuel` Bounds, Diagnostics & Implication Theorem (`H9`)

Closes Audit Gaps `H9`, `C2b-1`, `C2b-4`, `C2b-7`, `C2b-10`, and `C2b-11`:

1. **Deduplicated wrapper-aware driver checks (`C2b-11`)**:
   Reuses `InlineFuseDriverBridge.{checkLibNoProgCallsExcept, checkNoCallsTo,
   checkHelpersSelfContained, checkInlineFuseDriverExcept}` directly (removing the duplicated
   copies previously maintained in this module) and `LinkPasses.{checkRunSub,
   runSub_of_checkRunSub, missingUnboundFns}`.
2. **Complete decided certified-build gate (`CertifiedChecksReport`, `evaluateCertifiedChecks`,
   `C2b-1`, `C2b-7`)**:
   Evaluates every **decidable** hypothesis of `IxVMCertChain`'s unfused and fused headlines:
   - `noConstFold` (`Driver.firProgramEq l.firBase l.firWork`),
   - All 4 `FirPassCompose.FirChain` stages (`fuelEraseOk`, `deadFieldEraseOk`, `polyCloneOk`,
     `splitProgramOk`, using exact proved-injective `Driver.firProgramEq`),
   - `bigCoreOk` (`BigNatWholeProof.bigCoreProgram`),
   - `worldReportOk`, `typedWorldFinalOk`, and `rawTypedWorldOk` (mandatory when unfused),
   - `runTierEqOk` (`lpRun.tier = lpOrig.tier`) and `runSubOk` (`LinkPasses.checkRunSub`),
   - `kernelPrimWorldOk` (`hKp`), `emptyBindingsOk` (`hEmpty`), `p4RootOk` (`hfun`, `hsz`,
     `hplan`, `hexp0`), `skipNonProgOk`, `skipNonIxVMIOOk` (`hskipIO`),
   - All 11 conjuncts of `InlineFuseDriverBridge.checkInlineFuseDriverExcept` on retained
     pre-fusion `lpRun` (including `checkNoCallsTo skip`, `checkLibNoProgCallsExcept skip`, and
     mandatory `checkHelpersSelfContained`),
   - Structured-parameter entry checks (`desc.matches`, `paramsBigRepClean`, and `hEntryMem` +
     `hR1`–`hR6` / `checkParamsReadersWorld` when `--params-entry` is active),
   - Optional front-half `PureVerify` root-arity and constructor alignment checker
     (`checkFrontPureVerify`).
3. **Exact `hfuel` clock-bound formulas & static `2^55` checker (`C2b-4`)**:
   Matches `IxVMCertChain.{ixvmGroupedClockBound, ixvmInlineFuseClockBound}` term-for-term
   (including the `8×` fused depth factor, `15 * u32D + 22`, `bindSlope + 1`, `bindSlack`, and
   `ptrSlope * romDepth + ptrSlack`), with proved discharge lemmas.
4. **Formal implication theorem (`certifiedBuildChecks_implies_decidable_hyps`, `C2b-1`)**:
   Proves that `(evaluateCertifiedChecks l fuelEraseMin inlineFuseEnabled rootIdx).mandatoryOk = true`
   formally implies every decidable hypothesis collected in `CertifiedDecidableHyps`.
5. **Scope note (`C2b-10`)**:
   Passing `evaluateCertifiedChecks` discharges the *decidable* compiler/world hypotheses listed in
   `CertifiedDecidableHyps`. Non-decidable semantic and proof-time hypotheses of `IxVMCertChain`
   (`WitnessIO.IxVMIOWorld`, `BigBoundSoundRelative`, `BigPtrEqClockBudgetRelative`,
   `U32WorldSpecBounded`, `CD3RootAgreement`, `Physical.Prepared.DepthCertified`,
   `rows.length ≤ 2^39`, and `hfuel` with concrete non-zero slopes and trace ROM depth) remain
   explicit theorem obligations outside this boolean gate.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`,
zero `partial`, zero `unsafe`. -/

set_option autoImplicit false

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

/-- Decidable certified-build flag guard (`S4-07`): refuses all uncertified pass flags
(`fieldLower`, `partialEval`, `enableGuesses`, `constFold`). -/
def checkNoUncertifiedPasses (fieldLower partialEval enableGuesses constFold : Bool) : Bool :=
  !fieldLower && !partialEval && !enableGuesses && !constFold

end Helpers

/-! ## Section 2: Exact `hfuel` Clock Bounds & Static `2^55` Discharge (`C2b-4`) -/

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
`IxVMCertChain.ixvmInlineFuseClockBound_le_two_pow_55` (when `inlineFuse = true`). -/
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
    (rootIdx : Nat := 0) : CertifiedChecksReport :=
  let s := l.prepared.environment.source
  let entryLocal := l.paramsEntryName?.getD (entryName 0)
  let roots := [entryLocal]
  let entryWrappers := match l.aliasSpec? with
    | some spec => [spec.entry]
    | none => []
  let noConstFold := Driver.firProgramEq l.firBase l.firWork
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
  let splitProgramOk :=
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
    | some lpOrig => LinkPasses.checkRunSub lpOrig lpRun l.boundFunIds
    | none => false
  let kernelPrimWorldOk := l.bigNatPlan.isEmpty || KernelPrimSpec.checkKernelPrimWorld s
  let emptyBindingsOk := !l.bigNatPlan.isEmpty || l.boundFunIds.isEmpty
  let p4RootOk := checkP4Root l.firInput l.firWork l.fuelErase.plan rootIdx
  let skipNonProgOk := entryWrappers.all fun nm => !isProgQName nm
  let skipNonIxVMIOOk := entryWrappers.all fun nm => !isIxVMIOQName nm
  let noCallsToSkipOk := checkNoCallsTo entryWrappers s
  let typedTierPreFuseOk := checkTypedTier s lpRun.tier
  let inlineFuseSideCondOk := checkInlineFuseSideCond lpRun.program.enums lpRun.program.functions
  let prunedFnsOk := checkPrunedFunctions s roots lpRun.program.functions
  let onlyPrunedOk := checkOnlyPruned s roots lpRun.program.functions
  let noDollarCallsOk := checkNoDollarCalls s
  let progNonGenericOk := checkProgNonGeneric s
  let noDollarMapsOk := checkNoDollarMaps s
  let libNoProgCallsStrictOk := checkLibNoProgCalls s
  let libNoProgCallsExceptWrapperOk := checkLibNoProgCallsExcept entryWrappers s
  let helpersSelfContainedOk := checkHelpersSelfContained lpRun.program.functions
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
      if inlineFuseEnabled then checkParamsFnsMem lpRun desc entryLocal root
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
termination_by e => sizeOf e

private def collectUnknownCallsList (sigs : InlineFuseProof.FnSigs) : List Lower.Expr → List String
  | [] => []
  | x :: xs => collectUnknownCalls sigs x ++ collectUnknownCallsList sigs xs
termination_by xs => sizeOf xs

private def collectUnknownCallsArms (sigs : InlineFuseProof.FnSigs) :
    List (Lower.Pat × Lower.Expr) → List String
  | [] => []
  | (_, b) :: rest => collectUnknownCalls sigs b ++ collectUnknownCallsArms sigs rest
termination_by arms => sizeOf arms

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

end CertifiedChecks

/-! ## Section 4: Formal Implication Theorem (`certifiedBuildChecks_implies_decidable_hyps`, `H9`) -/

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
      checkInlineFuseDriverExcept skip l.prepared.environment.source roots lpRun = true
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

/-! ## Section 4b: S6 Cutover Gate (`BigLoweredWorld`, Entry/Alias World & `H3` `PureVerify` Wiring) -/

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
    (hlow : BigNatLower.lowerProgramWithBigNat P cert sched = .ok (lp, plan))
    (s : Generic.Source F)
    (hchk : checkUnfusedBigLoweredWorld s lp plan boundFids = true) :
    BigNatWholeProof.BigLoweredWorld P cert sched lp plan s.world boundFids := by
  simp only [checkUnfusedBigLoweredWorld, checkUnboundWorldFunctions, Bool.and_eq_true] at hchk
  obtain ⟨⟨htables, hKpB⟩, hfuncs⟩ := hchk
  have hall : ∀ g ∈ lp.program.functions,
      (!LinkPasses.isUnboundFnNameB boundFids g.name || World.checkFunction s g) = true :=
    List.all_eq_true.mp hfuncs
  refine ⟨hlow, ?_, ?_, ?_, ?_, ?_⟩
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

/-- Expected canonical certified verifier root name. -/
def expectedCertifiedRootName : String := "IxCCAiur.IxVM.verify"

/-- Check that root `rootIdx` of `fr` is labeled `"IxCCAiur.IxVM.verify"` AND its Ixon address
matches the `.ixe` §4 name table entry for `"IxCCAiur.IxVM.verify"` (refusing any other root
such as `Entry.verifyPure` or an arbitrary `--root NAME=ADDR` alias). -/
def checkFrontPureVerifyRootName (fr : Driver.Front) (rootIdx : Nat) : Bool :=
  (fr.input.names[rootIdx]? == some expectedCertifiedRootName) &&
  match (IxCC.Src.AutoHints.extractNamedMap fr.input.env).toOption with
  | none => false
  | some named =>
    match named[expectedCertifiedRootName]?, fr.levels.src.roots[rootIdx]? with
    | some verifyAddr, some (rootAddr, srcRoot) =>
      (rootAddr == verifyAddr) && (fr.levels.src.lookup verifyAddr == some srcRoot)
    | _, _ => false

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

/-- Airtight S7 certified-cutover report extending `CertifiedChecksReport` with mandatory:
- Unfused-only enforcement (`unfusedOnlyOk`: refuses `inlineFuseEnabled = true`),
- `2^55` fuel floor enforcement (`fuelFloor55Ok`: refuses `fuelEraseMin < 2^55`),
- Unfused bound-intrinsic `BigLoweredWorld` checking (`unfusedBigLoweredWorldOk`),
- Decidable `Blake3` + `IxVMIO` world checking (`blake3WorldOk`, `ixvmIOWorldOk`, discharging `hix`),
- Strict alias selection & wrapper checks (`aliasSelectedOk`, `paramsAliasOk` refusing `none`),
- Unconditional `--params-entry` and `front? = some fr` enforcement (no vacuous skip branches),
- Root-identity check against `"IxCCAiur.IxVM.verify"` (`frontPureVerifyRootNameOk`),
- In-band `H3` `PureVerify` front-half checks (`frontFirMatchesInputOk`, `frontPureVerifyCIdsFound`,
  `frontPureVerifyArityOk`, `frontPureVerifyCtorsOk`, `frontPureVerifyDescOk`, `frontPureVerifyP4Ok`). -/
structure CertifiedCutoverReport where
  base : CertifiedChecksReport
  /-- True iff `inlineFuseEnabled = false` (fused mode is refused by the certified cutover gate). -/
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

/-- Airtight fail-closed S7 certified-cutover gate: unconditionally refuses `inlineFuse = true`,
`fuelEraseMin < 2^55`, `paramsEntry = false`, `aliasSpec? = none`, missing `front?`, or any root
other than `IxCCAiur.IxVM.verify`, and checks all decidable hypotheses of
`Translate.h10_ixvmC_sound_of_certifiedCutover` (including `Blake3` + `IxVMIO` world for `hix`,
alias selection, `BigLoweredWorld`, `{ firWork with exports := [] }`, and structural `H3`).
Remaining obligations outside this boolean gate: `hRun` (translator execution), `hBound` (bound
intrinsics), `hbud` (`ptrEq` clock budget), `hfuel` with concrete slopes/ROM depth, and
proof-time trace/verifier acceptance hypotheses. -/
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
  r.frontPureVerifyP4Ok

/-- Human-readable list of failed mandatory S7 certified-cutover checks. -/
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
     ("h3:p4CtorsMatch", r.frontPureVerifyP4Ok)]
  (checks.filter (!·.2)).map Prod.fst

/-- Evaluate every decidable S7 certified-cutover check on `(l, front?)`.
Unconditionally refuses `inlineFuseEnabled = true`, `fuelEraseMin < 2^55`, `l.paramsDesc? = none`,
`l.aliasSpec? = none`, `front? = none`, or any root other than `IxCCAiur.IxVM.verify`. -/
def evaluateCertifiedCutoverChecks (l : Driver.TypedLinked)
    (fuelEraseMin : Nat := FuelErase.minFuel55Bound)
    (inlineFuseEnabled : Bool := false)
    (rootIdx : Nat := 0)
    (front? : Option Driver.Front := none) : CertifiedCutoverReport :=
  let base := evaluateCertifiedChecks l fuelEraseMin inlineFuseEnabled rootIdx
  let s := l.prepared.environment.source
  let entryLocal := l.paramsEntryName?.getD (entryName 0)
  let firLow : Program := { l.firWork with exports := [] }
  let unfusedOnlyOk := !inlineFuseEnabled
  let fuelFloor55Ok := decide (FuelErase.minFuel55Bound ≤ fuelEraseMin)
  let unfusedBigLoweredWorldOk := match l.loweredRaw? with
    | some lpRaw => checkUnfusedBigLoweredWorld s lpRaw l.bigNatPlan l.boundFunIds
    | none => false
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
    | some desc, some root => checkParamsEntryFnWorld s desc entryLocal root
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
    | some fr => checkFrontPureVerifyRootName fr rootIdx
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
    guessesCompleteOk }

/-- Complete bundle of decidable S7 certified-cutover theorem hypotheses discharged whenever
`(evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?).mandatoryOk = true`. -/
structure CertifiedCutoverHyps (l : Driver.TypedLinked)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) (rootIdx : Nat)
    (front? : Option Driver.Front) : Prop where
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
      checkFrontPureVerifyRootName fr rootIdx = true ∧
      ∃ rootAddr srcRoot cids,
        fr.levels.src.roots[rootIdx]? = some (rootAddr, srcRoot) ∧
        FrontPureVerifyCIds.ofEnvSrc? fr.input.env fr.levels.src = some cids ∧
        checkFrontPureVerifyArity fr.levels rootIdx srcRoot = true ∧
        checkFrontPureVerifyCtors fr.levels cids = true ∧
        checkFrontPureVerifyDesc fr.levels desc cids = true ∧
        checkFrontPureVerifyP4 fr.levels l.firWork desc cids = true

/-- **Soundness of the airtight S7 certified-cutover boolean gate (`certifiedCutoverChecks_implies_hyps`)**:
passing `(evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?).mandatoryOk = true`
formally proves `inlineFuseEnabled = false`, `2^55 ≤ fuelEraseMin`, `FirChain`, unfused
`BigLoweredWorld`, `WitnessIO.IxVMIOWorld` (`hix`), alias selection (`selected`/`hEntryEq`),
`ParamsEntry` (`ParamsReadersWorld` + `hentry` + `hAlias`), root-name identity against
`IxCCAiur.IxVM.verify`, and all structural `H3` front-half checks. -/
theorem certifiedCutoverChecks_implies_hyps
    (l : Driver.TypedLinked) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (rootIdx : Nat) (front? : Option Driver.Front)
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?).mandatoryOk = true) :
    CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx front? := by
  unfold CertifiedCutoverReport.mandatoryOk evaluateCertifiedCutoverChecks evaluateCertifiedChecks at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNoCF, hFuel⟩, hDead⟩, hPoly⟩, hSplit⟩, hBC⟩,
    _hWR⟩, hTWFinal⟩, hKpB⟩, hEmptyB⟩, hP4Root⟩, _hSkipNP⟩, hSkipIO⟩, _hNoCallsSkip⟩,
    _hTierPre⟩, _hNoDolC⟩, _hProgNG⟩, _hNoDolM⟩, _hLibExc⟩, hUnfOnly⟩, hFloor55⟩, hUnfBig⟩,
    hB3W⟩, hIxIO⟩, hAliasSel⟩, hParamsAct⟩, hMatch⟩, hClean⟩, hFnsOrR⟩, hBCLow⟩, hMatchLow⟩,
    hCleanLow⟩, hEntryFn⟩, hAliasW⟩, hFrontProv⟩, hFirEq⟩, hRootNm⟩, hCIdsFound⟩, hArity⟩,
    hCtors⟩, hDescOk⟩, hP4Ok⟩ := h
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
  refine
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
            exact ⟨rootAddr, srcRoot, cids, rfl, rfl, hArity, hCtors, hDescOk, hP4Ok⟩ }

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
    (front? : Option Driver.Front) : Prop where
  cutover : CertifiedCutoverHyps l fuelEraseMin inlineFuseEnabled rootIdx front?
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
    (h : (evaluateCertifiedCutoverChecks l fuelEraseMin inlineFuseEnabled rootIdx front?).strictOk = true) :
    CertifiedCutoverStrictHyps l fuelEraseMin inlineFuseEnabled rootIdx front? := by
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

end S6CutoverGate

/-! ## Section 4c: General (Non-`--params-entry`) Certified Build Gate (`S1-08` + `S1-01`) -/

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
  /-- `l.prepared.find? l.entry = some entry` with `entry.resolved.name == qualified (entryName 0)`. -/
  entrySelectedOk : Bool
  /-- Decidable `B-5` gate: `IxCC.Ground.Pipeline`'s `IxCC.Correct.groundCheck` (`groundOkB`)
  accepts root 0 of `fr` via `Driver.firView fr.levels.src` with `abi.arity == arity`. -/
  groundCheckOk : Bool
  /-- Decidable `FrontSound` gate: `IxCC.Recheck.allRelTermsB fr.input.program` discharging
  `IxCC.Recheck.AllRelTerms fr.input.program` for checked-table source pullback without an
  undischarged `FrontTableRefines` hypothesis. -/
  allRelTermsOk : Bool
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Fail-closed mandatory gate for general (non-`--params-entry`) `--certified-build` targets
(`S1-08` + `S1-01` + `S3-4` + `S3-5` + `B-4` + `B-5`), plus the decidable hypotheses of the
`BigNatClaim` / `GroundCompose` / `FrontSound` headlines (`bigCoreProgram`, `exportParamsOk`,
empty bindings, root fuel plan, entry selection, `groundCheck`/`groundOkB`, and `allRelTermsB`). -/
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
  r.entrySelectedOk &&
  r.groundCheckOk &&
  r.allRelTermsOk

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
     ("entrySelected", r.entrySelectedOk),
     ("groundCheck", r.groundCheckOk),
     ("allRelTerms", r.allRelTermsOk)]
  (checks.filter (!·.2)).map Prod.fst

/-- Evaluate every decidable general certified-build check on `(l, fr, arity)` (`S1-08` + `S1-01`
+ `B-4` + `B-5`). -/
def evaluateGeneralCertifiedChecks (l : Driver.TypedLinked) (fr : Driver.Front) (arity : Nat)
    (fuelEraseMin : Nat := FuelErase.minFuel55Bound)
    (inlineFuseEnabled : Bool := false) : GeneralCertifiedReport :=
  let s := l.prepared.environment.source
  let shapeCheckCanonOk := Driver.shapeCheckCanon fr.levels arity
  let noOpaqueOk := fr.levels.src.table.opaqueByValue.toList.isEmpty
  let noGuessesOk := fr.levels.src.table.guess.toList.isEmpty
  let noCsimpOk := fr.levels.src.table.resolve.toList.all fun (_, r) =>
    match r with | .csimp .. => false | _ => true
  let noArrayLimbOk := fr.levels.src.table.resolve.toList.all fun (_, r) =>
    Driver.aiurSupportedResolve r
  let frontFirMatchesInputOk := Driver.firProgramEq fr.levels.fir l.firInput
  let noConstFoldOk := Driver.firProgramEq l.firBase l.firWork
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
  let splitProgramOk :=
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
  let entrySelectedOk := match l.prepared.find? l.entry with
    | some entry => entry.resolved.name == qualified (entryName 0)
    | none => false
  let groundCheckOk := Driver.groundCheckFrontArityOk fr arity
  let allRelTermsOk := IxCC.Recheck.allRelTermsB fr.input.program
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
    entrySelectedOk
    groundCheckOk
    allRelTermsOk }

/-- Bundle of decidable soundness hypotheses formally discharged whenever
`(evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true`
(`S1-08` + `S1-01` + `S1-05` + `S1-12` + `B-4` + `B-5`). -/
structure GeneralCertifiedHyps (l : Driver.TypedLinked) (fr : Driver.Front)
    (arity : Nat) (fuelEraseMin : Nat) (inlineFuseEnabled : Bool) : Prop where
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
    FirPassCompose.FirChain l.firInput l.fuelErase.program l.firDead l.firPoly l.firBase
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf
  unfused : inlineFuseEnabled = false
  typedWorld : TypedWorld.checkTypedWorld l.prepared.environment.source l.lowered = true
  worldReport : (Driver.typedWorldReport l).ok = true
  unfusedBigLoweredWorld :
    ∃ lpRaw,
      l.loweredRaw? = some lpRaw ∧
      checkUnfusedBigLoweredWorld l.prepared.environment.source lpRaw l.bigNatPlan l.boundFunIds = true
  rootExport : ∃ g0 g4, fr.levels.fir.exports[0]? = some g0 ∧ l.firWork.exports[0]? = some g4
  ptrEqCtorBounded :
    l.ptrEqWrapFns = [] ∨
    PtrEqReflect.checkReflEqProgramCtorBounded l.firWork l.lowered.cert
      (PtrEqReflect.discoverPtrEqCands l.firWork l.lowered.cert) = true
  activePtrEqCtorBounded :
    checkActivePtrEqCtorBounded l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan = true
  ptrEqClockBudget :
    BigNatWholeProof.BigPtrEqClockBudgetRelative l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan
      (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
  guessesComplete : ∀ c g, fr.levels.src.table.guessOf c = some g → g.comp?.isSome = true
  bigCore : bigCoreProgram l.firWork l.lowered.cert l.bigNatPlan = true
  exportParams : TypedBackward.exportParamsOk l.firWork l.lowered.cert = true
  emptyBindings : l.bigNatPlan.isEmpty = true → l.boundFunIds = []
  p4Root : checkP4Root l.firInput l.firWork l.fuelErase.plan 0 = true
  entrySelected :
    ∃ entry,
      l.prepared.find? l.entry = some entry ∧
      entry.resolved.name = qualified (entryName 0)
  groundCheck :
    ∃ target root abi,
      fr.levels.src.roots.head? = some (target, root) ∧
      IxCC.Correct.groundCheck fr.input.kernel fr.levels.src fr.levels.checked
        fr.cert.relevance (Driver.firView fr.levels.src) target = .ok abi ∧
      abi.arity = arity
  allRelTerms : IxCC.Recheck.AllRelTerms fr.input.program

/-- **Soundness of the general (non-`--params-entry`) certified-build gate
(`generalCertifiedChecks_implies_hyps`, `S1-08` + `S1-01` + `S3-4` + `S3-5` + `B-4` + `B-5`)**:
passing `(evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true`
formally proves canonical first-order shape progress (`shapeCheckCanon`, `NeverStuck`), absence of
`opaqueByValue` / `.guess` / `.csimp` / `.array` / `.limb` entries, `FirChain`, `TypedWorld`,
unfused `BigLoweredWorld`, `ptrEqCtorBounded` + `BigPtrEqClockBudgetRelative`, `guessesComplete`,
entry selection, `IxCC.Correct.groundCheck` (`groundOkB`) with `abi.arity = arity`, `AllRelTerms`,
and the decidable `BigNatClaim` headline hypotheses `bigCoreProgram`, `exportParamsOk`, empty
bindings, and `checkP4Root`. -/
theorem generalCertifiedChecks_implies_hyps
    (l : Driver.TypedLinked) (fr : Driver.Front) (arity : Nat)
    (fuelEraseMin : Nat) (inlineFuseEnabled : Bool)
    (h : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true) :
    GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled := by
  unfold GeneralCertifiedReport.mandatoryOk evaluateGeneralCertifiedChecks at h
  dsimp only at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hShapeCanon, hNoOpaque⟩, hNoGuesses⟩, hNoCsimp⟩, hNoArrayLimb⟩,
    hFirEq⟩, hNoCF⟩, hFuel⟩, hDead⟩, hPoly⟩, hSplit⟩, hWorld⟩, hUnfOnly⟩, hUnfBig⟩,
    hRootExp⟩, hPtrCtor⟩, hGuessComp⟩, hBigCore⟩, hExpParams⟩, hEmptyB⟩, hP4Root⟩,
    hEntrySel⟩, hGroundChk⟩, hAllRel⟩ := h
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
  have hSplitChain :
      l.firBase = l.firPoly ∨
      SplitFastpath.checkSplitProgram l.firPoly l.firBase = true := by
    rcases (Bool.or_eq_true _ _).mp hSplit with hEq | hChk
    · exact Or.inl (Driver.firProgramEq_eq hEq).symm
    · exact Or.inr hChk
  simp only [Option.isSome_iff_exists] at hRootExp
  obtain ⟨⟨g0, hg0⟩, ⟨g4, hg4⟩⟩ := hRootExp
  refine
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
      firChain := ⟨hFuelChain, hDeadChain, hPolyChain, hSplitChain⟩
      unfused := hNIF
      typedWorld := hWorld.1
      worldReport := hWorld.2
      unfusedBigLoweredWorld := by
        cases hRaw : l.loweredRaw? with
        | none => rw [hRaw] at hUnfBig; cases hUnfBig
        | some lpRaw =>
          rw [hRaw] at hUnfBig
          exact ⟨lpRaw, rfl, hUnfBig⟩
      rootExport := ⟨g0, g4, hg0, hg4⟩
      ptrEqCtorBounded := checkPtrEqCtorBounded_sound hPtrCtor.1
      activePtrEqCtorBounded := hPtrCtor.2
      ptrEqClockBudget :=
        bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
          (BigNatWholeProof.bigCoreProgram_checked hBigCore) hPtrCtor.2
      guessesComplete := checkGuessesComplete_sound hGuessComp
      bigCore := hBigCore
      exportParams := hExpParams
      emptyBindings := fun hE => by
        rw [hE] at hEmptyB
        simp only [Bool.not_true, Bool.false_or] at hEmptyB
        exact List.isEmpty_iff.mp hEmptyB
      p4Root := hP4Root
      entrySelected := by
        cases hSel : l.prepared.find? l.entry with
        | none => rw [hSel] at hEntrySel; cases hEntrySel
        | some entry =>
          rw [hSel] at hEntrySel
          exact ⟨entry, rfl, beq_iff_eq.mp hEntrySel⟩
      groundCheck := Driver.groundCheckFrontArityOk_spec hGroundChk
      allRelTerms := IxCC.Recheck.allRelTerms_of_check hAllRel }

end GeneralCertifiedGate

/-! ## Section 4d: General Driver-Level Soundness Headline Theorems (`B-4` + `B-5`) -/

section GeneralDriverHeadline

private abbrev G := Aiur.Library.U32.Goldilocks.F

private theorem obs_con_nil_ne_nat {I : IxCC.Lam.Erase.Input} {c : IxCC.Src.CId}
    {ls : IxCC.Src.Levels} {s : Bool} {lv D i : Nat} {ty : IxCC.Src.Term}
    (hd : I.decl? c = some (.ctor s lv D i 0 0 ty)) (n : Nat) :
    IxCC.Correct.obsOf I (.con c ls [] []) ≠ some (.nat n) := by
  unfold IxCC.Correct.obsOf
  rw [IxCC.Lam.Erase.Proof.eraseVal_con, hd]
  dsimp only
  cases hu : I.unbox? D (IxCC.Src.Profile.normalize (IxCC.Src.profileOf ls) (I.lvls c)) with
  | some j =>
    cases j <;> simp [IxCC.Lam.Erase.eraseNth]
  | none =>
    dsimp only
    split
    · simp
    · simp [IxCC.Lam.Erase.eraseKept, IxCC.Lam.Erase.Input.ctorKey,
        IxCC.Lam.Erase.Proof.obsV, IxCC.Lam.Erase.Proof.obsList]

/-- Bridge a `GeneralCertifiedHyps` bundle and an escape-free `CheckedProgram` `Nat` observation
directly into `IxCC.Correct.keyOf` and `IxCC.Correct.SameDenotation` at `Grounding.litE nOut`
(automatically ruling out the `checkShapeCanonEnum` disjunct via `obs_con_nil_ne_nat`). -/
private theorem grounded_nat_sameDenotation_of_general.{w}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (H : GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled)
    {as : List G} (hlen : as.length = arity)
    {kSrc : Nat} {vSrc : IxCC.Sem.Lang.Val IxCC.Lam.Erase.Proof.CheckedProgram} {nOut : Nat}
    (hSrcRun : IxCC.Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
      (0, as.map ZMod.val) kSrc = .ok vSrc)
    (hObsNat : IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) vSrc = some (.nat nOut)) :
    ∃ target rootC,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      IxCC.Correct.keyOf fr.input.kernel.acc target =
        some (IxCC.Correct.keyMap fr.input.kernel.rd rootC) ∧
      IxCC.Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE nOut) := by
  obtain ⟨target, rootC, abi, hrootHead, hgc, habiAr⟩ := H.groundCheck
  obtain ⟨root', res, hroot', hres, hkey, hparams, hG, -⟩ := GroundCompose.groundCheck_spec hgc
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hrootHead))).2
  subst hrr
  have hroot0 : fr.levels.src.roots[0]? = some (target, root') := by
    rw [← List.head?_eq_getElem?]; exact hrootHead
  obtain ⟨_, cS, hrootS, hCanon⟩ := H.shapeCanonSpec
  have hRootEq : cS = root' := (Prod.mk.inj (Option.some.inj (hrootS.symm.trans hroot0))).2
  rw [hRootEq] at hCanon
  obtain ⟨v, hsrc, rfl⟩ := IxCC.Correct.srcRun_ok hrootHead hSrcRun
  rcases hCanon with hShapeNat | ⟨D, hShapeEnum⟩
  · have hnat := Progress.natRootOk_of_checkShapeCanonNat hShapeNat
    unfold IxCC.SrcShape.natRootOk at hnat
    rw [hroot0] at hnat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
    have hresNat : IxCC.Correct.resTy fr.levels.src root' = some .nat :=
      GroundCompose.resTy_nat_of_resultTy hnat.2
    rw [hresNat] at hres
    cases hres
    have harity : (as.map ZMod.val).length = IxCC.Correct.arityOf fr.levels.src root' := by
      rw [List.length_map, hlen, ← habiAr]
      simp [IxCC.Correct.Abi.arity, hparams]
    obtain ⟨n, rfl⟩ := Progress.canonNat_of_checkShapeCanonNat hroot0
      (ns := as.map ZMod.val) (by rw [List.length_map, hlen]; exact hShapeNat) hsrc
    have hlitObs : IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram)
        ((IxCC.Lam.Erase.Input.ofProgram fr.levels.src fr.levels.checked, IxCC.Src.Value.lit n) :
          IxCC.Sem.Lang.Val IxCC.Lam.Erase.Proof.CheckedProgram) = some (.nat n) := rfl
    rw [hlitObs] at hObsNat
    have hEqN : n = nOut := by cases hObsNat; rfl
    subst hEqN
    rw [← harity] at hG
    refine ⟨target, root', hrootHead, hkey, ?_⟩
    intro V _ M φ ρ
    exact hG.same M hsrc ⟨n, rfl⟩ φ ρ
  · obtain ⟨c, ls, s, lv, idx, ty, rfl, hdecl⟩ := Progress.canonEnum_of_checkShapeCanonEnum hroot0
      (ns := as.map ZMod.val) (by rw [List.length_map, hlen]; exact hShapeEnum) hsrc
    exact absurd hObsNat
      (obs_con_nil_ne_nat (I := IxCC.Lam.Erase.Input.ofProgram fr.levels.src fr.levels.checked) hdecl nOut)

/-- **Core General Certified Driver Theorem consuming `GeneralCertifiedHyps` (`B-4` + `B-5`)**:
takes any `GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled` (produced by
`generalCertifiedChecks_implies_hyps`), `Recheck.runFir`, unfused `lowerProgramWithBigNat`, and
an accepted Goldilocks circuit execution on `qualified (entryName 0)`, and proves:
1. Escape-free `CheckedProgram` source execution matching the circuit result (`BTVR`, `Represents`,
   `ValRel`, `ObsEq`);
2. Checked-table source pullback to `IxCC.Src.run { fr.input.program with table }` with ZERO
   undischarged `FrontTableRefines` hypothesis (discharged via `IxCC.Recheck.runFir_checkedTable`
   and `IxCC.Recheck.runFir_backward_to_checked_table`). -/
theorem generalCertified_big_source_sound
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hf : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hlow : ∃ lpRaw,
      l.loweredRaw? = some lpRaw ∧
      BigNatLower.lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched =
        .ok (lpRaw, l.bigNatPlan))
    (H : GeneralCertifiedHyps l fr arity fuelEraseMin inlineFuseEnabled)
    {id : String → Except String Nat}
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} (hlen : as.length = arity)
    {result : Aiur.Value G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system
      ⟨qualified (entryName 0), wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system
        ⟨qualified (entryName 0), wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindings : List (FunId × String)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * BigNatChainBridge.groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin) :
    ∃ (table : IxCC.Src.Table) (lpRaw : TypedLower.LoweredProgram) (f : FunId)
      (value : SourceValue G) (heap : Heap G) (k : Nat) (v v0 : IxCC.Fir.Val)
      (kSrc : Nat) (vSrc : IxCC.Sem.Lang.Val IxCC.Lam.Erase.Proof.CheckedProgram),
      IxCC.Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
      l.loweredRaw? = some lpRaw ∧
      BigNatLower.lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched =
        .ok (lpRaw, l.bigNatPlan) ∧
      fr.levels.fir.exports[0]? = some f ∧
      l.firWork.exports[0]? = some f ∧
      lpRaw.exportReps[0]? =
        some (BigNatWholeProof.retBigRep l.lowered.cert l.bigNatPlan
          (bigFast l.firWork l.lowered.cert) f).toBaseRep ∧
      BigNatWholeProof.BTVR l.firWork l.lowered.cert l.bigNatPlan
        (bigFast l.firWork l.lowered.cert) heap
        (BigNatWholeProof.retBigRep l.lowered.cert l.bigNatPlan
          (bigFast l.firWork l.lowered.cert) f) v value ∧
      Aiur.Represents (BigNatChainBridge.decodedTraceROM compiled rom) heap value result ∧
      IxCC.Fir.evalCall fr.levels.fir k f ((as.map ZMod.val).map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel l.deadIsDead v v0 ∧
      IxCC.Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
        (0, as.map ZMod.val) kSrc = .ok vSrc ∧
      IxCC.Sem.Lang.ObsEq (S := IxCC.Lam.Erase.Proof.CheckedProgram) (T := IxCC.Fir.Program)
        vSrc v0 ∧
      (∀ {addr : Ixon.Address} {rootIn : IxCC.Src.CId},
        fr.input.program.roots[0]? = some (addr, rootIn) →
        IxCC.Recheck.InstalledNotStuck fr.cfg fr.input.program fr.cert rootIn
          ((as.map ZMod.val).map IxCC.Src.Value.lit) →
        ∀ {kP : Nat} {vP : IxCC.Src.Value},
          IxCC.Src.run { fr.input.program with table } kP rootIn
            ((as.map ZMod.val).map IxCC.Src.Value.lit) = .ok vP →
          IxCC.Recheck.ObsPullback
            (IxCC.Recheck.srcInputObs { fr.input.program with table } fr.levels.checked vP)
            (IxCC.Fir.obsV v0)) := by
  obtain ⟨lpRaw, hRawEq, hlowEq⟩ := hlow
  obtain ⟨lpRaw', hRawEq', hUnfChk⟩ := H.unfusedBigLoweredWorld
  rw [hRawEq, Option.some.injEq] at hRawEq'
  subst hRawEq'
  have lw : BigNatWholeProof.BigLoweredWorld l.firWork l.lowered.cert l.resolvedSched lpRaw
      l.bigNatPlan l.prepared.environment.source.world (bindings.map Prod.fst) := by
    rw [hBindFids]
    exact bigLoweredWorld_of_checkUnfused TypedGadgets.fieldCompatible64_goldilocks hlowEq
      l.prepared.environment.source hUnfChk
  have hc : FirPassCompose.FirChain fr.levels.fir l.fuelErase.program l.firDead l.firPoly l.firWork
      l.fuelErase.plan fuelEraseMin l.deadIsDead l.polyOrigOf := by
    rw [H.frontFirEq, H.constFoldEq]
    exact H.firChain
  obtain ⟨f, _, hexpIn, _, _, _, hplan⟩ := checkP4Root_sound H.p4Root
  have hexp0 : fr.levels.fir.exports[0]? = some f := by rw [H.frontFirEq]; exact hexpIn
  have hexp4 : l.firWork.exports[0]? = some f :=
    (FirPassCompose.firChain_exports_getElem? hc 0).trans hexp0
  have hexpMem0 : f ∈ fr.levels.fir.exports := List.mem_of_getElem? hexp0
  obtain ⟨entry, hsel, hname⟩ := H.entrySelected
  have hEmpty : l.bigNatPlan.isEmpty = true → bindings = [] := fun hE =>
    List.map_eq_nil_iff.mp (hBindFids.trans (H.emptyBindings hE))
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, _, _, hrepGet, hbtvr, hrep, h0, hrel, _, _⟩ :=
    BigNatChainBridge.typed_circuit_sound_big_bound_firChain_relative_goldilocks hc l.prepared lw
      H.bigCore H.exportParams compiled physical certified bits groupPlan activated hsel hname hexp4
      hplan hexpMem0 valid (hname.symm ▸ signed) (hname.symm ▸ rooted) outside hrows checked arguments decoded
      H.ptrEqClockBudget hBound hEmpty hfuel
  have hvals : as.map ZMod.val = ns := Claim.vals_of_fields hns hargs
  subst hvals
  obtain ⟨target, rootC, abi, hrootHead, hgc, habiAr⟩ := H.groundCheck
  obtain ⟨root', _, hroot', _, _, hparams, _, _⟩ := GroundCompose.groundCheck_spec hgc
  have hrr : root' = rootC := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hrootHead))).2
  subst hrr
  have harity : (as.map ZMod.val).length = IxCC.Correct.arityOf fr.levels.src root' := by
    rw [List.length_map, hlen, ← habiAr]
    simp [IxCC.Correct.Abi.arity, hparams]
  have hcov : fr.levels.Covered fr.cert (0, as.map ZMod.val) :=
    .inl (GroundCompose.exactDeclared_of_arity hrootHead harity)
  have hcovFO : fr.levels.CoveredFO fr.cfg fr.cert 0 (as.map ZMod.val).length :=
    .inl (GroundCompose.exactDeclaredFO_of_arity hrootHead harity)
  have hrun0 : IxCC.Fir.run fr.levels.fir k f ((as.map ZMod.val).map fun n => .lit (.nat n)) = .ok v0 := by
    rw [IxCC.Fir.run_eq]; exact h0
  have hNeverStuck : Compose.NeverStuck ⟨fr.levels.src, fr.levels.checked⟩ (0, as.map ZMod.val) :=
    H.neverStuck (as.map ZMod.val) (by rw [List.length_map]; exact hlen)
  obtain ⟨kSrc, vSrc, hSrcRun, hObsEq⟩ :=
    Compose.source_of_fir_run_of_neverStuck hf hexp0 hrun0 hcov hNeverStuck
  obtain ⟨table, htab, _, _⟩ := IxCC.Recheck.runFir_checkedTable hf
  refine ⟨table, lpRaw, f, value, heap, k, v, v0, kSrc, vSrc,
    htab, hRawEq, hlowEq, hexp0, hexp4, hrepGet, hbtvr, hrep, h0, hrel, hSrcRun, hObsEq, ?_⟩
  intro addr rootIn hPRoot hIns kP vP hRunP
  have hcovLen : fr.levels.CoveredFO fr.cfg fr.cert 0
      (((as.map ZMod.val).map fun n => IxCC.Fir.Val.lit (.nat n))).length := by
    simpa only [List.length_map] using hcovFO
  exact IxCC.Recheck.runFir_backward_to_checked_table hf H.allRelTerms htab hPRoot hexp0
    (BigNatChainBridge.structuredArgs_nats fr.levels (as.map ZMod.val)) hcovLen hIns hRunP hrun0

/-- **General Certified Gate → Arbitrary-Precision `BigNat` Semantics + Grounding Headline (`B-4` + `B-5`)**:
consumes `(evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true`
via `generalCertifiedChecks_implies_hyps` and proves:
1. Escape-free `CheckedProgram` source evaluation returning `some (.nat r.toNat)` (zero 56-bit cap);
2. Checked-table `FrontTableRefines`-free pullback to `IxCC.Src.run { fr.input.program with table }`;
3. Kernel target key agreement and `IxCC.Correct.SameDenotation` at `Grounding.litE r.toNat` via
   `GroundCompose`. -/
theorem generalCertified_big_accepted_nat.{w}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hf : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hlow : ∃ lpRaw,
      l.loweredRaw? = some lpRaw ∧
      BigNatLower.lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched =
        .ok (lpRaw, l.bigNatPlan))
    (hGate : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    (hbig : l.loweredRaw?.bind (fun lp => lp.exportIsBigNat[0]?) = some true)
    {id : String → Except String Nat}
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} (hlen : as.length = arity)
    {result : Aiur.Value G} {r : BigNatClaim.BigNatResult}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system
      ⟨qualified (entryName 0), wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system
        ⟨qualified (entryName 0), wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindings : List (FunId × String)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * BigNatChainBridge.groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin)
    (hrom : r.RepresentsRom (BigNatChainBridge.decodedTraceROM compiled rom) result) :
    (∃ kSrc vSrc,
      IxCC.Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
        (0, as.map ZMod.val) kSrc = .ok vSrc ∧
      IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) vSrc = some (.nat r.toNat)) ∧
    (∃ table,
      IxCC.Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
      ∀ {addr : Ixon.Address} {rootIn : IxCC.Src.CId},
        fr.input.program.roots[0]? = some (addr, rootIn) →
        IxCC.Recheck.InstalledNotStuck fr.cfg fr.input.program fr.cert rootIn
          ((as.map ZMod.val).map IxCC.Src.Value.lit) →
        ∀ {kP : Nat} {vP : IxCC.Src.Value},
          IxCC.Src.run { fr.input.program with table } kP rootIn
            ((as.map ZMod.val).map IxCC.Src.Value.lit) = .ok vP →
          IxCC.Recheck.srcInputObs { fr.input.program with table } fr.levels.checked vP =
            some (.nat r.toNat)) ∧
    (∃ target rootC,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      IxCC.Correct.keyOf fr.input.kernel.acc target =
        some (IxCC.Correct.keyMap fr.input.kernel.rd rootC) ∧
      IxCC.Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE r.toNat)) := by
  have H := generalCertifiedChecks_implies_hyps l fr arity fuelEraseMin inlineFuseEnabled hGate
  obtain ⟨table, lpRaw, f, value, heap, _, v, v0, kSrc, vSrc,
      htab, hRawEq, hlowEq, _, hexp4, _, hbtvr, hrep, _, hrel, hSrcRun, hObsEq, hPull⟩ :=
    generalCertified_big_source_sound hf hlow H compiled physical certified bits groupPlan activated
      valid hlen signed rooted outside hrows checked arguments decoded hBindFids hBound hfuel
  rw [hRawEq] at hbig
  dsimp only [Option.bind] at hbig
  rw [BigNatClaim.retBigRep_eq_bigNat_of_exportIsBigNat hlowEq hexp4 hbig] at hbtvr
  have hvalid : (BigNatChainBridge.decodedTraceROM compiled rom).Valid :=
    BigNatClaim.decodedTraceROM_valid compiled valid
  obtain ⟨rfl, hobsNat, _⟩ :=
    BigNatClaim.result_bigNat_rom TypedGadgets.fieldCompatible64_goldilocks.toFieldCompatible
      hvalid hbtvr hrep hrom
  have hv0 : v0 = .lit (.nat r.toNat) := hrel.eq_of_lit
  subst hv0
  have hSrcObsNat : IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) vSrc =
      some (.nat r.toNat) := Eq.trans hObsEq hobsNat
  refine ⟨⟨kSrc, vSrc, hSrcRun, hSrcObsNat⟩,
    ⟨table, htab, fun {_ _} hPRoot hIns {_ _} hRunP => hPull hPRoot hIns hRunP (.nat r.toNat) hobsNat⟩,
    grounded_nat_sameDenotation_of_general.{w} H hlen hSrcRun hSrcObsNat⟩

/-- **General Certified Gate → Unboxed Field-`Nat` Semantics + Grounding Headline (`B-4` + `B-5`)**:
consumes `(evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true`
via `generalCertifiedChecks_implies_hyps` for any non-`BigNat` single-field `Nat` export (covering
`natCase` and all `< 2^56` `Nat`-returning closures), proving escape-free `CheckedProgram` source
evaluation returning `some (.nat y.val)`, checked-table `FrontTableRefines`-free pullback to
`IxCC.Src.run { fr.input.program with table }`, target key agreement, and
`IxCC.Correct.SameDenotation` at `Grounding.litE y.val`. -/
theorem generalCertified_field_accepted_nat.{w}
    {l : Driver.TypedLinked} {fr : Driver.Front}
    {arity fuelEraseMin : Nat} {inlineFuseEnabled : Bool}
    (hf : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    (hlow : ∃ lpRaw,
      l.loweredRaw? = some lpRaw ∧
      BigNatLower.lowerProgramWithBigNat l.firWork l.lowered.cert l.resolvedSched =
        .ok (lpRaw, l.bigNatPlan))
    (hGate : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin inlineFuseEnabled).mandatoryOk = true)
    {retR : TypedRep.Rep}
    (hnotBig : (l.loweredRaw?.bind (fun lp => lp.exportIsBigNat[0]?)).getD false = false)
    (hret : l.loweredRaw?.bind (fun lp => lp.exportReps[0]?) = some retR)
    (hfn : retR.isFieldNat = true)
    {id : String → Except String Nat}
    (compiled : Aiur.Optimized.ModulesArtifact l.prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} (hlen : as.length = arity)
    {y : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system
      ⟨qualified (entryName 0), wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system
        ⟨qualified (entryName 0), wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindings : List (FunId × String)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.field y))
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hfuel :
      (bindSlope + 1) * BigNatChainBridge.groupedCircuitDepth compiled rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM compiled rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin) :
    (∃ kSrc vSrc,
      IxCC.Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
        (0, as.map ZMod.val) kSrc = .ok vSrc ∧
      IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) vSrc = some (.nat y.val)) ∧
    (∃ table,
      IxCC.Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
      ∀ {addr : Ixon.Address} {rootIn : IxCC.Src.CId},
        fr.input.program.roots[0]? = some (addr, rootIn) →
        IxCC.Recheck.InstalledNotStuck fr.cfg fr.input.program fr.cert rootIn
          ((as.map ZMod.val).map IxCC.Src.Value.lit) →
        ∀ {kP : Nat} {vP : IxCC.Src.Value},
          IxCC.Src.run { fr.input.program with table } kP rootIn
            ((as.map ZMod.val).map IxCC.Src.Value.lit) = .ok vP →
          IxCC.Recheck.srcInputObs { fr.input.program with table } fr.levels.checked vP =
            some (.nat y.val)) ∧
    (∃ target rootC,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      IxCC.Correct.keyOf fr.input.kernel.acc target =
        some (IxCC.Correct.keyMap fr.input.kernel.rd rootC) ∧
      IxCC.Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE y.val)) := by
  have H := generalCertifiedChecks_implies_hyps l fr arity fuelEraseMin inlineFuseEnabled hGate
  obtain ⟨table, lpRaw, f, value, heap, _, v, v0, kSrc, vSrc,
      htab, hRawEq, hlowEq, _, hexp4, hrepGet, hbtvr, hrep, _, hrel, hSrcRun, hObsEq, hPull⟩ :=
    generalCertified_big_source_sound hf hlow H compiled physical certified bits groupPlan activated
      valid hlen signed rooted outside hrows checked arguments decoded hBindFids hBound hfuel
  rw [hRawEq] at hnotBig hret
  dsimp only [Option.bind] at hnotBig hret
  have hnotBigD : lpRaw.exportIsBigNat.getD 0 false = false := by
    simpa only [List.getD_eq_getElem?_getD] using hnotBig
  rw [BigNatClaim.retBigRep_eq_base_of_getD_false hlowEq hexp4 hnotBigD hrepGet hret] at hbtvr
  obtain ⟨n, hltN, rfl, hy⟩ := BigNatClaim.result_big_fieldNat hfn hbtvr hrep
  have hval : y.val = n := by rw [← hy]; exact Claim.val_natCast_lt hltN
  have hv0 : v0 = .lit (.nat n) := hrel.eq_of_lit
  subst hv0
  have hobsNat : IxCC.Fir.obsV (.lit (.nat n)) = some (.nat y.val) := by
    rw [hval]; rfl
  have hSrcObsNat : IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) vSrc =
      some (.nat y.val) := Eq.trans hObsEq hobsNat
  refine ⟨⟨kSrc, vSrc, hSrcRun, hSrcObsNat⟩,
    ⟨table, htab, fun {_ _} hPRoot hIns {_ _} hRunP => hPull hPRoot hIns hRunP (.nat y.val) hobsNat⟩,
    grounded_nat_sameDenotation_of_general.{w} H hlen hSrcRun hSrcObsNat⟩

/-- **Full Driver-Level End-to-End Headline for General Certified Builds (`BigNat` outputs, `B-4` + `B-5`)**:
connects the actual `ixcc-aiur` certified general pipeline end-to-end:
`Driver.frontGrounded` (with `IxCC.Correct.groundCheck`/`groundOkB`) →
`Driver.linkTypedWithEnv` (general certified unfused) →
`(evaluateGeneralCertifiedChecks l fr arity fuelEraseMin false).mandatoryOk = true` →
`Driver.compileTypedPackageCertified` (`ArtifactValid`) →
`checkStaticHfuel55 false ... = true`
into `ArtifactValid`, `pkg.certifiedArtifact = true`, `GroundedFrontWitness`, escape-free source
execution, checked-table `FrontTableRefines`-free pullback, and `IxCC.Correct.SameDenotation` at
arbitrary-precision `Grounding.litE r.toNat`. -/
theorem generalCertified_driver_end_to_end_bigNat.{w}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {fOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFront : Driver.frontGrounded bytes equations roots noInlineAddrs limits fOpts = .ok fr)
    {sched : Schedule.CircuitSchedule} {compression : Driver.CompressionOptions}
    {fuelErase deadFieldErase partialEvalTargeted : Bool} {fuelEraseMin : Nat}
    {l : Driver.TypedLinked}
    (hLink : Driver.linkTypedWithEnv (some fr.input.env) fr.levels.src fr.userFir 0 sched
      false false false compression fuelErase fuelEraseMin deadFieldErase false
      partialEvalTargeted true false = .ok l)
    {arity : Nat}
    (hGate : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin false).mandatoryOk = true)
    (hbig : l.loweredRaw?.bind (fun lp => lp.exportIsBigNat[0]?) = some true)
    {kind : CompiledCert.ArtifactKind} {pkgArgs : List Nat}
    {logBlowup : Nat} {autoGroup : Bool} {autoGroupMaxMembers : Nat}
    {groupPlanOpt : Option (List (String × List String))}
    {modArt : Aiur.Optimized.ModulesArtifact l.prepared} {pkg : Driver.Compiled}
    (hComp : Driver.compileTypedPackageCertified l sched kind pkgArgs logBlowup autoGroup
      autoGroupMaxMembers groupPlanOpt = .ok (modArt, pkg))
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared modArt.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified modArt.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} (hlen : as.length = arity)
    {result : Aiur.Value G} {r : BigNatClaim.BigNatResult}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed modArt.circuit.system
      ⟨qualified (entryName 0), wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message modArt.circuit.system
        ⟨qualified (entryName 0), wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindings : List (FunId × String)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues modArt.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode modArt.specialized.program.enums = some result)
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStatic55 :
      checkStaticHfuel55 false fuelEraseMin pkg.inlinedFnCount pkg.maxExpandDepth 0
        bindSlope bindSlack
        (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM modArt rom)) = true)
    (hrom : r.RepresentsRom (BigNatChainBridge.decodedTraceROM modArt rom) result) :
    Aiur.Optimized.ArtifactValid modArt.circuit.inlined.program l.prepared.entries
      modArt.circuit.artifact ∧
    pkg.certifiedArtifact = true ∧
    GroundCompose.GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
    (∃ kSrc vSrc,
      IxCC.Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
        (0, as.map ZMod.val) kSrc = .ok vSrc ∧
      IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) vSrc = some (.nat r.toNat)) ∧
    (∃ table,
      IxCC.Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
      ∀ {addr : Ixon.Address} {rootIn : IxCC.Src.CId},
        fr.input.program.roots[0]? = some (addr, rootIn) →
        IxCC.Recheck.InstalledNotStuck fr.cfg fr.input.program fr.cert rootIn
          ((as.map ZMod.val).map IxCC.Src.Value.lit) →
        ∀ {kP : Nat} {vP : IxCC.Src.Value},
          IxCC.Src.run { fr.input.program with table } kP rootIn
            ((as.map ZMod.val).map IxCC.Src.Value.lit) = .ok vP →
          IxCC.Recheck.srcInputObs { fr.input.program with table } fr.levels.checked vP =
            some (.nat r.toNat)) ∧
    (∃ target rootC,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      IxCC.Correct.keyOf fr.input.kernel.acc target =
        some (IxCC.Correct.keyMap fr.input.kernel.rd rootC) ∧
      IxCC.Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE r.toNat)) := by
  obtain ⟨_, hacc, _, hrd, _, hcanonRel, hf, _, _, _, _, _, _⟩ := Driver.frontGrounded_spec hFront
  obtain ⟨_, hlow⟩ := Driver.linkTypedWithEnv_general_certified_low hLink
  obtain ⟨hArtValid, _, _, hCertArt, hInlCnt, hMaxExp⟩ := Driver.compileTypedPackageCertified_spec hComp
  have hfuel :
      (bindSlope + 1) * BigNatChainBridge.groupedCircuitDepth modArt rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM modArt rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin := by
    have hclk := checkStaticHfuel55_grouped_sound hStatic55 hrows
    rw [hInlCnt, hMaxExp] at hclk
    exact hclk
  obtain ⟨hSrc, hPull, hSame⟩ :=
    generalCertified_big_accepted_nat.{w} hf hlow hGate hbig modArt physical certified bits
      groupPlan activated valid hlen signed rooted outside hrows checked arguments decoded
      hBindFids hBound hfuel hrom
  exact ⟨hArtValid, hCertArt,
    GroundCompose.groundedFrontWitness_of_checks hacc hrd hcanonRel hf,
    hSrc, hPull, hSame⟩

/-- **Concrete `Ix.Kernel.VSet.{u}` Specialization of `generalCertified_driver_end_to_end_bigNat`**:
eliminates the abstract `Ix.Kernel.SetTheory V` parameter under `Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem generalCertified_driver_end_to_end_bigNat_VSet.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {fOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFront : Driver.frontGrounded bytes equations roots noInlineAddrs limits fOpts = .ok fr)
    {sched : Schedule.CircuitSchedule} {compression : Driver.CompressionOptions}
    {fuelErase deadFieldErase partialEvalTargeted : Bool} {fuelEraseMin : Nat}
    {l : Driver.TypedLinked}
    (hLink : Driver.linkTypedWithEnv (some fr.input.env) fr.levels.src fr.userFir 0 sched
      false false false compression fuelErase fuelEraseMin deadFieldErase false
      partialEvalTargeted true false = .ok l)
    {arity : Nat}
    (hGate : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin false).mandatoryOk = true)
    (hbig : l.loweredRaw?.bind (fun lp => lp.exportIsBigNat[0]?) = some true)
    {kind : CompiledCert.ArtifactKind} {pkgArgs : List Nat}
    {logBlowup : Nat} {autoGroup : Bool} {autoGroupMaxMembers : Nat}
    {groupPlanOpt : Option (List (String × List String))}
    {modArt : Aiur.Optimized.ModulesArtifact l.prepared} {pkg : Driver.Compiled}
    (hComp : Driver.compileTypedPackageCertified l sched kind pkgArgs logBlowup autoGroup
      autoGroupMaxMembers groupPlanOpt = .ok (modArt, pkg))
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared modArt.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified modArt.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} (hlen : as.length = arity)
    {result : Aiur.Value G} {r : BigNatClaim.BigNatResult}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed modArt.circuit.system
      ⟨qualified (entryName 0), wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message modArt.circuit.system
        ⟨qualified (entryName 0), wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindings : List (FunId × String)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues modArt.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode modArt.specialized.program.enums = some result)
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStatic55 :
      checkStaticHfuel55 false fuelEraseMin pkg.inlinedFnCount pkg.maxExpandDepth 0
        bindSlope bindSlack
        (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM modArt rom)) = true)
    (hrom : r.RepresentsRom (BigNatChainBridge.decodedTraceROM modArt rom) result) :
    Aiur.Optimized.ArtifactValid modArt.circuit.inlined.program l.prepared.entries
      modArt.circuit.artifact ∧
    pkg.certifiedArtifact = true ∧
    GroundCompose.GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
    (∃ target rootC,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      IxCC.Correct.keyOf fr.input.kernel.acc target =
        some (IxCC.Correct.keyMap fr.input.kernel.rd rootC) ∧
      GroundCompose.StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE r.toNat)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hArt, hCert, hWit, _, _, target, rootC, hrootHead, hkey, hSame⟩ :=
    generalCertified_driver_end_to_end_bigNat.{u + 1} hFront hLink hGate hbig hComp
      physical certified bits groupPlan activated valid hlen signed rooted outside hrows checked
      arguments decoded hBindFids hBound hStatic55 hrom
  obtain ⟨sm⟩ := GroundCompose.acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hArt, hCert, hWit, target, rootC, hrootHead, hkey, sm,
    fun φ ρ => hSame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- **Full Driver-Level End-to-End Headline for General Certified Builds (Unboxed Field-`Nat`
outputs, `B-4` + `B-5`)**: covers the exact runtime path of `ixcc-aiur` on small-`Nat` closures
such as `natCase.ixe`:
`Driver.frontGrounded` (with `IxCC.Correct.groundCheck`/`groundOkB`) →
`Driver.linkTypedWithEnv` (general certified unfused) →
`(evaluateGeneralCertifiedChecks l fr arity fuelEraseMin false).mandatoryOk = true` →
`Driver.compileTypedPackageCertified` (`ArtifactValid`) →
`checkStaticHfuel55 false ... = true`
into `ArtifactValid`, `pkg.certifiedArtifact = true`, `GroundedFrontWitness`, escape-free source
execution, checked-table `FrontTableRefines`-free pullback, and `IxCC.Correct.SameDenotation` at
`Grounding.litE y.val`. -/
theorem generalCertified_driver_end_to_end_nat.{w}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {fOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFront : Driver.frontGrounded bytes equations roots noInlineAddrs limits fOpts = .ok fr)
    {sched : Schedule.CircuitSchedule} {compression : Driver.CompressionOptions}
    {fuelErase deadFieldErase partialEvalTargeted : Bool} {fuelEraseMin : Nat}
    {l : Driver.TypedLinked}
    (hLink : Driver.linkTypedWithEnv (some fr.input.env) fr.levels.src fr.userFir 0 sched
      false false false compression fuelErase fuelEraseMin deadFieldErase false
      partialEvalTargeted true false = .ok l)
    {arity : Nat}
    (hGate : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin false).mandatoryOk = true)
    {retR : TypedRep.Rep}
    (hnotBig : (l.loweredRaw?.bind (fun lp => lp.exportIsBigNat[0]?)).getD false = false)
    (hret : l.loweredRaw?.bind (fun lp => lp.exportReps[0]?) = some retR)
    (hfn : retR.isFieldNat = true)
    {kind : CompiledCert.ArtifactKind} {pkgArgs : List Nat}
    {logBlowup : Nat} {autoGroup : Bool} {autoGroupMaxMembers : Nat}
    {groupPlanOpt : Option (List (String × List String))}
    {modArt : Aiur.Optimized.ModulesArtifact l.prepared} {pkg : Driver.Compiled}
    (hComp : Driver.compileTypedPackageCertified l sched kind pkgArgs logBlowup autoGroup
      autoGroupMaxMembers groupPlanOpt = .ok (modArt, pkg))
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared modArt.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified modArt.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} (hlen : as.length = arity)
    {y : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed modArt.circuit.system
      ⟨qualified (entryName 0), wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message modArt.circuit.system
        ⟨qualified (entryName 0), wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindings : List (FunId × String)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues modArt.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode modArt.specialized.program.enums = some (.field y))
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStatic55 :
      checkStaticHfuel55 false fuelEraseMin pkg.inlinedFnCount pkg.maxExpandDepth 0
        bindSlope bindSlack
        (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM modArt rom)) = true) :
    Aiur.Optimized.ArtifactValid modArt.circuit.inlined.program l.prepared.entries
      modArt.circuit.artifact ∧
    pkg.certifiedArtifact = true ∧
    GroundCompose.GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
    (∃ kSrc vSrc,
      IxCC.Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
        (0, as.map ZMod.val) kSrc = .ok vSrc ∧
      IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) vSrc = some (.nat y.val)) ∧
    (∃ table,
      IxCC.Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
      ∀ {addr : Ixon.Address} {rootIn : IxCC.Src.CId},
        fr.input.program.roots[0]? = some (addr, rootIn) →
        IxCC.Recheck.InstalledNotStuck fr.cfg fr.input.program fr.cert rootIn
          ((as.map ZMod.val).map IxCC.Src.Value.lit) →
        ∀ {kP : Nat} {vP : IxCC.Src.Value},
          IxCC.Src.run { fr.input.program with table } kP rootIn
            ((as.map ZMod.val).map IxCC.Src.Value.lit) = .ok vP →
          IxCC.Recheck.srcInputObs { fr.input.program with table } fr.levels.checked vP =
            some (.nat y.val)) ∧
    (∃ target rootC,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      IxCC.Correct.keyOf fr.input.kernel.acc target =
        some (IxCC.Correct.keyMap fr.input.kernel.rd rootC) ∧
      IxCC.Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE y.val)) := by
  obtain ⟨_, hacc, _, hrd, _, hcanonRel, hf, _, _, _, _, _, _⟩ := Driver.frontGrounded_spec hFront
  obtain ⟨_, hlow⟩ := Driver.linkTypedWithEnv_general_certified_low hLink
  obtain ⟨hArtValid, _, _, hCertArt, hInlCnt, hMaxExp⟩ := Driver.compileTypedPackageCertified_spec hComp
  have hfuel :
      (bindSlope + 1) * BigNatChainBridge.groupedCircuitDepth modArt rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM modArt rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin := by
    have hclk := checkStaticHfuel55_grouped_sound hStatic55 hrows
    rw [hInlCnt, hMaxExp] at hclk
    exact hclk
  obtain ⟨hSrc, hPull, hSame⟩ :=
    generalCertified_field_accepted_nat.{w} hf hlow hGate hnotBig hret hfn modArt physical
      certified bits groupPlan activated valid hlen signed rooted outside hrows checked arguments
      decoded hBindFids hBound hfuel
  exact ⟨hArtValid, hCertArt,
    GroundCompose.groundedFrontWitness_of_checks hacc hrd hcanonRel hf,
    hSrc, hPull, hSame⟩

/-- **Concrete `Ix.Kernel.VSet.{u}` Specialization of `generalCertified_driver_end_to_end_nat`**:
eliminates the abstract `Ix.Kernel.SetTheory V` parameter under `Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem generalCertified_driver_end_to_end_nat_VSet.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {fOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFront : Driver.frontGrounded bytes equations roots noInlineAddrs limits fOpts = .ok fr)
    {sched : Schedule.CircuitSchedule} {compression : Driver.CompressionOptions}
    {fuelErase deadFieldErase partialEvalTargeted : Bool} {fuelEraseMin : Nat}
    {l : Driver.TypedLinked}
    (hLink : Driver.linkTypedWithEnv (some fr.input.env) fr.levels.src fr.userFir 0 sched
      false false false compression fuelErase fuelEraseMin deadFieldErase false
      partialEvalTargeted true false = .ok l)
    {arity : Nat}
    (hGate : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin false).mandatoryOk = true)
    {retR : TypedRep.Rep}
    (hnotBig : (l.loweredRaw?.bind (fun lp => lp.exportIsBigNat[0]?)).getD false = false)
    (hret : l.loweredRaw?.bind (fun lp => lp.exportReps[0]?) = some retR)
    (hfn : retR.isFieldNat = true)
    {kind : CompiledCert.ArtifactKind} {pkgArgs : List Nat}
    {logBlowup : Nat} {autoGroup : Bool} {autoGroupMaxMembers : Nat}
    {groupPlanOpt : Option (List (String × List String))}
    {modArt : Aiur.Optimized.ModulesArtifact l.prepared} {pkg : Driver.Compiled}
    (hComp : Driver.compileTypedPackageCertified l sched kind pkgArgs logBlowup autoGroup
      autoGroupMaxMembers groupPlanOpt = .ok (modArt, pkg))
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared modArt.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified modArt.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} (hlen : as.length = arity)
    {y : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed modArt.circuit.system
      ⟨qualified (entryName 0), wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message modArt.circuit.system
        ⟨qualified (entryName 0), wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindings : List (FunId × String)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues modArt.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode modArt.specialized.program.enums = some (.field y))
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStatic55 :
      checkStaticHfuel55 false fuelEraseMin pkg.inlinedFnCount pkg.maxExpandDepth 0
        bindSlope bindSlack
        (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM modArt rom)) = true) :
    Aiur.Optimized.ArtifactValid modArt.circuit.inlined.program l.prepared.entries
      modArt.circuit.artifact ∧
    pkg.certifiedArtifact = true ∧
    GroundCompose.GroundedFrontWitness.{u + 1} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
    (∃ target rootC,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      IxCC.Correct.keyOf fr.input.kernel.acc target =
        some (IxCC.Correct.keyMap fr.input.kernel.rd rootC) ∧
      GroundCompose.StrongModelDenotesEqVSet hΩ fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE y.val)) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hArt, hCert, hWit, _, _, target, rootC, hrootHead, hkey, hSame⟩ :=
    generalCertified_driver_end_to_end_nat.{u + 1} hFront hLink hGate hnotBig hret hfn hComp
      physical certified bits groupPlan activated valid hlen signed rooted outside hrows checked
      arguments decoded hBindFids hBound hStatic55
  obtain ⟨sm⟩ := GroundCompose.acceptedEnv_strongModel Ix.Kernel.VSet.{u} fr.input.kernel.acc
  exact ⟨hArt, hCert, hWit, target, rootC, hrootHead, hkey, sm,
    fun φ ρ => hSame Ix.Kernel.VSet.{u} sm.model φ ρ⟩

/-- **Auto-Hint (`Driver.frontAutoGrounded`) Driver-Level End-to-End Headline (`B-4` + `B-5`)**:
same byte-to-package soundness chain as `generalCertified_driver_end_to_end_nat` when `--equations`
is omitted and `ixcc-aiur` discovers grounded hints automatically via `Driver.frontAutoGrounded`. -/
theorem generalCertified_driver_end_to_end_auto_nat.{w}
    {bytes : ByteArray} {roots : List String}
    {limits : Ix.Kernel.Admission.Limits} {noInlineAddrs : List Ixon.Address}
    {fOpts : Driver.FrontOptions} {fr : Driver.Front}
    (hFront : Driver.frontAutoGrounded bytes roots limits noInlineAddrs fOpts = .ok fr)
    {sched : Schedule.CircuitSchedule} {compression : Driver.CompressionOptions}
    {fuelErase deadFieldErase partialEvalTargeted : Bool} {fuelEraseMin : Nat}
    {l : Driver.TypedLinked}
    (hLink : Driver.linkTypedWithEnv (some fr.input.env) fr.levels.src fr.userFir 0 sched
      false false false compression fuelErase fuelEraseMin deadFieldErase false
      partialEvalTargeted true false = .ok l)
    {arity : Nat}
    (hGate : (evaluateGeneralCertifiedChecks l fr arity fuelEraseMin false).mandatoryOk = true)
    {retR : TypedRep.Rep}
    (hnotBig : (l.loweredRaw?.bind (fun lp => lp.exportIsBigNat[0]?)).getD false = false)
    (hret : l.loweredRaw?.bind (fun lp => lp.exportReps[0]?) = some retR)
    (hfn : retR.isFieldNat = true)
    {kind : CompiledCert.ArtifactKind} {pkgArgs : List Nat}
    {logBlowup : Nat} {autoGroup : Bool} {autoGroupMaxMembers : Nat}
    {groupPlanOpt : Option (List (String × List String))}
    {modArt : Aiur.Optimized.ModulesArtifact l.prepared} {pkg : Driver.Compiled}
    (hComp : Driver.compileTypedPackageCertified l sched kind pkgArgs logBlowup autoGroup
      autoGroupMaxMembers groupPlanOpt = .ok (modArt, pkg))
    {id : String → Except String Nat}
    (physical : Aiur.Optimized.Physical.Prepared modArt.circuit.artifact)
    {dcfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified modArt.circuit physical dcfg)
    (bits : dcfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system dcfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {as : List G} (hlen : as.length = arity)
    {y : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed modArt.circuit.system
      ⟨qualified (entryName 0), wires, output⟩)
    {root : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase dcfg root =
      Aiur.Circuit.Erasure.message modArt.circuit.system
        ⟨qualified (entryName 0), wires, output⟩)
    (outside : root.channel ∉ dcfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindings : List (FunId × String)} {bindSlope bindSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues modArt.specialized.program.enums wires
      (Aiur.entryValues (as.map Value.field)))
    (decoded : output.decode modArt.specialized.program.enums = some (.field y))
    (hBindFids : bindings.map Prod.fst = l.boundFunIds)
    (hBound : l.bigNatPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigNatChainBridge.BigBoundSoundRelative l.firWork l.lowered.cert l.bigNatPlan
        l.prepared.environment.source.world g chip bindSlope bindSlack)
    (hStatic55 :
      checkStaticHfuel55 false fuelEraseMin pkg.inlinedFnCount pkg.maxExpandDepth 0
        bindSlope bindSlack
        (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan)
        (BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM modArt rom)) = true) :
    Aiur.Optimized.ArtifactValid modArt.circuit.inlined.program l.prepared.entries
      modArt.circuit.artifact ∧
    pkg.certifiedArtifact = true ∧
    GroundCompose.GroundedFrontWitness.{w} fr.input.env limits fr.cfg fr.input fr.cert fr.levels ∧
    (∃ kSrc vSrc,
      IxCC.Sem.Lang.run (⟨fr.levels.src, fr.levels.checked⟩ : IxCC.Lam.Erase.Proof.CheckedProgram)
        (0, as.map ZMod.val) kSrc = .ok vSrc ∧
      IxCC.Sem.Lang.obs (S := IxCC.Lam.Erase.Proof.CheckedProgram) vSrc = some (.nat y.val)) ∧
    (∃ table,
      IxCC.Src.Table.ofCert fr.cfg.table fr.input.program fr.cert.table = .ok table ∧
      ∀ {addr : Ixon.Address} {rootIn : IxCC.Src.CId},
        fr.input.program.roots[0]? = some (addr, rootIn) →
        IxCC.Recheck.InstalledNotStuck fr.cfg fr.input.program fr.cert rootIn
          ((as.map ZMod.val).map IxCC.Src.Value.lit) →
        ∀ {kP : Nat} {vP : IxCC.Src.Value},
          IxCC.Src.run { fr.input.program with table } kP rootIn
            ((as.map ZMod.val).map IxCC.Src.Value.lit) = .ok vP →
          IxCC.Recheck.srcInputObs { fr.input.program with table } fr.levels.checked vP =
            some (.nat y.val)) ∧
    (∃ target rootC,
      fr.levels.src.roots.head? = some (target, rootC) ∧
      IxCC.Correct.keyOf fr.input.kernel.acc target =
        some (IxCC.Correct.keyMap fr.input.kernel.rd rootC) ∧
      IxCC.Correct.SameDenotation.{w} fr.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN (.const (IxCC.Correct.keyMap fr.input.kernel.rd rootC) [])
          ((as.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE y.val)) := by
  obtain ⟨_, hacc, _, hrd, _, hcanonRel, hf, _, _, _, _, _, _⟩ := Driver.frontAutoGrounded_spec hFront
  obtain ⟨_, hlow⟩ := Driver.linkTypedWithEnv_general_certified_low hLink
  obtain ⟨hArtValid, _, _, hCertArt, hInlCnt, hMaxExp⟩ := Driver.compileTypedPackageCertified_spec hComp
  have hfuel :
      (bindSlope + 1) * BigNatChainBridge.groupedCircuitDepth modArt rows.length +
        Nat.max bindSlack
          (activePtrEqSlope l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan *
              BigNatChainBridge.romValDepthBound (BigNatChainBridge.decodedTraceROM modArt rom) +
            activePtrEqSlack l.firWork l.lowered.cert l.resolvedSched l.bigNatPlan) ≤
        fuelEraseMin := by
    have hclk := checkStaticHfuel55_grouped_sound hStatic55 hrows
    rw [hInlCnt, hMaxExp] at hclk
    exact hclk
  obtain ⟨hSrc, hPull, hSame⟩ :=
    generalCertified_field_accepted_nat.{w} hf hlow hGate hnotBig hret hfn modArt physical
      certified bits groupPlan activated valid hlen signed rooted outside hrows checked arguments
      decoded hBindFids hBound hfuel
  exact ⟨hArtValid, hCertArt,
    GroundCompose.groundedFrontWitness_of_checks hacc hrd hcanonRel hf,
    hSrc, hPull, hSame⟩

end GeneralDriverHeadline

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

/-- info: 'IxCC.AiurBackend.CertifiedBuild.groupedClockBoundVal_le_of_le_maxRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms groupedClockBoundVal_le_of_le_maxRows

/-- info: 'IxCC.AiurBackend.CertifiedBuild.inlineFuseClockBoundVal_le_of_le_maxRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms inlineFuseClockBoundVal_le_of_le_maxRows

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55_grouped_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuel55_grouped_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55_inlineFuse_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkStaticHfuel55_inlineFuse_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertifiedChecks_implies_hyps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertifiedChecks_implies_hyps

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertified_big_source_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_source_sound

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertified_big_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_big_accepted_nat

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertified_field_accepted_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_field_accepted_nat

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertified_driver_end_to_end_bigNat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_driver_end_to_end_bigNat

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertified_driver_end_to_end_bigNat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_driver_end_to_end_bigNat_VSet

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertified_driver_end_to_end_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_driver_end_to_end_nat

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertified_driver_end_to_end_nat_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_driver_end_to_end_nat_VSet

/-- info: 'IxCC.AiurBackend.CertifiedBuild.generalCertified_driver_end_to_end_auto_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generalCertified_driver_end_to_end_auto_nat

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

/-- info: 'IxCC.AiurBackend.Driver.linkTypedWithEnv_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Driver.linkTypedWithEnv_firChain

/-- info: 'IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_firChain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Driver.linkTypedWithEnv_certified_firChain

/-- info: 'IxCC.AiurBackend.Driver.linkTypedWithEnv_general_certified_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Driver.linkTypedWithEnv_general_certified_low

/-- info: 'IxCC.AiurBackend.Driver.compileTypedPackageCertified_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Driver.compileTypedPackageCertified_spec

end IxCC.AiurBackend.CertifiedBuild
