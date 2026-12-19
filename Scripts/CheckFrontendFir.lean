import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxonSchedule
import IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsCheck

/-! Gate for the frontend certification bridge (`IxCCAiur.Frontend.CompiledDriverBridge`).

Links one frontend root exactly as `ixcc-aiur --certified-build --params-entry --dict-spec
--root NAME --expected-root-address ADDR --certified-bindings-allowlist FILE` links it and
evaluates, on that linked program, the run-evaluable hypotheses of
`certifiedFrontendLinkedBelow_of_driverCertified`: `hFrontDrv`, `hLinkDrv`, `hGate` (in both
theorem form and driver form), `hBind`, `hPtrEq`, and whether the bound hook is needed
(`bigNatPlan.isEmpty`). -/

open IxCC IxCC.AiurBackend

def main (args : List String) : IO UInt32 := do
  let (path, allowlistPath, rootName, rootAddrHex) ← match args with
    | [path, allowlistPath, rootName, rootAddrHex] =>
      pure (path, allowlistPath, rootName, rootAddrHex)
    | [path, _eqPath, allowlistPath, rootName, rootAddrHex] =>
      pure (path, allowlistPath, rootName, rootAddrHex)
    | _ =>
      throw <| IO.userError "expected closure, bindings allowlist, root name, root address"
  let bytes ← IO.FS.readBinFile path
  let some (sched, _) ← IO.ofExcept (IxonSchedule.fromIxeBytesFast bytes)
    | throw <| IO.userError "missing embedded schedule"
  let ci := Driver.certifiedFrontInputs (some sched) { dictSpecFirst := true }
  -- `hFrontDrv`.
  let front ← IO.ofExcept (Driver.frontAutoCertified bytes [rootName]
    ci.limits ci.noInlineAddrs ci.frontOpts)
  IO.println s!"front: {front.levels.fir.funList.length} FIR functions"
  let mut results : Array (String × Bool) := #[]
  results := results.push ("front: no temporary roots (userFir = levels.fir)",
    front.origRootCount.isNone)
  let alText ← IO.FS.readFile allowlistPath
  let allowlist ← IO.ofExcept (CertifiedBuild.parseCertifiedBindingsAllowlistStrict alText)
  results := results.push ("allowlist: schedule bindings authenticated",
    CertifiedBindings23.checkScheduleBindingsAllowlist ci.sched allowlist)
  results := results.push ("allowlist: validated against the front",
    (CertifiedBuild.validateAllowlistAgainstFront allowlist front.input.env front.levels.src
      front.userFir).toBool)
  -- `hLinkDrv`: unfused, no constant folding, no stream elimination, no profile.
  let fuelMin := FuelErase.minFuel55Bound
  let linked ← IO.ofExcept (Driver.linkTypedWithEnv (some front.input.env) front.levels.src
    front.levels.fir 0 ci.sched (inlineFuse := false) (partialEval := false) (fieldLower := false)
    (compression := {linkBlake3 := true, witnessIO := true, entryName := some "IxVM::verify_claim"})
    (fuelErase := true) (fuelEraseMin := fuelMin) (deadFieldErase := true) (constFold := false)
    (partialEvalTargeted := false) (certifiedLink := true) (paramsEntry := true)
    (streamElim := false) (profileRows := {}))
  IO.println s!"linked: {linked.lowered.program.functions.length} lowered functions, \
    entry {linked.entry}, bound functions {linked.boundFunIds.length}, \
    dead join points erased {linked.deadJpsErased}, big-nat plan empty {linked.bigNatPlan.isEmpty}"
  let rootAddr ← IO.ofExcept (CertifiedBuild.parseHexDigest64 "root address" rootAddrHex)
  -- `hGate`, in the theorem's form, then as the driver evaluates it.
  let gate (deadJp fuse : Bool) (addr? : Option Ixon.Address) : Bool :=
    (CertifiedBuild.evaluateCertifiedCutoverChecks linked fuelMin false 0 (some front)
      (some allowlist) rootName false deadJp fuse false addr?).mandatoryOk
  results := results.push ("hGate: mandatoryOk (theorem form, at the root address)",
    gate false false (some rootAddr))
  results := results.push ("mandatoryOk (driver form, at the root address)",
    gate true true (some rootAddr))
  -- Control: the default-address form must be false for any non-IxVM root.
  results := results.push ("control: mandatoryOk at the default address is false",
    !gate false false none)
  results := results.push ("the structure has no DeadJpErase step: 0 join points erased",
    linked.deadJpsErased == 0)
  -- `hBind` holds at the front's own root and constructor ids when both exist.
  let bindOk :=
    match front.levels.src.roots[0]?,
        CertifiedBuild.FrontPureVerifyCIds.ofEnvSrc? front.input.env front.levels.src with
    | some _, some _ => true
    | _, _ => false
  results := results.push ("hBind: the front has a root and the VerifyParams constructor ids", bindOk)
  -- `hPtrEq`.
  let fir := StructuredEntry.functionsOnly linked.firWork
  results := results.push ("hPtrEq: checkActivePtrEqCtorBounded",
    CertifiedBuild.checkActivePtrEqCtorBounded fir linked.lowered.cert linked.resolvedSched
      linked.bigNatPlan)
  -- `hBound`: live polymorphic R6 discovery + check on unfused `linked`.
  let cands := FrontendBindings.discoverFrontendBindings linked
  IO.println s!"bindings: linked={linked.linkedBindings.map (fun b => s!"{b.1}={b.2.1}")} discovered={cands.length}"
  let boundOk := FrontendBindings.checkFrontendLinked linked
  if !boundOk then
    let cert := linked.lowered.cert
    let plan := linked.bigNatPlan
    let s := linked.prepared.environment.source
    for cand in cands do
      match cand with
      | .hashWords c =>
        let dIn := StreamHashWords.byteDesc c.cand
        let toStreamNm := WitnessIO.dataByteListToStreamName dIn
        IO.println s!"  diag hashWords f{c.fid}: allDistinct={Lower.allDistinct (fir.ctors.map (·.key))} notPtr={!TypedRep.dataIsPtr fir cert (TypedRep.scanFeatures fir) c.cand.dOut} noColon={!Lower.hasDoubleColon toStreamNm.toList} b3w={Blake3Spec.checkBlake3World s} io={WitnessIO.checkIxvmIOFunctions s} in={StreamHashWords.checkInput fir cert c.cand} out={StreamHashWords.checkOutput fir cert c.cand} slots={StreamHashWords.checkSlots fir cert plan c.fid c.cand.dByte c.cand.dOut} impl={StreamHashWords.checkImplementation fir c.fid c.cand.layout c.cand.round} toStream={FrontendBindings.checkSourceFn s (Lower.qualified toStreamNm) ["xs"] (Lower.qualifyExprF Driver.F (WitnessIO.dataByteListToStreamBody dIn))} fn={FrontendBindings.checkSourceFn s (Lower.qualified (Lower.funName c.fid)) [c.argNm] (FrontendBindings.hashWordsBody Driver.F c)}"
      | .digestWordsEq c =>
        match fir.fun? c.fid with
        | none => IO.println s!"  diag digestWordsEq f{c.fid}: missing in fir"
        | some fd =>
          let expBody := FrontendBindings.digestWordsEqBody Driver.F fir cert c
          let srcOk := FrontendBindings.checkSourceFn s (Lower.qualified (Lower.funName c.fid))
            [c.aNm, c.bNm] expBody
          IO.println s!"  diag digestWordsEq f{c.fid}: bpw={BytesPrimSpec.checkBytesPrimWorld s} boolPins={StreamHashWords.checkBoolPins fir c.cFalse c.cTrue} dIn={FrontendBindings.checkDigestIn fir cert c.dIn c.cIn c.idxIn c.bound} boolOut={FrontendBindings.checkBoolOut fir cert c.cFalse c.cTrue c.boolOut} bridge={StreamBindings.checkBigSlotBridge fir cert plan [c.dIn] c.fid} params={BoundLink.funParamReps fir cert c.fid fd == [.data c.dIn, .data c.dIn]} ret={BoundLink.funRetRep fir cert c.fid == c.boolOut.rep} pnames={fd.params.map Prod.fst == [0, 1]} body={FrontendBindings.checkDigestWordsEqBody c fd.body} srcFn={srcOk}"
          if !srcOk then
            let bDesc := match c.boolOut with
              | .field b => s!"field({b})"
              | .ofEnum ind idxF idxT => s!"ofEnum(ind={ind}, idxFalse={idxF}, idxTrue={idxT}, enum={reprStr (cert.enum? ind)})"
            IO.println s!"    boolOut={bDesc} dataIsPtr={TypedRep.dataIsPtr fir cert (TypedRep.scanFeatures fir) c.dIn}"
            match s.program.findFunction? (Lower.qualified (Lower.funName c.fid)) with
            | none => IO.println "    actualFn: NONE"
            | some srcFnDecl =>
              IO.println s!"    actualParams={srcFnDecl.params.map Prod.fst} typeParams={srcFnDecl.typeParams.length}"
              IO.println s!"    actualBody={reprStr srcFnDecl.body}"
              IO.println s!"    expectBody={reprStr expBody}"
  results := results.push ("hBound: FrontendBindings.checkFrontendLinked", boundOk)
  let mut allOk := true
  for (name, ok) in results do
    IO.println s!"{name}: {ok}"
    allOk := allOk && ok
  unless allOk do
    IO.eprintln "frontend gate: a run-evaluable hypothesis of the bridge fails on this link"
    return 1
  IO.println s!"frontend gate: all {results.size} checks hold for {rootName}"
  return 0
