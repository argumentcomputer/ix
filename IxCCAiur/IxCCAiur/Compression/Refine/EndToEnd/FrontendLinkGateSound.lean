import IxCCAiur.Compression.Refine.EndToEnd.FrontendDriverBridge
import IxCCAiur.Compression.Refine.EndToEnd.FrontendLinkGate
import IxCCAiur.Compression.Refine.EndToEnd.FrontendBindingsSound
import CryptixProofs.CertiFRI.P3.WireRoundTrip

/-! # The frontend per-chip link gate's verdict gives the per-chip headlines

`IxCC.AiurBackend.FrontendLinkGate.ok` is the runnable Boolean verdict evaluated on an unfused
per-chip frontend build (`verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, or
`verifyElabIxonLitePure`). This module proves that `ok = true` discharges every Boolean hypothesis
of the per-chip `IxCCAiur.Frontend.CompiledDriverBridge` headlines (and the 124-bit
`verifyElabIxonLitePure` per-chip headline):

- `hyps_of_ok`: `ok = true` unpacks `hsys`, `fr.origRootCount.isNone = true`, `hGate`,
  `l.deadJpsErased = 0`, `hPtrEq`, `activePtrEqSlope = cfg.ptrSlope`,
  `activePtrEqSlack = cfg.ptrSlack`, `hdec`, `hkey`, `hbase`, `hplain`, `hfixed`, `hroot`,
  `checkCompiledIxVMPackageBytesPerChip`, `hpin`, `hT`, `hDepthCap` (`groupedCallDepth ≤ natLimit`),
  `hHfuel` (`checkStaticHfuelParametric`), and `(hbl, hqn, hqpow)`;
- `frontend_link_gate_single_run`: generic per-chip single-run soundness from `ok = true`;
- `frontend_link_gate_parse_single_run`, `frontend_link_gate_elab_single_run`,
  `frontend_link_gate_elab_stx_single_run`, `frontend_link_gate_elab_ixon_lite_single_run`:
  per-chip single-run headlines for all four frontend circuits;
- `frontend_link_gate_elab_ixon_lite_bits_124`: 124-bit concrete-security per-chip corollary for
  `verifyElabIxonLitePure`.

## Remaining hypotheses

Besides `hOk` and the run equations (`hFront`, `hLink`, `hb`, `hex`, `hk`), each headline takes
only `hBind` and `hRunTrans` — the translator binding check and whole-closure translation proof,
discharged directly by `IxccAll.frontend_root_runTrans_instantiated`. The intrinsic-binding clock
bound `hBound` (`BigBoundHookBelow ... natLimit`) is discharged automatically from `hOk` via
`FrontendBindings.checkFrontendLinked_sound` / `checkFrontendLinked_sound_tight`.

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace Refine.EndToEnd.FrontendLinkGateSound

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks checkActivePtrEqCtorBounded
   activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric
   bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded)
open IxCC.AiurBackend.BigNatWholeProof (bigCoreProgram_checked)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver (Front TypedLinked frontAutoCertified linkTypedWithEnv)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.Frontend
open IxCCAiur.Frontend.Semantics
open IxCCAiur.Frontend.CompiledEndToEnd
open IxCCAiur.Frontend.CompiledDriverBridge

/-! ## Section 1: A list of checks as a conjunction -/

/-- The checks of a list, as a conjunction of `= true` facts. -/
def AllTrue : List (String × Bool) → Prop
  | [] => True
  | (_, b) :: cs => b = true ∧ AllTrue cs

theorem allTrue_of_allHold {cs : List (String × Bool)}
    (h : IxCC.AiurBackend.FrontendLinkGate.allHold cs = true) : AllTrue cs := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨_, b⟩ := c
    unfold IxCC.AiurBackend.FrontendLinkGate.allHold at h ih
    rw [List.all_cons, Bool.and_eq_true] at h
    show b = true ∧ AllTrue cs
    exact ⟨h.1, ih h.2⟩

/-! ## Section 2: `hdec` from the gate's round-trip check -/

private theorem wireOk_of_pinnedKeyOk {k : Key} (hk : Pinned.keyOk k = true) :
    k.wireOk = true := by
  unfold Pinned.keyOk at hk
  simp only [Bool.and_eq_true] at hk
  exact hk.1.2

/-- **`hdec` from the gate's check.** If a key passes the wire-width check and `encodeKey k`
decodes at all, it decodes back to `k`. -/
theorem decodeKey_encodeKey_of_roundTrip {k : Key} (hw : k.wireOk = true)
    (h : (match decodeKey (encodeKey k) with
      | some k' => (encodeKey k').data == (encodeKey k).data
      | none => false) = true) :
    decodeKey (encodeKey k) = some k := by
  have hdk : decodeKey (encodeKey k) = if k.check then some k else none := by
    simp only [decodeKey, encodeKey, run_mk (key_inverts k (Key.wireOk_spec hw) [])]
  rw [hdk] at h ⊢
  revert h
  cases k.check with
  | true => intro _; rfl
  | false => intro h; exact absurd (show false = true from h) Bool.false_ne_true

/-! ## Section 3: The verdict gives every Boolean hypothesis of the per-chip headlines -/

/-- **The frontend gate's verdict gives every Boolean hypothesis of the per-chip headlines**,
at `rootIdx = 0`, `entryIdx = 0`, `maxDepth = IxCC.AiurBackend.Lower.natLimit`,
`vkBytes = encodeKey key`, and the package, source, and digest bytes of `pins`. -/
theorem hyps_of_ok
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.FrontendLinkGate.Pins}
    (hOk : IxCC.AiurBackend.FrontendLinkGate.ok cfg fr l pc ex key pins = true) :
    ∃ sys : System Goldilocks Digest,
      key.toPinnedSystem = some sys ∧
      fr.origRootCount.isNone = true ∧
      (evaluateCertifiedCutoverChecks l cfg.fuelEraseMin false 0 (some fr) pins.allowlist?
        cfg.rootName false false false false (some cfg.rootAddr)).mandatoryOk = true ∧
      l.deadJpsErased = 0 ∧
      checkActivePtrEqCtorBounded (functionsOnly l.firWork) l.lowered.cert l.resolvedSched
        l.bigNatPlan = true ∧
      activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched
        l.bigNatPlan = cfg.ptrSlope ∧
      activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched
        l.bigNatPlan = cfg.ptrSlack ∧
      decodeKey (encodeKey key) = some key ∧
      Pinned.keyOk key = true ∧
      Pinned.keyedBaseOk key = true ∧
      Pinned.keyedPlainOk key = true ∧
      Pinned.noFixedOk key = false ∧
      rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) 0 = true ∧
      checkCompiledIxVMPackageBytesPerChip pc ex pins.packageBytes = true ∧
      checkCompiledIxVMKeyPinPerChip pc ex pins.packageBytes (encodeKey key)
        (IxCC.AiurBackend.FrontendLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest = true ∧
      fixedTraceOk sys
        (FixedTables.fixedTrace sys
          (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true ∧
      groupedCallDepth cfg.rowCap
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth ≤ IxCC.AiurBackend.Lower.natLimit ∧
      checkStaticHfuelParametric false cfg.rowCap cfg.fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        cfg.bindSlope cfg.bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          cfg.rowCap)
        0 = true ∧
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
        (some (cfg.bindSlope, cfg.bindSlack)) IxCC.AiurBackend.Lower.natLimit ∧
      key.params.logBlowup = 2 ∧ 128 ≤ key.params.numQueries ∧
      key.params.queryPowBits = 20 := by
  obtain ⟨hNoTmp, hGate, hDeadJp, hPtrEq, hSlope, hSlack, hsysB, hdecB, hkey, hbase, hplain,
    hfixedB, hroot, hPkgBytes, hpin, hTB, hDepthCapB, hHfuel, hBoundChk, hSlopeSlackB,
    hParams, _⟩ := allTrue_of_allHold hOk
  obtain ⟨sys, hsys⟩ := Option.isSome_iff_exists.mp hsysB
  have hdec : decodeKey (encodeKey key) = some key :=
    decodeKey_encodeKey_of_roundTrip (wireOk_of_pinnedKeyOk hkey) hdecB
  have hfixed : Pinned.noFixedOk key = false := by
    revert hfixedB
    cases Pinned.noFixedOk key with
    | false => intro _; rfl
    | true => intro h; exact absurd (show false = true from h) Bool.false_ne_true
  have hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true := by
    rw [hsys] at hTB
    exact (FixedTables.fixedTraceOkExec_eq sys _).symm.trans hTB
  have hDepthCap0 := of_decide_eq_true hDepthCapB
  have hDepthCap :
      groupedCallDepth cfg.rowCap
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth ≤ IxCC.AiurBackend.Lower.natLimit :=
    hDepthCap0
  have hBound :
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
        (some (cfg.bindSlope, cfg.bindSlack)) IxCC.AiurBackend.Lower.natLimit := by
    rcases of_decide_eq_true hSlopeSlackB with ⟨hs, ht⟩ | ht
    · exact IxCC.AiurBackend.FrontendBindings.checkFrontendLinked_sound hBoundChk hs ht (Nat.le_refl _)
    · exact IxCC.AiurBackend.FrontendBindings.checkFrontendLinked_sound_tight hBoundChk ht (Nat.le_refl _)
  rw [Bool.and_eq_true, Bool.and_eq_true] at hParams
  obtain ⟨⟨hbl, hqn⟩, hqpow⟩ := hParams
  exact ⟨sys, hsys, hNoTmp, hGate, eq_of_beq hDeadJp, hPtrEq, eq_of_beq hSlope, eq_of_beq hSlack,
    hdec, hkey, hbase, hplain, hfixed, hroot, hPkgBytes, hpin, hT, hDepthCap, hHfuel, hBound,
    eq_of_beq hbl, of_decide_eq_true hqn, eq_of_beq hqpow⟩

/-! ## Section 4: Per-chip single-run headlines from the gate's verdict -/

/-- **Generic per-chip single-run frontend soundness from the gate's verdict:**
composes `FrontendLinkGate.ok = true` with `FrontendDriverBridge`'s per-chip driver headline for
any 17-argument frontend verifier `verFn` and semantic conclusion `Concl`. -/
theorem frontend_link_gate_single_run
    {verFn : PureFrontendFn} {Concl : Digest16 → Prop}
    (hSem : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d16 : Digest16),
      let d := addr64OfDigest16 d16
      ParamsByteListOk p →
      verFn p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 →
      Concl d16)
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config}
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.FrontendLinkGate.front cfg bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.FrontendLinkGate.link cfg ci fr = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.FrontendLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups cfg.pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.FrontendLinkGate.ok cfg fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
      FrontendSingleRunBoundPerChip cfg.rowCap Concl pc ex 0 key sys
        pins.packageBytes (encodeKey key)
        (IxCC.AiurBackend.FrontendLinkGate.sourceBytes pc ex)
        pins.pkgDigest pins.vkDigest := by
  obtain ⟨sys, hsys, _hNoTmp, hGate, _hDeadJp, hPtrEq, _hSlope, _hSlack, hdec, hkey, hbase, hplain,
    hfixed, hroot, _hPkgBytes, hpin, hT, hDepthCap, hHfuel, hBound, hbl, hqn, hqpow⟩ := hyps_of_ok hOk
  have hFrontDrv : frontAutoCertified bytes [cfg.rootName]
      ci.limits ci.noInlineAddrs ci.frontOpts = .ok fr := hFront
  have hLinkDrv : linkTypedWithEnv (some fr.input.env) fr.levels.src fr.levels.fir 0 ci.sched
      false false false IxCC.AiurBackend.FrontendLinkGate.compression true cfg.fuelEraseMin
      true false false true true false cfg.profileRows = .ok l := hLink
  let c := certifiedFrontendLinkedBelow_of_driverAutoCertified verFn
    hFrontDrv hLinkDrv hGate hBind hRunTrans (fun _ => hBound)
  have hProg := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
    c pc.cert hPtrEq hDepthCap hHfuel
  exact ⟨sys, hsys,
    compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip hSem hProg
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **`verifyParsePure` per-chip single-run headline from the frontend gate's verdict.** -/
theorem frontend_link_gate_parse_single_run
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config}
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.FrontendLinkGate.front cfg bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.FrontendLinkGate.link cfg ci fr = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyParsePure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.FrontendLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups cfg.pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.FrontendLinkGate.ok cfg fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
      FrontendSingleRunBoundPerChip cfg.rowCap CompiledParseConclusion pc ex 0 key sys
        pins.packageBytes (encodeKey key)
        (IxCC.AiurBackend.FrontendLinkGate.sourceBytes pc ex)
        pins.pkgDigest pins.vkDigest :=
  frontend_link_gate_single_run (Concl := CompiledParseConclusion)
    (fun p _ hOkP hv => ⟨p, hOkP, hv, verifyParsePure_sound hv⟩)
    hFront hLink hBind hRunTrans hb hex hk hOk s₀

/-- **`verifyElabPure` per-chip single-run headline from the frontend gate's verdict.** -/
theorem frontend_link_gate_elab_single_run
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config}
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.FrontendLinkGate.front cfg bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.FrontendLinkGate.link cfg ci fr = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabPure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.FrontendLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups cfg.pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.FrontendLinkGate.ok cfg fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
      FrontendSingleRunBoundPerChip cfg.rowCap CompiledElabConclusion pc ex 0 key sys
        pins.packageBytes (encodeKey key)
        (IxCC.AiurBackend.FrontendLinkGate.sourceBytes pc ex)
        pins.pkgDigest pins.vkDigest :=
  frontend_link_gate_single_run (Concl := CompiledElabConclusion)
    (fun p _ hOkP hv => ⟨p, hOkP, hv, verifyElabPure_sound hv⟩)
    hFront hLink hBind hRunTrans hb hex hk hOk s₀

/-- **`verifyElabStxPure` per-chip single-run headline from the frontend gate's verdict.** -/
theorem frontend_link_gate_elab_stx_single_run
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config}
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.FrontendLinkGate.front cfg bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.FrontendLinkGate.link cfg ci fr = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabStxPure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.FrontendLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups cfg.pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.FrontendLinkGate.ok cfg fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
      FrontendSingleRunBoundPerChip cfg.rowCap CompiledElabStxConclusion pc ex 0 key sys
        pins.packageBytes (encodeKey key)
        (IxCC.AiurBackend.FrontendLinkGate.sourceBytes pc ex)
        pins.pkgDigest pins.vkDigest :=
  frontend_link_gate_single_run (Concl := CompiledElabStxConclusion)
    (fun p _ hOkP hv => ⟨p, hOkP, hv, verifyElabStxPure_sound hv⟩)
    hFront hLink hBind hRunTrans hb hex hk hOk s₀

/-- **`verifyElabIxonLitePure` per-chip single-run headline from the frontend gate's verdict.** -/
theorem frontend_link_gate_elab_ixon_lite_single_run
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config}
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.FrontendLinkGate.front cfg bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.FrontendLinkGate.link cfg ci fr = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabIxonLitePure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.FrontendLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups cfg.pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.FrontendLinkGate.ok cfg fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
      FrontendSingleRunBoundPerChip cfg.rowCap CompiledElabIxonLiteConclusion pc ex 0 key sys
        pins.packageBytes (encodeKey key)
        (IxCC.AiurBackend.FrontendLinkGate.sourceBytes pc ex)
        pins.pkgDigest pins.vkDigest :=
  frontend_link_gate_single_run (Concl := CompiledElabIxonLiteConclusion)
    (fun p _ hOkP hv => ⟨p, hOkP, hv, verifyElabIxonLitePure_sound hv⟩)
    hFront hLink hBind hRunTrans hb hex hk hOk s₀

/-- **`verifyElabIxonLitePure` 124-bit per-chip headline from the frontend gate's verdict.** -/
theorem frontend_link_gate_elab_ixon_lite_bits_124
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config}
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.FrontendLinkGate.front cfg bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.FrontendLinkGate.link cfg ci fr = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verifyElabIxonLitePure p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp} {key : Key}
    {pins : IxCC.AiurBackend.FrontendLinkGate.Pins}
    (hb : buildExportedOfPerChip l.prepared.environment.source l.entry groups cfg.pCfg = .ok ⟨id, pc⟩)
    (hex : l.prepared.environment.source.exportExecution [l.entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex 0 = .ok key)
    (hOk : IxCC.AiurBackend.FrontendLinkGate.ok cfg fr l pc ex key pins = true)
    (s₀ : Digest) :
    ∃ sys : System Goldilocks Digest, key.toPinnedSystem = some sys ∧
    (let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex pins.packageBytes (encodeKey key)
      (IxCC.AiurBackend.FrontendLinkGate.sourceBytes pc ex) pins.pkgDigest pins.vkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary (encodeKey key) T false true = true ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap cfg.rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor 0 d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44)) := by
  obtain ⟨sys, hsys, _hNoTmp, hGate, _hDeadJp, hPtrEq, _hSlope, _hSlack, hdec, hkey, hbase, hplain,
    hfixed, hroot, _hPkgBytes, hpin, hT, hDepthCap, hHfuel, hBound, hbl, hqn, hqpow⟩ := hyps_of_ok hOk
  have hFrontDrv : frontAutoCertified bytes [cfg.rootName]
      ci.limits ci.noInlineAddrs ci.frontOpts = .ok fr := hFront
  have hLinkDrv : linkTypedWithEnv (some fr.input.env) fr.levels.src fr.levels.fir 0 ci.sched
      false false false IxCC.AiurBackend.FrontendLinkGate.compression true cfg.fuelEraseMin
      true false false true true false cfg.profileRows = .ok l := hLink
  let c := certifiedFrontendLinkedBelow_of_driverAutoCertified verifyElabIxonLitePure
    hFrontDrv hLinkDrv hGate hBind hRunTrans (fun _ => hBound)
  have hbud := bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
    (bigCoreProgram_checked c.hBigCore) hPtrEq
  exact ⟨sys, hsys,
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap_perChip
      c hbud hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
      hDepthCap hHfuel hbl hqn hqpow s₀⟩

/-! ## Section 4b: Pure Protocol `v7` + 128-Hex `B2M16` Frontend Link Gate Soundness (`okV7`) -/

/-- **Unpack every Pure Protocol `v7` + 128-hex `B2M16` + zero-`blake3.*` guard from
`FrontendLinkGate.okV7 = true`**, including:
- 128-hex `B2M16` `root_address` & `packageBytes` (`pkgB2m16Hex`) bindings,
- `V7PureVerifier.decodeV7Key` + `CDHZ25` floor (`lb=3, mla=4, lfp=8, q≥187, qpow=28, cpow=0`),
- `pinningOkV7 false k.sys`, `admissibleHeightOkV7 false 0 k.sys`, `!hasForbiddenMemseg`,
  `maxLogDegree = v7MaxLogDegree 3 false = 25`,
- BOTH exact 64-byte `B2M16` verifying-key digests (`vkB2m16Hex` = `b2m16Pure vkV7Bytes` AND
  `vk64B2m16Hex` = `k.vkDigest64.toBytes`), and
- `FrontendBindings.checkFrontendLinkedB2M16 l = true` + `noRetiredBlake3Bindings l = true`. -/
theorem v7Hyps_of_okV7
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config} {fr : Front} {l : TypedLinked}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp}
    {pins : IxCC.AiurBackend.FrontendLinkGate.PinsV7}
    {inlineFuse constFold : Bool} {u32D : Nat}
    (hOk : IxCC.AiurBackend.FrontendLinkGate.okV7 cfg fr l pc ex pins
      inlineFuse constFold u32D = true) :
    fr.origRootCount = none ∧
    IxCC.AiurBackend.FrontendLinkGate.isLowerHex128 pins.rootAddrHex = true ∧
    (IxCC.AiurBackend.CertifiedBuild.parseHexDigest64 "root_address" pins.rootAddrHex).toOption =
      some cfg.rootAddr ∧
    (evaluateCertifiedCutoverChecks l cfg.fuelEraseMin inlineFuse 0 (some fr) pins.allowlist?
      cfg.rootName constFold false false false (some cfg.rootAddr)).mandatoryOk = true ∧
    l.deadJpsErased = 0 ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork) l.lowered.cert l.resolvedSched
      l.bigNatPlan = true ∧
    activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched
      l.bigNatPlan = cfg.ptrSlope ∧
    activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched
      l.bigNatPlan = cfg.ptrSlack ∧
    rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) 0 = true ∧
    checkCompiledIxVMPackageBytesPerChip pc ex pins.packageBytes = true ∧
    IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some pins.pkgB2m16Hex) =
      some (_root_.Address.b2m16Pure pins.packageBytes).hash ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap cfg.rowCap
      pc.cert.compiled.inlined.program.functions.length
      pc.cert.compiled.inlined.maxExpandDepth inlineFuse u32D = true ∧
    checkStaticHfuelParametric inlineFuse cfg.rowCap cfg.fuelEraseMin
      pc.cert.compiled.inlined.program.functions.length
      pc.cert.compiled.inlined.maxExpandDepth
      cfg.bindSlope cfg.bindSlack
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        cfg.rowCap)
      u32D constFold = true ∧
    IxCC.AiurBackend.FrontendBindings.checkFrontendLinkedB2M16 l = true ∧
    IxCC.AiurBackend.FrontendBindings.noRetiredBlake3Bindings l = true ∧
    1 ≤ cfg.bindSlack ∧
    ∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key pins.vkV7Bytes = some k ∧
      IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries pins.vkV7Bytes = k.sys.fri.numQueries ∧
      IxCC.AiurBackend.FrontendLinkGate.checkV7FriParams k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.FrontendLinkGate.friToV7Params k.sys.fri) = true ∧
      MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      k.sys.fri.logBlowup = 3 ∧
      k.sys.fri.maxLogArity = 4 ∧
      k.sys.fri.logFinalPolyLen = 8 ∧
      187 ≤ k.sys.fri.numQueries ∧
      k.sys.fri.queryPowBits = 28 ∧
      k.sys.fri.commitPowBits = 0 ∧
      k.sys.maxLogDegree = MultiStark.V7.PureVerifierV7.v7MaxLogDegree k.sys.fri.logBlowup false ∧
      k.sys.maxLogDegree = 25 ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some pins.vkB2m16Hex) =
        some (_root_.Address.b2m16Pure pins.vkV7Bytes).hash ∧
      IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some pins.vk64B2m16Hex) =
        some k.vkDigest64.toBytes := by
  obtain ⟨hNoTmp, hRootAddr, hGate, hDeadJp, hPtrEq, hSlope, hSlack, hV7Key, hroot,
    hPkgBytes, hPkgB2m16, hDepthCap, hHfuel, hBoundB2M16, hSlackFloor, _⟩ :=
    allTrue_of_allHold hOk
  have hNoTmpEq : fr.origRootCount = none := Option.isNone_iff_eq_none.mp hNoTmp
  rw [Bool.and_eq_true] at hRootAddr
  have hNoB3 : IxCC.AiurBackend.FrontendBindings.noRetiredBlake3Bindings l = true := by
    have hB := hBoundB2M16
    unfold IxCC.AiurBackend.FrontendBindings.checkFrontendLinkedB2M16 at hB
    exact (Bool.and_eq_true _ _ |>.mp hB).1
  cases hdk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key pins.vkV7Bytes with
  | none => rw [hdk] at hV7Key; exact nomatch hV7Key
  | some k =>
    rw [hdk] at hV7Key
    obtain ⟨hFri, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
      hPinV7, hAdmH, hNoMemseg, hMaxDegEq, hMaxDeg25, hFullDig, hVk64Dig⟩ :=
      IxCC.AiurBackend.FrontendLinkGate.checkV7KeyDecodedPin_sound hV7Key
    have hNumQ : IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries pins.vkV7Bytes =
        k.sys.fri.numQueries := by
      simp [IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries, hdk]
    exact ⟨hNoTmpEq, hRootAddr.1, eq_of_beq hRootAddr.2, hGate, eq_of_beq hDeadJp, hPtrEq,
      eq_of_beq hSlope, eq_of_beq hSlack, hroot, hPkgBytes, eq_of_beq hPkgB2m16, hDepthCap,
      hHfuel, hBoundB2M16, hNoB3, of_decide_eq_true hSlackFloor,
      k, rfl, hNumQ, hFri, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
      hMaxDegEq, hMaxDeg25, hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩

/-- **Soundness Capstone for `FrontendLinkGate.okV7` (`frontendLinkGate_okV7_sound`):**
Composes `FrontendLinkGate.okV7 cfg fr l pc ex pins false false 0 = true` with
`FrontendBindings.checkFrontendLinkedB2M16_sound`, `FrontendLinkGate.checkV7KeyDecodedPin_sound`,
and `FrontendDriverBridge.certifiedFrontendLinkedBelow_of_driverAutoCertified` /
`verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq` to discharge:
1. Full `VerifiedFrontendProgramFields16BoundedWithCap cfg.rowCap verFn` (any bounded accepting
   execution of the compiled frontend Aiur circuit guarantees `∃ p, ParamsByteListOk p ∧
   verFn p d0..d15 = 1`),
2. Zero retired `blake3.*` bindings (`noRetiredBlake3Bindings l = true`) + `BigBoundHookBelow`
   for all live `B2M16` / `BytesPrim` frontend intrinsics (`b2m16.compress64`,
   `ixvm.bytes.pack16_mod`, `ixvm.bytes.digest_words_eq`),
3. Byte-exact package encoding (`checkCompiledIxVMPackageBytesPerChip`) and 128-hex `B2M16`
   package digest pin (`pkgB2m16Hex = b2m16Pure packageBytes`), and
4. Full Pure Protocol `v7` verifying-key soundness (`decodeV7Key = some k`, `CDHZ25` floor at
   `lb=3, mla=4, lfp=8, q≥187, qpow=28, cpow=0`, `pinningOkV7`, `admissibleHeightOkV7`,
   `!hasForbiddenMemseg`, `maxLogDegree = 25`, AND BOTH exact 64-byte `B2M16` VK digest pins
   `vkB2m16Hex = b2m16Pure vkV7Bytes` and `vk64B2m16Hex = k.vkDigest64.toBytes`). -/
theorem frontendLinkGate_okV7_sound
    {verFn : PureFrontendFn}
    {cfg : IxCC.AiurBackend.FrontendLinkGate.Config}
    {bytes : ByteArray}
    {ci : IxCC.AiurBackend.Driver.CertifiedFrontInputs} {fr : Front} {l : TypedLinked}
    (hFront : IxCC.AiurBackend.FrontendLinkGate.front cfg bytes ci = .ok fr)
    (hLink : IxCC.AiurBackend.FrontendLinkGate.link cfg ci fr = .ok l)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env 0 manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
        (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (verFn p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {ex : Aiur.Execution.Export Fp}
    {pins : IxCC.AiurBackend.FrontendLinkGate.PinsV7}
    (hOk : IxCC.AiurBackend.FrontendLinkGate.okV7 cfg fr l pc ex pins false false 0 = true)
    (hFirB2M16 : ∀ c ∈ IxCC.AiurBackend.FrontendBindings.discoverFrontendBindingsB2M16 l,
      IxCC.AiurBackend.FrontendBindings.FrontendBindingB2M16FirOk
        (functionsOnly l.firWork) cfg.bindSlack c) :
    IxCC.AiurBackend.FrontendBindings.noRetiredBlake3Bindings l = true ∧
    rootChecksFields16B pc.cert (callableIndexFast (certBytecodeOf pc.cert ex)) 0 = true ∧
    checkCompiledIxVMPackageBytesPerChip pc ex pins.packageBytes = true ∧
    IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some pins.pkgB2m16Hex) =
      some (_root_.Address.b2m16Pure pins.packageBytes).hash ∧
    (∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key pins.vkV7Bytes = some k ∧
      IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries pins.vkV7Bytes = k.sys.fri.numQueries ∧
      Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.FrontendLinkGate.friToV7Params k.sys.fri) = true ∧
      MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      k.sys.fri.logBlowup = 3 ∧ k.sys.fri.maxLogArity = 4 ∧ k.sys.fri.logFinalPolyLen = 8 ∧
      187 ≤ k.sys.fri.numQueries ∧ k.sys.fri.queryPowBits = 28 ∧ k.sys.fri.commitPowBits = 0 ∧
      k.sys.maxLogDegree = 25 ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some pins.vkB2m16Hex) =
        some (_root_.Address.b2m16Pure pins.vkV7Bytes).hash ∧
      IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some pins.vk64B2m16Hex) =
        some k.vkDigest64.toBytes) ∧
    VerifiedFrontendProgramFields16BoundedWithCap cfg.rowCap verFn
      l.prepared.environment.source l.entry pc.cert := by
  obtain ⟨_hNoTmp, _hRootHex, _hRootEq, hGate, _hDeadJp, hPtrEq, _hSlope, _hSlack,
    hroot, hPkgBytes, hPkgB2m16, hDepthCapB, hHfuel, hBoundChk, hNoB3, hSlack1,
    k, hdk, hNumQ, _hFri, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
    _hMaxDegEq, hMaxDeg25, hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩ :=
    v7Hyps_of_okV7 hOk
  have hFrontDrv : frontAutoCertified bytes [cfg.rootName]
      ci.limits ci.noInlineAddrs ci.frontOpts = .ok fr := hFront
  have hLinkDrv : linkTypedWithEnv (some fr.input.env) fr.levels.src fr.levels.fir 0 ci.sched
      false false false IxCC.AiurBackend.FrontendLinkGate.compression true cfg.fuelEraseMin
      true false false true true false cfg.profileRows = .ok l := hLink
  have hBound :
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan l.prepared.environment.source.world l.boundFunIds
        (some (cfg.bindSlope, cfg.bindSlack)) IxCC.AiurBackend.Lower.natLimit :=
    (IxCC.AiurBackend.FrontendBindings.checkFrontendLinkedB2M16_sound
      (slope := cfg.bindSlope) (slack := cfg.bindSlack)
      (maxDepth := IxCC.AiurBackend.Lower.natLimit) hBoundChk hSlack1 hFirB2M16).2
  have hDepthCap :
      groupedCallDepth cfg.rowCap
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth ≤ IxCC.AiurBackend.Lower.natLimit := by
    unfold IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap at hDepthCapB
    have hlt := of_decide_eq_true hDepthCapB
    change groupedCallDepth cfg.rowCap
      pc.cert.compiled.inlined.program.functions.length
      pc.cert.compiled.inlined.maxExpandDepth + 1 ≤
      IxCC.AiurBackend.CertifiedBuild.groupedCallDepthLimit at hlt
    unfold IxCC.AiurBackend.CertifiedBuild.groupedCallDepthLimit at hlt
    unfold IxCC.AiurBackend.Lower.natLimit
    omega
  let c := certifiedFrontendLinkedBelow_of_driverAutoCertified verFn
    hFrontDrv hLinkDrv hGate hBind hRunTrans (fun _ => hBound)
  have hProg := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
    c pc.cert hPtrEq hDepthCap hHfuel
  exact ⟨hNoB3, hroot, hPkgBytes, hPkgB2m16,
    ⟨k, hdk, hNumQ, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
      hMaxDeg25, hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩,
    hProg⟩

/-! ## Section 5: Axiom fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.hyps_of_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hyps_of_ok

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.v7Hyps_of_okV7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v7Hyps_of_okV7

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.frontendLinkGate_okV7_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontendLinkGate_okV7_sound

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.frontend_link_gate_single_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontend_link_gate_single_run

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.frontend_link_gate_parse_single_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontend_link_gate_parse_single_run

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.frontend_link_gate_elab_single_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontend_link_gate_elab_single_run

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.frontend_link_gate_elab_stx_single_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontend_link_gate_elab_stx_single_run

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.frontend_link_gate_elab_ixon_lite_single_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontend_link_gate_elab_ixon_lite_single_run

/-- info: 'Refine.EndToEnd.FrontendLinkGateSound.frontend_link_gate_elab_ixon_lite_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontend_link_gate_elab_ixon_lite_bits_124

end AxiomFences

end Refine.EndToEnd.FrontendLinkGateSound
