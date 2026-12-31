import IxCCAiur.IxVM.CompiledEndToEnd
import IxCCAiur.Translate.PureVerifyBridge
import IxCCAiur.BoundHookBelow
import IxCCAiur.CertifiedBindings23
import IxCCAiur.CertifiedBuild

/-! # Certified Driver-to-CompiledEndToEnd Bridge (`IxCCAiur.IxVM.CompiledDriverBridge`)

These driver theorems are conditional. The stream-eliminating per-chip route
requires a clocked simulation for the actual linked functions (`hBound`).
The library checks alone do not instantiate the theorems for a pinned package.

1. **Automatic Single-Entry & Certificate Construction:**
   - `linkTypedWithEnv_prepared_entries_eq`: proves `l.prepared.entries = [l.entry]` directly
     from `Driver.linkTypedWithEnv ... = .ok l` and `CertifiedCutoverHyps.aliasSelected`.
   - `certifiedIxVMLinkedBelow_of_certifiedCutover` and `certifiedIxVMLinkedBelow_of_driverCertified`:
     construct `CompiledVerifyBridge.CertifiedIxVMLinkedBelow` directly from
     `Driver.frontCertified` + `Driver.linkTypedWithEnv` +
     `(CertifiedBuild.evaluateCertifiedCutoverChecks ...).mandatoryOk = true` +
     `Translate.checkTranslatorBinding` + translator execution `hRunTrans` +
     `CertifiedBindings23.CertifiedBindings23Cert` (across all 23 certified bindings via
     `BoundHookBelow`).
2. **Driver-Certified End-to-End Classical Byte-ROM Soundness (16-Scalar-Field `--params-entry` ABI):**
   - `compiled_ixvm_driver_single_run_soundness` (and `_strict`, `_hfuel55` variants):
     composes the certified driver directly with `.ixa`/VK pinning (`ixvmClaimLength = 10`) and
     CertiFRI's classical byte-ROM single-run tight bound (`min 1 (tightBound ...)`).
   - `compiled_ixvm_driver_two_run_soundness` (and `_strict`, `_hfuel55` variants):
     composes the certified driver directly with `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`,
     `.ixa`/VK pinning, and CertiFRI's classical byte-ROM `twoBatchExperiment` into
     `IxVMTwoRunConclusion V dA dB`.
3. **Driver-Certified Probabilistic Random-Oracle `VSet.{u}` `no-False` Headlines:**
   - `compiled_ixvm_driver_single_run_no_False_prob` (and `_strict`),
   - `compiled_ixvm_driver_two_run_no_False_prob` (and `_strict`, with `ModulesArtifact`),
     proving under `Ix.Kernel.VSet.OmegaUniverses.{u}` that the probability a bounded-query
     byte-ROM adversary produces an accepted proof of any self-contained `False`-typed `Check`
     claim without triggering a run-tied BLAKE3 collision (or channel-7 advice remap) is bounded
     by CertiFRI's single-run / two-run tight bound.

All headline theorems depend strictly on standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.CompiledDriverBridge

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.Fir (Program Fun FunId)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower (qualified funName entryName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (fieldCompatible64_goldilocks)
open IxCC.AiurBackend.BigNatLower (lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof (BigLoweredWorld BigPtrEqClockBudgetRelative bigCoreProgram_checked)
open IxCC.AiurBackend.CertifiedBindings23
  (CertifiedBindings23Cert certifiedBindings23_bigBoundHookBelow
   certifiedBindings23_bigBoundHookBelow_of_subset
   certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check_subset)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverHyps CertifiedCutoverOptHyps CertifiedCutoverFusedHyps
   CertifiedCutoverFusedStreamHyps CertifiedCutoverReport
   evaluateCertifiedCutoverChecks certifiedCutoverChecks_implies_hyps
   certifiedCutoverChecks_opt_implies_hyps certifiedCutoverChecks_fused_implies_hyps
   certifiedCutoverChecks_fusedStream_implies_hyps
   bigLoweredWorld_of_checkUnfused
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack
   bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
   checkStaticHfuelParametric checkStaticHfuel55)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.ParamsEntry (ParamsDesc paramsEntryParamNames)
open IxCC.AiurBackend.Driver
open IxCC.AiurBackend.Translate
  (PureVerifyCIds checkTranslatorBinding checkTranslatorBinding_sound
   encVerifyParams cd3RootAgreement_of_certifiedCutoverHyps_translator
   cd3RootAgreement_of_certifiedCutoverOptHyps_translator)
open IxCCAiur.IxVM.Wire (Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.CompiledVerifyBridge
  (Fields16 FrontRootAgreement CertifiedIxVMLinkedBelow effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd

universe w u

/-! ## Section 1: Automatic `l.prepared.entries = [l.entry]` & Driver Certificate Construction -/

private theorem except_bind_ok_cdb {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem list_mapM_singleton_ok_cdb {ε α β : Type} (f : α → Except ε β) (a : α)
    {bs : List β} (h : [a].mapM f = .ok bs) : ∃ b, bs = [b] := by
  simp only [List.mapM, List.mapM.loop] at h
  obtain ⟨b, _, h2⟩ := except_bind_ok_cdb h
  change Except.ok [b] = Except.ok bs at h2
  exact ⟨b, (Except.ok.inj h2).symm⟩

private theorem prepare_singleton_selections_cdb {F : Type} [DecidableEq F]
    {p : Aiur.Modules.Program F} {entry : String} {prepared : Aiur.Modules.Prepared p}
    (h : Aiur.Modules.prepare p [entry] = .ok prepared) :
    ∃ s, prepared.selections = [s] := by
  unfold Aiur.Modules.prepare at h
  obtain ⟨_, _, h1⟩ := except_bind_ok_cdb h
  obtain ⟨_, _, h2⟩ := except_bind_ok_cdb h1
  obtain ⟨_, _, h3⟩ := except_bind_ok_cdb h2
  obtain ⟨_, _, h4⟩ := except_bind_ok_cdb h3
  obtain ⟨assembly, _, h5⟩ := except_bind_ok_cdb h4
  split at h5
  · cases h5
  · rename_i source hchk
    obtain ⟨sels, hmap, hret⟩ := except_bind_ok_cdb h5
    change Except.ok ⟨⟨assembly, source, hchk⟩, sels⟩ = Except.ok prepared at hret
    have hEq := Except.ok.inj hret
    subst hEq
    exact list_mapM_singleton_ok_cdb _ entry hmap

/-- Any `Driver.TypedLinked` produced by `Driver.linkTypedWithEnv` whose `l.entry` is selected
with `sel.resolved.name = l.entry` (discharged automatically by `CertifiedCutoverHyps.aliasSelected`)
automatically satisfies `l.prepared.entries = [l.entry]`. -/
theorem linkTypedWithEnv_prepared_entries_eq
    {env? : Option IxCC.Ixon.V3.Env} {src : IxCC.Src.Program} {P : Program} {i : Nat}
    {sched : CircuitSchedule} {inlineFuse partialEval fieldLower : Bool}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted certifiedLink paramsEntry : Bool}
    {l : TypedLinked}
    (hLink : linkTypedWithEnv env? src P i sched inlineFuse partialEval fieldLower compression
      fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted
      certifiedLink paramsEntry false profileRows = .ok l)
    (hSel : ∃ sel, l.prepared.find? l.entry = some sel ∧ sel.resolved.name = l.entry) :
    l.prepared.entries = [l.entry] := by
  unfold linkTypedWithEnv at hLink
  obtain ⟨res, _, h1⟩ := except_bind_ok_cdb hLink
  obtain ⟨prepared, hPrep, hRet⟩ := except_bind_ok_cdb h1
  change Except.ok _ = Except.ok l at hRet
  have hlEq := Except.ok.inj hRet
  subst hlEq
  obtain ⟨s, hsEq⟩ := prepare_singleton_selections_cdb hPrep
  obtain ⟨sel, hfind, hname⟩ := hSel
  unfold Aiur.Modules.Prepared.find? at hfind
  dsimp only at hfind
  rw [hsEq] at hfind
  simp only [List.find?] at hfind
  cases hpred : (s.external == res.entry) with
  | false => rw [hpred] at hfind; cases hfind
  | true =>
    rw [hpred] at hfind
    have hsSel : s = sel := Option.some.inj hfind
    subst hsSel
    unfold Aiur.Modules.Prepared.entries
    dsimp only
    rw [hsEq]
    simp [hname]

private theorem option_get_eq_some_cdb {α : Type} {o : Option α} (h : o.isSome = true) :
    o = some (o.get h) := by
  cases o with
  | none => cases h
  | some a => rfl

private theorem option_get_eq_of_eq_some_cdb {α : Type} {o : Option α} {a : α}
    (h : o.isSome = true) (hs : o = some a) : o.get h = a := by
  subst hs; rfl

private theorem rootAddr_isSome_of_bind {fr : Front} {rootIdx : Nat}
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true) :
    (fr.levels.src.roots[rootIdx]?).isSome = true := by
  obtain ⟨⟨rootAddr, hRoot⟩, _, _, _⟩ := checkTranslatorBinding_sound hBind
  rw [hRoot]; rfl

private theorem rootId_isSome_of_cut {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    (hCut : CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr)) :
    (l.firInput.exports[rootIdx]?).isSome = true := by
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  rw [hRoot]; rfl

private theorem desc_isSome_of_cut {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    (hCut : CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr)) :
    l.paramsDesc?.isSome = true := by
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  rw [hDesc]; rfl

private theorem fun_isSome_of_cut {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    (hCut : CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr)) :
    ((functionsOnly l.firWork).fun?
      ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cut hCut))).isSome = true := by
  obtain ⟨root, fd, hRoot, _, hFun, _⟩ := hCut.rootInfo
  rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cut hCut) hRoot]
  change (l.firWork.fun? root).isSome = true
  rw [hFun]; rfl

private theorem loweredRaw_isSome_of_cut {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    (hCut : CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr)) :
    l.loweredRaw?.isSome = true := by
  obtain ⟨lpRaw, hRaw, _⟩ := hCut.unfusedHyps
  rw [hRaw]; rfl

/-- Convert `IxVMCertChain.CD3RootAgreement` on `P4` into `CompiledVerifyBridge.FrontRootAgreement`
on `functionsOnly P4`. -/
theorem frontRootAgreement_of_cd3RootAgreement
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {srcRoot : IxCC.Src.CId}
    {desc : ParamsDesc} {P4 : Program}
    (hCD3 : IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement cfg Psrc c front idx srcRoot desc P4) :
    FrontRootAgreement cfg Psrc c front idx srcRoot desc (functionsOnly P4) :=
  FrontRootAgreement.ofWithExports
    { covered := hCD3.covered
      agrees := hCD3.agrees }

/-- **Certified Cutover-to-`CertifiedIxVMLinkedBelow` Constructor:**
Directly builds `CompiledVerifyBridge.CertifiedIxVMLinkedBelow` for the 16-scalar-field
`--params-entry` ABI from `CertifiedCutoverHyps` + `hRaw`/`hlow` + `hFront` +
`Translate.checkTranslatorBinding` + `hRunTrans` + `CertifiedBindings23Cert`, discharging every
compiler, world, alias, binding, and front-agreement obligation. -/
def certifiedIxVMLinkedBelow_of_certifiedCutover
    (l : TypedLinked) (fr : Front) (fuelEraseMin rootIdx : Nat)
    (hCut : CertifiedCutoverHyps l fuelEraseMin false rootIdx (some fr))
    {lpOrig : LoweredProgram}
    (hRaw : l.loweredRaw? = some lpOrig)
    (hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst) :
    CertifiedIxVMLinkedBelow fr rootIdx (fun d => (List.ofFn d).map .field) where
  linked := l
  publicEntry := l.entry
  paramsEntry := qualified (l.paramsEntryName?.getD (entryName 0))
  levels := fr.levels
  hRunFir := hFront
  rootAddr := ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind hBind)).1
  srcRoot := manifestRoot
  root := (l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cut hCut)
  hSrcRoot := by
    obtain ⟨⟨rootAddr, hRoot⟩, _, _, _⟩ := checkTranslatorBinding_sound hBind
    have hfst : ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind hBind)).1 = rootAddr :=
      congrArg Prod.fst (option_get_eq_of_eq_some_cdb (rootAddr_isSome_of_bind hBind) hRoot)
    rw [hfst]
    exact hRoot
  hFirExport := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq]
    exact option_get_eq_some_cdb (rootId_isSome_of_cut hCut)
  P1 := l.fuelErase.program
  P2 := l.firDead
  P3 := l.firPoly
  PSplit := l.firWork
  PBase := l.firWork
  P4 := l.firWork
  fplan := l.fuelErase.plan
  minFuel := fuelEraseMin
  firMinFuel := fuelEraseMin
  isDead := l.deadIsDead
  origOf := l.polyOrigOf
  firChain := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq, hCut.constFoldEq]
    exact hCut.firChain
  deadJpStep := .refl l.firWork
  hRetained := by
    obtain ⟨root', _, hRoot', _, _, _, hPlan'⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cut hCut) hRoot']
    exact hPlan'
  shape := l.lowered.cert
  constFoldFlag := false
  constFoldStep := .refl rfl
  hFuelSlack := Nat.le_refl fuelEraseMin
  sched := l.resolvedSched
  lp := lpOrig
  boundFids := l.boundFunIds
  wBig := l.prepared.environment.source.world
  bindSlope := bindSlope
  bindSlack := bindSlack
  maxDepth := maxDepth
  hBigCore := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cut hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.1
  hLow := by
    obtain ⟨lpRaw, hRaw', hUnfChk⟩ := hCut.unfusedHyps
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact bigLoweredWorld_of_checkUnfused fieldCompatible64_goldilocks
      hlow l.prepared.environment.source hUnfChk
  hBound := fun _ => certifiedBindings23_bigBoundHookBelow_of_subset c23 hBindFids
  hEmpty := hCut.emptyBindings
  fd := ((functionsOnly l.firWork).fun?
    ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cut hCut))).get (fun_isSome_of_cut hCut)
  hFun := option_get_eq_some_cdb (fun_isSome_of_cut hCut)
  hSz := by
    obtain ⟨root', _, hRoot', _, _, hSz', _⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cut hCut) hRoot']
    exact hSz'
  desc := l.paramsDesc?.get (desc_isSome_of_cut hCut)
  hDesc := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cut hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.1
  hClean := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cut hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.1
  hIxIO := hCut.ixvmIOWorld
  hReaders := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cut hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.1
  hParamsEntry := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cut hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.2.1
  hEntryTransferN := fun depth d h' ev => by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cut hCut)
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    have hAlias := (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.2.2 spec hAliasSpec
    rw [hSpecEntry] at hAlias
    obtain ⟨dAlias, hltAlias, evEntry⟩ :=
      IxCC.AiurBackend.IxVMCertChain.evalFnN_alias_step
        (by decide : paramsEntryParamNames.Nodup) hAlias ev
    exact ⟨dAlias, h', by simpa only [Nat.one_mul, Nat.add_zero] using Nat.le_of_lt hltAlias,
      Heap.Extends.refl h', evEntry⟩
  hFrontAgree := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cut hCut)
    exact frontRootAgreement_of_cd3RootAgreement
      (cd3RootAgreement_of_certifiedCutoverHyps_translator hCut hDescEq hBind hRunTrans)

private theorem rootId_isSome_of_cutOpt {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hCut : CertifiedCutoverOptHyps l fuelEraseMin false rootIdx (some fr) constFold) :
    (l.firInput.exports[rootIdx]?).isSome = true := by
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  rw [hRoot]; rfl

private theorem desc_isSome_of_cutOpt {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hCut : CertifiedCutoverOptHyps l fuelEraseMin false rootIdx (some fr) constFold) :
    l.paramsDesc?.isSome = true := by
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  rw [hDesc]; rfl

private theorem fun_isSome_of_cutOpt {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hCut : CertifiedCutoverOptHyps l fuelEraseMin false rootIdx (some fr) constFold) :
    ((functionsOnly l.firWork).fun?
      ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutOpt hCut))).isSome = true := by
  obtain ⟨root, _, hRoot, _, hFun, _⟩ := hCut.rootInfo
  rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutOpt hCut) hRoot]
  change (l.firWork.fun? root).isSome = true
  rw [hFun]; rfl

private theorem loweredRaw_isSome_of_cutOpt {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {fr : Front} {constFold : Bool}
    (hCut : CertifiedCutoverOptHyps l fuelEraseMin false rootIdx (some fr) constFold) :
    l.loweredRaw?.isSome = true := by
  obtain ⟨lpRaw, hRaw, _⟩ := hCut.unfusedHyps
  rw [hRaw]; rfl

/-- **Certified Cutover-to-`CertifiedIxVMLinkedBelow` Constructor (`DeadJpErase` + `--const-fold`):**
Builds `CertifiedIxVMLinkedBelow` from `CertifiedCutoverOptHyps` with `DeadJpStep` (0 slack) and
`ConstFoldStep` (`+1024` fuel slack when `constFold = true`). -/
def certifiedIxVMLinkedBelow_of_certifiedCutoverOpt
    (l : TypedLinked) (fr : Front) (fuelEraseMin rootIdx : Nat) (constFold : Bool)
    (hCut : CertifiedCutoverOptHyps l fuelEraseMin false rootIdx (some fr) constFold)
    {lpOrig : LoweredProgram}
    (hRaw : l.loweredRaw? = some lpOrig)
    (hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst) :
    CertifiedIxVMLinkedBelow fr rootIdx (fun d => (List.ofFn d).map .field) where
  linked := l
  publicEntry := l.entry
  paramsEntry := qualified (l.paramsEntryName?.getD (entryName 0))
  levels := fr.levels
  hRunFir := hFront
  rootAddr := ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind hBind)).1
  srcRoot := manifestRoot
  root := (l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutOpt hCut)
  hSrcRoot := by
    obtain ⟨⟨rootAddr, hRoot⟩, _, _, _⟩ := checkTranslatorBinding_sound hBind
    have hfst : ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind hBind)).1 = rootAddr :=
      congrArg Prod.fst (option_get_eq_of_eq_some_cdb (rootAddr_isSome_of_bind hBind) hRoot)
    rw [hfst]
    exact hRoot
  hFirExport := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq]
    exact option_get_eq_some_cdb (rootId_isSome_of_cutOpt hCut)
  P1 := l.fuelErase.program
  P2 := l.firDead
  P3 := l.firPoly
  PSplit := l.firSplit
  PBase := l.firBase
  P4 := l.firWork
  fplan := l.fuelErase.plan
  minFuel := fuelEraseMin - IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFold
  firMinFuel := fuelEraseMin
  isDead := l.deadIsDead
  origOf := l.polyOrigOf
  firChain := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq]
    exact hCut.firChain
  deadJpStep := hCut.deadJpStep
  hRetained := by
    obtain ⟨root', _, hRoot', _, _, _, hPlan'⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutOpt hCut) hRoot']
    exact hPlan'
  shape := l.lowered.cert
  constFoldFlag := constFold
  constFoldStep := hCut.constFoldStep
  hFuelSlack := by
    have hFloor : 2 ^ 55 ≤ fuelEraseMin := hCut.fuelFloor55
    cases constFold <;>
      simp only [IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack,
        IxCC.AiurBackend.GuessLower.closedCallFuel] <;> omega
  sched := l.resolvedSched
  lp := lpOrig
  boundFids := l.boundFunIds
  wBig := l.prepared.environment.source.world
  bindSlope := bindSlope
  bindSlack := bindSlack
  maxDepth := maxDepth
  hBigCore := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutOpt hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.1
  hLow := by
    obtain ⟨lpRaw, hRaw', hUnfChk⟩ := hCut.unfusedHyps
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact bigLoweredWorld_of_checkUnfused fieldCompatible64_goldilocks
      hlow l.prepared.environment.source hUnfChk
  hBound := fun _ => certifiedBindings23_bigBoundHookBelow_of_subset c23 hBindFids
  hEmpty := hCut.emptyBindings
  fd := ((functionsOnly l.firWork).fun?
    ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutOpt hCut))).get (fun_isSome_of_cutOpt hCut)
  hFun := option_get_eq_some_cdb (fun_isSome_of_cutOpt hCut)
  hSz := by
    obtain ⟨root', _, hRoot', _, _, hSz', _⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutOpt hCut) hRoot']
    exact hSz'
  desc := l.paramsDesc?.get (desc_isSome_of_cutOpt hCut)
  hDesc := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutOpt hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.1
  hClean := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutOpt hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.1
  hIxIO := hCut.ixvmIOWorld
  hReaders := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutOpt hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.1
  hParamsEntry := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutOpt hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.2.1
  hEntryTransferN := fun depth d h' ev => by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutOpt hCut)
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    have hAlias := (hCut.paramsHyps _ hDescEq _ hRootEq).2.2.2.2.2.2.2 spec hAliasSpec
    rw [hSpecEntry] at hAlias
    obtain ⟨dAlias, hltAlias, evEntry⟩ :=
      IxCC.AiurBackend.IxVMCertChain.evalFnN_alias_step
        (by decide : paramsEntryParamNames.Nodup) hAlias ev
    exact ⟨dAlias, h', by simpa only [Nat.one_mul, Nat.add_zero] using Nat.le_of_lt hltAlias,
      Heap.Extends.refl h', evEntry⟩
  hFrontAgree := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutOpt hCut)
    exact frontRootAgreement_of_cd3RootAgreement
      (cd3RootAgreement_of_certifiedCutoverOptHyps_translator hCut hDescEq hBind hRunTrans)

/-- **Certified Driver-to-`CertifiedIxVMLinkedBelow` Constructor (`DeadJpErase` + `--const-fold`):**
Builds `CertifiedIxVMLinkedBelow` directly from `Driver.frontCertified`, `Driver.linkTypedWithEnv`
(with arbitrary `constFold : Bool`), and `(evaluateCertifiedCutoverChecks ... constFold true).mandatoryOk = true`. -/
def certifiedIxVMLinkedBelow_of_driverCertifiedOpt
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst) :
    CertifiedIxVMLinkedBelow fr rootIdx (fun d => (List.ofFn d).map .field) :=
  let hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  let hRaw : l.loweredRaw? = some (l.loweredRaw?.get (loweredRaw_isSome_of_cutOpt hCut)) :=
    option_get_eq_some_cdb (loweredRaw_isSome_of_cutOpt hCut)
  let hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.loweredRaw?.get (loweredRaw_isSome_of_cutOpt hCut), l.bigNatPlan) := by
    obtain ⟨_, lpOrig, hRaw', hlow'⟩ := linkTypedWithEnv_certified_low_opt hLinkDrv
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact hlow'
  certifiedIxVMLinkedBelow_of_certifiedCutoverOpt l fr fuelEraseMin rootIdx constFold hCut hRaw hlow
    (frontCertified_runFir hFrontDrv) hBind hRunTrans c23 hBindFids

private theorem rootId_isSome_of_cutFused {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedHyps l fuelEraseMin rootIdx front? constFold) :
    (l.firInput.exports[rootIdx]?).isSome = true := by
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  rw [hRoot]; rfl

private theorem fun_isSome_of_cutFused {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedHyps l fuelEraseMin rootIdx front? constFold) :
    ((functionsOnly l.firWork).fun?
      ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFused hCut))).isSome = true := by
  obtain ⟨root, fd, hRoot, _, hFun, _, _⟩ := hCut.rootInfo
  rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutFused hCut) hRoot]
  change (l.firWork.fun? root).isSome = true
  rw [hFun]; rfl

private theorem desc_isSome_of_cutFused {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedHyps l fuelEraseMin rootIdx front? constFold) :
    l.paramsDesc?.isSome = true := by
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  rw [hDesc]; rfl

private theorem loweredRaw_isSome_of_cutFused {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedHyps l fuelEraseMin rootIdx front? constFold) :
    l.loweredRaw?.isSome = true := by
  obtain ⟨lpOrig, _, hRaw, _⟩ := hCut.fusedHyps
  rw [hRaw]; rfl

private theorem loweredPreFuse_isSome_of_cutFused {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedHyps l fuelEraseMin rootIdx front? constFold) :
    l.loweredPreFuse?.isSome = true := by
  obtain ⟨_, lpRun, _, hPre, _⟩ := hCut.fusedHyps
  rw [hPre]; rfl

private theorem cd3RootAgreement_of_certifiedCutoverFusedHyps_translator
    {l : TypedLinked} {fr : Front}
    {fuelEraseMin rootIdx : Nat} {constFold : Bool} {desc : ParamsDesc}
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hCut : CertifiedCutoverFusedHyps l fuelEraseMin rootIdx (some fr) constFold)
    (hDesc : l.paramsDesc? = some desc)
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement fr.cfg fr.input.program fr.cert fr.levels
      rootIdx manifestRoot desc l.firWork := by
  obtain ⟨⟨rootAddr, hRoot⟩, cids, hCIds, hEq⟩ := checkTranslatorBinding_sound hBind
  obtain ⟨_, _, rA, sR, c0, hRoot', hCIds', hArity, _, _, hP4Ok⟩ :=
    hCut.frontHyps fr rfl desc hDesc
  rw [hRoot, Option.some.injEq, Prod.mk.injEq] at hRoot'
  obtain ⟨rfl, rfl⟩ := hRoot'
  rw [hCIds, Option.some.injEq] at hCIds'
  subst hCIds'
  rw [IxCC.AiurBackend.Translate.checkFrontPureVerifyArity_eq] at hArity
  rw [IxCC.AiurBackend.Translate.checkFrontPureVerifyP4_eq] at hP4Ok
  rw [← hEq] at hRun
  exact IxCC.AiurBackend.Translate.cd3RootAgreement_of_pureVerifyRun hArity hP4Ok hRun

/-- **Certified Fused Cutover-to-`CertifiedIxVMLinkedBelow` Constructor (`InlineFuse` + `DeadJpErase` + `--const-fold`):**
Builds `CertifiedIxVMLinkedBelow fr rootIdx _ 8 (15 * u32SpecDepth + 22)` directly from
`CertifiedCutoverFusedHyps`, discharging `BigLoweredWorld`, `IxVMIOWorld`, `ParamsReadersWorld`,
`hParamsEntry`, and the `8×`-depth-amplified `hEntryTransferN` on
`unfusedWorldExcept [l.entry] l.prepared.environment.source.world lpRun.program.functions`. -/
def certifiedIxVMLinkedBelow_of_certifiedCutoverFused
    (l : TypedLinked) (fr : Front) (fuelEraseMin rootIdx : Nat) (constFold : Bool)
    (hCut : CertifiedCutoverFusedHyps l fuelEraseMin rootIdx (some fr) constFold)
    {lpOrig lpRun : LoweredProgram}
    (hRaw : l.loweredRaw? = some lpOrig)
    (hPre : l.loweredPreFuse? = some lpRun)
    (hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : l.bigNatPlan.isEmpty = false →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
          l.prepared.environment.source.world lpRun.program.functions)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedIxVMLinkedBelow fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) where
  linked := l
  publicEntry := l.entry
  paramsEntry := qualified (l.paramsEntryName?.getD (entryName 0))
  levels := fr.levels
  hRunFir := hFront
  rootAddr := ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind hBind)).1
  srcRoot := manifestRoot
  root := (l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFused hCut)
  hSrcRoot := by
    obtain ⟨⟨rootAddr, hRoot⟩, _, _, _⟩ := checkTranslatorBinding_sound hBind
    have hfst : ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind hBind)).1 = rootAddr :=
      congrArg Prod.fst (option_get_eq_of_eq_some_cdb (rootAddr_isSome_of_bind hBind) hRoot)
    rw [hfst]
    exact hRoot
  hFirExport := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq]
    exact option_get_eq_some_cdb (rootId_isSome_of_cutFused hCut)
  P1 := l.fuelErase.program
  P2 := l.firDead
  P3 := l.firPoly
  PSplit := l.firSplit
  PBase := l.firBase
  P4 := l.firWork
  fplan := l.fuelErase.plan
  minFuel := fuelEraseMin - IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFold
  firMinFuel := fuelEraseMin
  isDead := l.deadIsDead
  origOf := l.polyOrigOf
  firChain := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq]
    exact hCut.firChain
  deadJpStep := hCut.deadJpStep
  hRetained := by
    obtain ⟨root', _, hRoot', _, _, _, hPlan'⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutFused hCut) hRoot']
    exact hPlan'
  shape := l.lowered.cert
  constFoldFlag := constFold
  constFoldStep := hCut.constFoldStep
  hFuelSlack := by
    have hFloor : 2 ^ 55 ≤ fuelEraseMin := hCut.fuelFloor55
    cases constFold <;>
      simp only [IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack,
        IxCC.AiurBackend.GuessLower.closedCallFuel] <;> omega
  sched := l.resolvedSched
  lp := lpOrig
  boundFids := l.boundFunIds
  wBig := IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
    l.prepared.environment.source.world lpRun.program.functions
  bindSlope := bindSlope
  bindSlack := bindSlack
  maxDepth := maxDepth
  hBigCore := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFused hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq lpRun hPre).2.2.1
  hLow := by
    obtain ⟨lpOrig', lpRun', hRaw', hPre', _, hTierOrig, hNdRun, hRunSub, _, _⟩ := hCut.fusedHyps
    rw [hRaw, Option.some.injEq] at hRaw'
    rw [hPre, Option.some.injEq] at hPre'
    subst hRaw'
    subst hPre'
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    have hLibExc := hCut.libNoProgExcept
    simp only [hAliasSpec, hSpecEntry] at hLibExc
    exact IxCC.AiurBackend.BigNatChainBridge.bigLoweredWorld_unfusedWorldExcept
      fieldCompatible64_goldilocks hlow hTierOrig hCut.kernelPrimWorld hLibExc hNdRun hRunSub
  hBound := hBound
  hEmpty := hCut.emptyBindings
  fd := ((functionsOnly l.firWork).fun?
    ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFused hCut))).get (fun_isSome_of_cutFused hCut)
  hFun := option_get_eq_some_cdb (fun_isSome_of_cutFused hCut)
  hSz := by
    obtain ⟨root', _, hRoot', _, _, hSz', _⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutFused hCut) hRoot']
    exact hSz'
  desc := l.paramsDesc?.get (desc_isSome_of_cutFused hCut)
  hDesc := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFused hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq lpRun hPre).2.2.2.1
  hClean := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFused hCut)
    exact (hCut.paramsHyps _ hDescEq _ hRootEq lpRun hPre).2.2.2.2.1
  hIxIO := by
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    have hLibExc := hCut.libNoProgExcept
    have hSkipIO := hCut.skipNonIxVMIO
    simp only [hAliasSpec, hSpecEntry] at hLibExc hSkipIO
    exact IxCC.AiurBackend.IxVMCertChain.ixvmIOWorld_unfusedWorldExcept
      lpRun.program.functions hLibExc hSkipIO hCut.ixvmIOWorld
  hReaders := by
    obtain ⟨_, lpRun', _, hPre', _, _, hNdRun, _, _, _⟩ := hCut.fusedHyps
    rw [hPre, Option.some.injEq] at hPre'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFused hCut)
    obtain ⟨_, _, _, _, _, _, hR1, hR2, hR3, hR4, hR5, hR6, _⟩ :=
      hCut.paramsHyps _ hDescEq _ hRootEq lpRun hPre
    exact IxCC.AiurBackend.IxVMCertChain.paramsReadersWorld_unfusedWorldExcept
      l.prepared.environment.source hNdRun hR1 hR2 hR3 hR4 hR5 hR6
  hParamsEntry := by
    obtain ⟨_, lpRun', _, hPre', _, _, hNdRun, _, _, _⟩ := hCut.fusedHyps
    rw [hPre, Option.some.injEq] at hPre'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFused hCut)
    obtain ⟨_, _, _, _, _, hEntryMem, _⟩ := hCut.paramsHyps _ hDescEq _ hRootEq lpRun hPre
    exact IxCC.AiurBackend.InlineFuseProof.overlayWorld_hasFns
      (IxCC.AiurBackend.InlineFuseDriverBridge.stripProgAndSkipWorld [l.entry]
        l.prepared.environment.source.world)
      hNdRun _ hEntryMem
  hEntryTransferN := fun depth d h' ev => by
    obtain ⟨_, lpRun', _, hPre', _, _, _, _, hDynDrv, hU32Spec⟩ := hCut.fusedHyps
    rw [hPre, Option.some.injEq] at hPre'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFused hCut)
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    obtain ⟨_, _, _, _, _, hEntryMem, _, _, _, _, _, _, hAliasFn⟩ :=
      hCut.paramsHyps _ hDescEq _ hRootEq lpRun hPre
    have hAlias := hAliasFn spec hAliasSpec
    rw [hSpecEntry] at hAlias
    obtain ⟨dAlias, hltAlias, evEntry⟩ :=
      IxCC.AiurBackend.IxVMCertChain.evalFnN_alias_step
        (by decide : paramsEntryParamNames.Nodup) hAlias ev
    simp only [hAliasSpec, hSpecEntry] at hDynDrv hU32Spec
    have htriv : ∀ p ∈ (IxCC.AiurBackend.ParamsEntry.paramsEntryFn
        (l.paramsDesc?.get (desc_isSome_of_cutFused hCut))
        (l.paramsEntryName?.getD (entryName 0))
        (funName ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFused hCut)))).params,
        IxCC.AiurBackend.InlineFuseProof.isValOkTrivial lpRun.program.enums p.2 = true := by
      intro p hp
      simp only [IxCC.AiurBackend.ParamsEntry.paramsEntryFn, List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      rfl
    have hlen : (((List.ofFn d).map Aiur.Value.field : List (Aiur.SourceValue CompiledVerifyBridge.Fp))).length =
        (IxCC.AiurBackend.ParamsEntry.paramsEntryFn
          (l.paramsDesc?.get (desc_isSome_of_cutFused hCut))
          (l.paramsEntryName?.getD (entryName 0))
          (funName ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFused hCut)))).params.length := by
      simp [IxCC.AiurBackend.ParamsEntry.paramsEntryFn, paramsEntryParamNames]
    have evBig :=
      IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_entry_backward_N
        hDynDrv hU32Spec hEntryMem htriv hlen evEntry
    exact ⟨IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth dAlias,
      h',
      by unfold IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound; omega,
      Heap.Extends.refl h', evBig⟩
  hFrontAgree := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFused hCut)
    exact frontRootAgreement_of_cd3RootAgreement
      (cd3RootAgreement_of_certifiedCutoverFusedHyps_translator hCut hDescEq hBind hRunTrans)

/-- **Certified Fused Driver-to-`CertifiedIxVMLinkedBelow` Constructor (`InlineFuse` + `DeadJpErase` + `--const-fold`):**
Builds `CertifiedIxVMLinkedBelow fr rootIdx _ 8 (15 * u32SpecDepth + 22)` directly from
`Driver.frontCertified`, `Driver.linkTypedWithEnv` with `inlineFuse := true` (and arbitrary
`constFold : Bool`), and `(evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
none expectedCertifiedRootName constFold true true).mandatoryOk = true`. -/
def certifiedIxVMLinkedBelow_of_driverCertifiedFused
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpRun, l.loweredPreFuse? = some lpRun → l.bigNatPlan.isEmpty = false →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
          l.prepared.environment.source.world lpRun.program.functions)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedIxVMLinkedBelow fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) :=
  let hCut := certifiedCutoverChecks_fused_implies_hyps l fuelEraseMin rootIdx (some fr) constFold hGate
  let hRaw : l.loweredRaw? = some (l.loweredRaw?.get (loweredRaw_isSome_of_cutFused hCut)) :=
    option_get_eq_some_cdb (loweredRaw_isSome_of_cutFused hCut)
  let hPre : l.loweredPreFuse? = some (l.loweredPreFuse?.get (loweredPreFuse_isSome_of_cutFused hCut)) :=
    option_get_eq_some_cdb (loweredPreFuse_isSome_of_cutFused hCut)
  let hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.loweredRaw?.get (loweredRaw_isSome_of_cutFused hCut), l.bigNatPlan) := by
    obtain ⟨_, lpOrig, hRaw', hlow'⟩ := linkTypedWithEnv_certified_low_opt hLinkDrv
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact hlow'
  certifiedIxVMLinkedBelow_of_certifiedCutoverFused l fr fuelEraseMin rootIdx constFold hCut
    hRaw hPre hlow (frontCertified_runFir hFrontDrv) hBind hRunTrans (hBound _ hPre)

/-- **Zero-`hBound` Certified Fused Cutover-to-`CertifiedIxVMLinkedBelow` Constructor:**
Discharges `BigBoundHookBelow` on
`unfusedWorldExcept [l.entry] l.prepared.environment.source.world lpRun.program.functions`
completely from `CertifiedBindings23Cert` and the decidable forwarding-stub check
`checkCertifiedBindings23EntryStubs lpRun.program.functions c23.bindings23 = true`. -/
def certifiedIxVMLinkedBelow_of_certifiedCutoverFused_cert23
    (l : TypedLinked) (fr : Front) (fuelEraseMin rootIdx : Nat) (constFold : Bool)
    (hCut : CertifiedCutoverFusedHyps l fuelEraseMin rootIdx (some fr) constFold)
    {lpOrig lpRun : LoweredProgram}
    (hRaw : l.loweredRaw? = some lpOrig)
    (hPre : l.loweredPreFuse? = some lpRun)
    (hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hStubs : IxCC.AiurBackend.CertifiedBindings23.checkCertifiedBindings23EntryStubs
      lpRun.program.functions c23.bindings23 = true) :
    CertifiedIxVMLinkedBelow fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) :=
  certifiedIxVMLinkedBelow_of_certifiedCutoverFused l fr fuelEraseMin rootIdx constFold hCut
    hRaw hPre hlow hFront hBind hRunTrans fun _ => by
      obtain ⟨_, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
      have hLibExc := hCut.libNoProgExcept
      simp only [hAliasSpec, hSpecEntry] at hLibExc
      exact certifiedBindings23_bigBoundHookBelow_unfusedWorldExcept_of_check_subset
        hLibExc c23 hBindFids hStubs

/-- **Zero-`hBound` Certified Fused Driver-to-`CertifiedIxVMLinkedBelow` Constructor (`InlineFuse` + `DeadJpErase` + `--const-fold`):**
Builds `CertifiedIxVMLinkedBelow fr rootIdx _ 8 (15 * u32SpecDepth + 22)` directly from
`Driver.frontCertified`, `Driver.linkTypedWithEnv` (`inlineFuse := true`, `constFold : Bool`),
`(evaluateCertifiedCutoverChecks ... constFold true true).mandatoryOk = true`,
`CertifiedBindings23Cert`, and the decidable stub check on `l.loweredPreFuse?`, leaving zero open
`hBound`, `hLow`, `hRaw`, `hPre`, or `hEntryTransfer` hypotheses. -/
def certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hStubs : (l.loweredPreFuse?.map fun lpRun =>
      IxCC.AiurBackend.CertifiedBindings23.checkCertifiedBindings23EntryStubs
        lpRun.program.functions c23.bindings23) = some true) :
    CertifiedIxVMLinkedBelow fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) :=
  let hCut := certifiedCutoverChecks_fused_implies_hyps l fuelEraseMin rootIdx (some fr) constFold hGate
  let hRaw : l.loweredRaw? = some (l.loweredRaw?.get (loweredRaw_isSome_of_cutFused hCut)) :=
    option_get_eq_some_cdb (loweredRaw_isSome_of_cutFused hCut)
  let hPre : l.loweredPreFuse? = some (l.loweredPreFuse?.get (loweredPreFuse_isSome_of_cutFused hCut)) :=
    option_get_eq_some_cdb (loweredPreFuse_isSome_of_cutFused hCut)
  let hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.loweredRaw?.get (loweredRaw_isSome_of_cutFused hCut), l.bigNatPlan) := by
    obtain ⟨_, lpOrig, hRaw', hlow'⟩ := linkTypedWithEnv_certified_low_opt hLinkDrv
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact hlow'
  let hStubsPre :
      IxCC.AiurBackend.CertifiedBindings23.checkCertifiedBindings23EntryStubs
        (l.loweredPreFuse?.get (loweredPreFuse_isSome_of_cutFused hCut)).program.functions
        c23.bindings23 = true := by
    rw [hPre] at hStubs
    exact Option.some.inj hStubs
  certifiedIxVMLinkedBelow_of_certifiedCutoverFused_cert23 l fr fuelEraseMin rootIdx constFold hCut
    hRaw hPre hlow (frontCertified_runFir hFrontDrv) hBind hRunTrans c23 hBindFids hStubsPre

/-- **Certified Driver-to-`CertifiedIxVMLinkedBelow` Constructor:**
Directly builds `CertifiedIxVMLinkedBelow` from `Driver.frontCertified`, `Driver.linkTypedWithEnv`,
`(evaluateCertifiedCutoverChecks ...).mandatoryOk = true`, `Translate.checkTranslatorBinding`,
`hRunTrans`, and `CertifiedBindings23Cert` — with ZERO `lpOrig`/`hRaw`/`hlow`/`hFront` arguments. -/
def certifiedIxVMLinkedBelow_of_driverCertified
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
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst) :
    CertifiedIxVMLinkedBelow fr rootIdx (fun d => (List.ofFn d).map .field) :=
  let hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hGate
  let hRaw : l.loweredRaw? = some (l.loweredRaw?.get (loweredRaw_isSome_of_cut hCut)) :=
    option_get_eq_some_cdb (loweredRaw_isSome_of_cut hCut)
  let hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.loweredRaw?.get (loweredRaw_isSome_of_cut hCut), l.bigNatPlan) := by
    obtain ⟨_, lpOrig, hRaw', hlow'⟩ := linkTypedWithEnv_certified_low hLinkDrv
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact hlow'
  certifiedIxVMLinkedBelow_of_certifiedCutover l fr fuelEraseMin rootIdx hCut hRaw hlow
    (frontCertified_runFir hFrontDrv) hBind hRunTrans c23 hBindFids

/-- Automatic `BigPtrEqClockBudgetRelative` discharge from `mandatoryOk = true` +
`checkActivePtrEqCtorBounded = true` on `functionsOnly l.firWork`. -/
theorem bigPtrEqClockBudgetRelative_of_cutover_checkActivePtrEq
    {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true) :
    BigPtrEqClockBudgetRelative (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) := by
  have hCut := certifiedCutoverChecks_implies_hyps l fuelEraseMin false rootIdx (some fr) hGate
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  have hBCLow := (hCut.paramsHyps desc hDesc root hRoot).2.2.1
  exact bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
    (bigCoreProgram_checked hBCLow) hPtrEq

private theorem strictOk_parts_cdb {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true := by
  unfold CertifiedCutoverReport.strictOk at hStrict
  simp only [Bool.and_eq_true] at hStrict
  obtain ⟨⟨hMand, hPtrB⟩, _⟩ := hStrict
  unfold evaluateCertifiedCutoverChecks at hPtrB
  dsimp only at hPtrB
  simp only [Bool.and_eq_true] at hPtrB
  exact ⟨hMand, hPtrB.2⟩

/-- Automatic `BigPtrEqClockBudgetRelative` discharge for unfused optimized (`DeadJpErase` +
optional `--const-fold`) certified cutover builds from `mandatoryOk = true` +
`checkActivePtrEqCtorBounded = true`. -/
theorem bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq
    {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front} {constFold : Bool}
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true) :
    BigPtrEqClockBudgetRelative (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) := by
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  have hBCLow := (hCut.paramsHyps desc hDesc root hRoot).2.2.1
  exact bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
    (bigCoreProgram_checked hBCLow) hPtrEq

/-- Split `strictOk = true` for an unfused optimized (`DeadJpErase` + optional `--const-fold`)
certified cutover report into `mandatoryOk = true` and `checkActivePtrEqCtorBounded = true`. -/
theorem strictOk_parts_opt_cdb {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true := by
  unfold CertifiedCutoverReport.strictOk at hStrict
  simp only [Bool.and_eq_true] at hStrict
  obtain ⟨⟨hMand, hPtrB⟩, _⟩ := hStrict
  unfold evaluateCertifiedCutoverChecks at hPtrB
  dsimp only at hPtrB
  simp only [Bool.and_eq_true] at hPtrB
  exact ⟨hMand, hPtrB.2⟩

/-- Automatic `BigPtrEqClockBudgetRelative` discharge for fused (`InlineFuse` + `DeadJpErase` +
`--const-fold`) certified cutover builds from `mandatoryOk = true` + `checkActivePtrEqCtorBounded = true`. -/
theorem bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq
    {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front} {constFold : Bool}
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true) :
    BigPtrEqClockBudgetRelative (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) := by
  have hCut := certifiedCutoverChecks_fused_implies_hyps l fuelEraseMin rootIdx (some fr) constFold hGate
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  obtain ⟨_, lpRun, _, hPre, _⟩ := hCut.fusedHyps
  have hBCLow := (hCut.paramsHyps desc hDesc root hRoot lpRun hPre).2.2.1
  exact bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
    (bigCoreProgram_checked hBCLow) hPtrEq

/-- Split `strictOk = true` for a fused (`InlineFuse` + `DeadJpErase` + `--const-fold`) certified
cutover report into `mandatoryOk = true` and `checkActivePtrEqCtorBounded = true`. -/
theorem strictOk_parts_fused_cdb {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true := by
  unfold CertifiedCutoverReport.strictOk at hStrict
  simp only [Bool.and_eq_true] at hStrict
  obtain ⟨⟨hMand, hPtrB⟩, _⟩ := hStrict
  unfold evaluateCertifiedCutoverChecks at hPtrB
  dsimp only at hPtrB
  simp only [Bool.and_eq_true] at hPtrB
  exact ⟨hMand, hPtrB.2⟩

/-! ## Section 2: Driver-Certified End-to-End Classical Byte-ROM Soundness (Single-Run & Two-Run) -/

/-- **Driver-Certified Single-Run End-to-End Compiled IxVM Soundness (124-Bit Classical Byte-ROM):**
Composes `Driver.frontCertified`, `Driver.linkTypedWithEnv`,
`(evaluateCertifiedCutoverChecks ...).mandatoryOk = true`, `checkActivePtrEqCtorBounded`,
`Translate.checkTranslatorBinding`, `CertifiedBindings23Cert`, static `checkStaticHfuelParametric`,
`.ixa`/VK pinning (`ixvmClaimLength = 10`), and CertiFRI's classical byte-ROM tight bound directly
into `IxVMCompiledConclusion V d` — with **ZERO** open `hGate`, `hLow`, `hDesc`, `hClean`,
`hIxIO`, `hReaders`, `hParamsEntry`, `hEntryTransfer`, `hBound`, `hbud`, or `hDepth` hypotheses. -/
theorem compiled_ixvm_driver_single_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_certified_fields16_single_run_soundness_bounded V
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Driver-Certified Two-Run End-to-End Compiled IxVM Soundness (123-Bit Classical Byte-ROM + `ModulesArtifact`):**
Composes `Driver.frontCertified`, `Driver.linkTypedWithEnv` (automatically discharging
`l.prepared.entries = [l.entry]` and `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`),
`mandatoryOk`, `checkActivePtrEqCtorBounded`, `CertifiedBindings23Cert`, `.ixa`/VK pinning, and
CertiFRI's classical byte-ROM `twoBatchExperiment` directly into `IxVMTwoRunConclusion V dA dB`. -/
theorem compiled_ixvm_driver_two_run_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_soundness_bounded V
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Strict-Gate Single-Run Driver Soundness:**
Accepts `(evaluateCertifiedCutoverChecks ...).strictOk = true` directly (discharging both
`mandatoryOk` and `checkActivePtrEqCtorBounded` in one boolean gate). -/
theorem compiled_ixvm_driver_single_run_soundness_strict (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_driver_single_run_soundness V hFrontDrv hLinkDrv
    (strictOk_parts_opt_cdb hStrict).1 (strictOk_parts_opt_cdb hStrict).2
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Strict-Gate Two-Run Driver Soundness (`ModulesArtifact` + `twoBatchExperiment`):**
Accepts `(evaluateCertifiedCutoverChecks ...).strictOk = true` directly. -/
theorem compiled_ixvm_driver_two_run_soundness_strict (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_driver_two_run_soundness V hFrontDrv hLinkDrv
    (strictOk_parts_opt_cdb hStrict).1 (strictOk_parts_opt_cdb hStrict).2
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    hDepthCap hHfuel hbl hqn hqpow s₀

/-- **`checkStaticHfuel55` Single-Run Driver Soundness Corollary:**
Automatically discharges `hDepthCap` and `hHfuel` from `checkStaticHfuel55 false ... = true` and
`2^55 + 1 ≤ maxDepth` (satisfied immediately at `maxDepth = natLimit = 2^56`). -/
theorem compiled_ixvm_driver_single_run_soundness_hfuel55 (V : Type w) [Ix.Kernel.SetTheory V]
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
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName false true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth)
    (hHfuel55 :
      checkStaticHfuel55 false fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth 0
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_certified_fields16_single_run_soundness_hfuel55 V
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hMaxDepth hHfuel55 hbl hqn hqpow s₀

/-- **`checkStaticHfuel55` Two-Run Driver Soundness Corollary (`ModulesArtifact` + `twoBatchExperiment`).** -/
theorem compiled_ixvm_driver_two_run_soundness_hfuel55 (V : Type w) [Ix.Kernel.SetTheory V]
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
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName false true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
    (hMaxDepth : 2 ^ 55 + 1 ≤ maxDepth)
    (hHfuel55 :
      checkStaticHfuel55 false fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth 0
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) false hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_soundness_hfuel55 V
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hMaxDepth hHfuel55 hbl hqn hqpow s₀

/-! ## Section 3: Driver-Certified Probabilistic Random-Oracle `VSet.{u}` `no-False` Headlines -/

/-- **Driver-Certified Probabilistic Single-Run `no-False` Headline (`VSet.{u}`):**
Under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`, bounds the probability that a bounded-query
classical byte-ROM adversary produces an accepted proof of ANY self-contained `False`-typed
`Check` claim under the driver-compiled pinned IxVM VK without triggering a run-tied BLAKE3
collision (or channel-7 advice remap) by `min 1 (tightBound ...)`. -/
theorem compiled_ixvm_driver_single_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_certified_fields16_single_run_no_False_prob hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Strict-Gate Driver-Certified Probabilistic Single-Run `no-False` Headline (`VSet.{u}`).** -/
theorem compiled_ixvm_driver_single_run_no_False_prob_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_driver_single_run_no_False_prob hΩ hFrontDrv hLinkDrv
    (strictOk_parts_opt_cdb hStrict).1 (strictOk_parts_opt_cdb hStrict).2
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Driver-Certified Probabilistic Two-Run `no-False` Headline (`VSet.{u}` + `ModulesArtifact`):**
Composes `Driver.frontCertified`, `Driver.linkTypedWithEnv`, `mandatoryOk`, `checkActivePtrEqCtorBounded`,
`CertifiedBindings23Cert`, `Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)`, `.ixa`/VK pinning,
and `twoBatchExperiment` under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem compiled_ixvm_driver_two_run_no_False_prob
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_no_False_prob hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Strict-Gate Driver-Certified Probabilistic Two-Run `no-False` Headline (`VSet.{u}` + `ModulesArtifact`).** -/
theorem compiled_ixvm_driver_two_run_no_False_prob_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_driver_two_run_no_False_prob hΩ hFrontDrv hLinkDrv
    (strictOk_parts_opt_cdb hStrict).1 (strictOk_parts_opt_cdb hStrict).2
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    hDepthCap hHfuel hbl hqn hqpow s₀

/-! ## Section 3b: Parametric `rowCap ≤ 2^39` Driver-Certified End-to-End Headlines (`#17 P1 #1`) -/

/-- **Parametric `rowCap` Driver-Certified Single-Run Soundness:**
Parameterizes `compiled_ixvm_driver_single_run_soundness` by any verifier-enforced
`rowCap ≤ 2^39` (`AcceptedBatchInWithCap rowCap`), allowing direct instantiation on the shipped
`2^55`-fuel / `rowCap = 2^30` IxVM artifact. -/
theorem compiled_ixvm_driver_single_run_soundness_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_certified_fields16_single_run_soundness_bounded_withCap V
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Strict-Gate Single-Run Driver Soundness.** -/
theorem compiled_ixvm_driver_single_run_soundness_strict_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_driver_single_run_soundness_withCap V hFrontDrv hLinkDrv
    (strictOk_parts_opt_cdb hStrict).1 (strictOk_parts_opt_cdb hStrict).2
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Driver-Certified Two-Run Soundness (`ModulesArtifact`).** -/
theorem compiled_ixvm_driver_two_run_soundness_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_soundness_bounded_withCap V
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Strict-Gate Two-Run Driver Soundness (`ModulesArtifact`).** -/
theorem compiled_ixvm_driver_two_run_soundness_strict_withCap (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_driver_two_run_soundness_withCap V hFrontDrv hLinkDrv
    (strictOk_parts_opt_cdb hStrict).1 (strictOk_parts_opt_cdb hStrict).2
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Driver-Certified Single-Run `no-False` Soundness (`VSet.{u}`).** -/
theorem compiled_ixvm_driver_single_run_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_certified_fields16_single_run_no_False_prob_withCap hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Strict-Gate Single-Run Driver `no-False` Soundness (`VSet.{u}`).** -/
theorem compiled_ixvm_driver_single_run_no_False_prob_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_driver_single_run_no_False_prob_withCap hΩ hFrontDrv hLinkDrv
    (strictOk_parts_opt_cdb hStrict).1 (strictOk_parts_opt_cdb hStrict).2
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Driver-Certified Two-Run `no-False` Soundness (`VSet.{u}`).** -/
theorem compiled_ixvm_driver_two_run_no_False_prob_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_no_False_prob_withCap hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Strict-Gate Two-Run Driver `no-False` Soundness (`VSet.{u}`).** -/
theorem compiled_ixvm_driver_two_run_no_False_prob_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseCheckClaimFor dA refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   IxVMNoFalseRunCollision dA refClaim refRoleBytes refConstBytes))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_driver_two_run_no_False_prob_withCap hΩ hFrontDrv hLinkDrv
    (strictOk_parts_opt_cdb hStrict).1 (strictOk_parts_opt_cdb hStrict).2
    hBind hRunTrans c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
    hDepthCap hHfuel hbl hqn hqpow s₀

/-! ## Section 3c: Strict-Gate Driver-Certified `CheckEnv` & True Two-Run `Binding + Check` / `Binding + CheckEnv` `no-False` Headlines -/

/-- **Strict-Gate Driver-Certified Probabilistic Single-Run `CheckEnv` `no-False` Headline
(`VSet.{u}`, `rowCap = 2^39`):**
Zero `hDepth`, zero `hbud`, zero `hentries`, zero `hEntryTransfer`, zero `ModelAdviceRemapsAddr`. -/
theorem compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hGate := (strictOk_parts_opt_cdb hStrict).1
  have hPtrEq := (strictOk_parts_opt_cdb hStrict).2
  exact compiled_ixvm_certified_fields16_single_run_checkEnv_no_False_prob hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Strict-Gate Driver-Certified Probabilistic Single-Run `CheckEnv`
`no-False` Headline (`VSet.{u}`):**
Zero `hDepth`, zero `hbud`, zero `hentries`, zero `hEntryTransfer`, zero `ModelAdviceRemapsAddr`. -/
theorem compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hGate := (strictOk_parts_opt_cdb hStrict).1
  have hPtrEq := (strictOk_parts_opt_cdb hStrict).2
  exact compiled_ixvm_certified_fields16_single_run_checkEnv_no_False_prob_withCap hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Strict-Gate Driver-Certified Probabilistic True Two-Run `Binding + Check` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `rowCap = 2^39`):**
Zero `hDepth`, zero `hbud`, zero `hentries`, zero `hEntryTransfer`, zero `ModelAdviceRemapsAddr`. -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hGate := (strictOk_parts_opt_cdb hStrict).1
  have hPtrEq := (strictOk_parts_opt_cdb hStrict).2
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Strict-Gate Driver-Certified Probabilistic True Two-Run `Binding + Check`
`no-False` Headline (`VSet.{u}` + `ModulesArtifact`):**
Zero `hDepth`, zero `hbud`, zero `hentries`, zero `hEntryTransfer`, zero `ModelAdviceRemapsAddr`. -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hGate := (strictOk_parts_opt_cdb hStrict).1
  have hPtrEq := (strictOk_parts_opt_cdb hStrict).2
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Strict-Gate Driver-Certified Probabilistic True Two-Run `Binding + CheckEnv` `no-False`
Headline (`VSet.{u}` + `ModulesArtifact`, `rowCap = 2^39`):**
Zero `hDepth`, zero `hbud`, zero `hentries`, zero `hEntryTransfer`, zero `ModelAdviceRemapsAddr`. -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchIn key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchIn key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hGate := (strictOk_parts_opt_cdb hStrict).1
  have hPtrEq := (strictOk_parts_opt_cdb hStrict).2
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Parametric `rowCap` Strict-Gate Driver-Certified Probabilistic True Two-Run
`Binding + CheckEnv` `no-False` Headline (`VSet.{u}` + `ModulesArtifact`):**
Zero `hDepth`, zero `hbud`, zero `hentries`, zero `hEntryTransfer`, zero `ModelAdviceRemapsAddr`. -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hGate := (strictOk_parts_opt_cdb hStrict).1
  have hPtrEq := (strictOk_parts_opt_cdb hStrict).2
  have hCut := certifiedCutoverChecks_opt_implies_hyps l fuelEraseMin false rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedOpt hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- Concrete shipped-artifact `hHfuel` / `hDepthCap` instantiation witness at `rowCap = 2^30`,
`inlinedFnCount = 3394`, `maxExpandDepth = 5`, `bindSlope = 63`, `bindSlack = 256`,
`fuelEraseMin = 2^55`, `maxDepth = 2^56`. -/
theorem shipped_ixvm_driver_rowCap_2p30_hfuel_2p55_ok :
    2 ^ 30 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
    groupedCallDepth (2 ^ 30) 3394 5 ≤ 2 ^ 56 ∧
    checkStaticHfuelParametric false (2 ^ 30) (2 ^ 55) 3394 5 63 256 0 0 0 0 = true := by
  decide

/-- Concrete shipped-artifact `hHfuel` instantiation witness at the default `rowCap = 2^39`,
`inlinedFnCount = 3394`, `maxExpandDepth = 5`, `bindSlope = 63`, `bindSlack = 256`,
and `fuelEraseMin = 2^61`. -/
theorem shipped_ixvm_driver_rowCap_2p39_hfuel_2p61_ok :
    IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric
      false (2 ^ 39) (2 ^ 61) 3394 5 63 256 0 0 0 0 = true := by
  decide

/-- Live rotated v0.6 (`B2M16`) shipped `ixvm-c` driver parameter witness (`tools/ixvm-c.pin.json`):
verifies with `by decide` at the exact rotated live constants (`inlineFuse = true`, `u32D = 16`,
`constFold = true`, `inlinedFnCount = 2335`, `maxExpandDepth = 3`, `bindSlope = 63`,
`bindSlack = 256`, `ptrSlope = 1`, `ptrSlack = 54`, `romDepth = 36338859297996800`,
`romDepthPerRow = 66100`, `rowCap = 2^39`, `fuelEraseMin = 2^62 - 1`). -/
theorem shipped_ixvm_c_driver_opt_ok :
    2 ^ 39 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
    groupedCallDepth (2 ^ 39) 1706 5 ≤ 2 ^ 56 ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 1706 5 true 16 = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkRomDepthPerRow (2 ^ 39) 1 29279994647674880 (some 53260) = true ∧
    checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54 29279994647674880 16 true = true := by
  decide

/-- Live rotated v0.6 (`B2M16`) shipped fused `ixvm-c` driver parameter witness (`tools/ixvm-c.pin.json`):
explicitly verifies the live fused `inlineFuse = true, u32D = 16, fuelEraseMin = 2^62 - 1,
inlinedFnCount = 1706, maxExpandDepth = 5, romDepth = 29279994647674880, romDepthPerRow = 53260`
`8×` depth bound (`inlineFuseDepthBound 16 (groupedCallDepth ...) ≤ 2^56`), fused and unfused
`checkStaticHfuelParametric`, and `checkRomDepthPerRow` by kernel `decide`. -/
theorem shipped_ixvm_c_driver_fused_ok :
    2 ^ 39 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth (2 ^ 39) 1706 5) ≤ 2 ^ 56 ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 1706 5 true 16 = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkRomDepthPerRow (2 ^ 39) 1 29279994647674880 (some 53260) = true ∧
    checkStaticHfuelParametric true (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54 29279994647674880 16 true = true ∧
    checkStaticHfuelParametric false (2 ^ 39) (2 ^ 62 - 1) 1706 5 63 256 1 54 29279994647674880 0 true = true := by
  decide

/-! ## Section 3b: Certified Fused (`InlineFuse` + `DeadJpErase` + `--const-fold`) Driver Headlines -/

/-- **Certified Fused Parametric `rowCap` Driver-to-End-to-End Single-Run Soundness (16-Field ABI):**
Composes `Driver.frontCertified`, `Driver.linkTypedWithEnv` (`inlineFuse := true`, `deadJpErase := true`,
arbitrary `constFold : Bool`), `(evaluateCertifiedCutoverChecks ... constFold true true).strictOk = true`,
`CertifiedBindings23Cert`, decidable forwarding-stub check `checkCertifiedBindings23EntryStubs`,
the `8×` `InlineFuse` depth cap (`u32D = u32SpecDepth = 16`), and `checkStaticHfuelParametric` into
single-run byte-ROM cryptographic soundness with verifier-enforced `AcceptedBatchInWithCap rowCap`. -/
theorem compiled_ixvm_driver_fields16_withCap_fused (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hStubs : (l.loweredPreFuse?.map fun lpRun =>
      IxCC.AiurBackend.CertifiedBindings23.checkCertifiedBindings23EntryStubs
        lpRun.program.functions c23.bindings23) = some true)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hGate := (strictOk_parts_fused_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fused_cdb hStrict).2
  exact compiled_ixvm_certified_fields16_withCap_fused V
    (certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23
      hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids hStubs)
    (bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Certified Fused Parametric `rowCap` Driver-to-End-to-End Two-Run Soundness (16-Field ABI + `ModulesArtifact`):**
Full driver-certified two-run cryptographic soundness for `--preset ixvm` (`inlineFuse := true`,
`deadJpErase := true`, arbitrary `constFold : Bool`, `u32D = 16`, `AcceptedBatchInWithCap rowCap`),
leaving zero open `hBound`, `hEntryTransfer`, `hbud`, `hentries`, or `hDepth` obligations. -/
theorem compiled_ixvm_driver_two_run_soundness_withCap_fused (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hStubs : (l.loweredPreFuse?.map fun lpRun =>
      IxCC.AiurBackend.CertifiedBindings23.checkCertifiedBindings23EntryStubs
        lpRun.program.functions c23.bindings23) = some true)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hGate := (strictOk_parts_fused_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fused_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fused_implies_hyps l fuelEraseMin rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_two_run_soundness_withCap_fused V
    (certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23
      hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids hStubs)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Certified Fused Parametric `rowCap` Driver Two-Run `Binding + Check` `no-False` Headline
(`VSet.{u}` + `ModulesArtifact`).** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap_fused
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hStubs : (l.loweredPreFuse?.map fun lpRun =>
      IxCC.AiurBackend.CertifiedBindings23.checkCertifiedBindings23EntryStubs
        lpRun.program.functions c23.bindings23) = some true)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hGate := (strictOk_parts_fused_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fused_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fused_implies_hyps l fuelEraseMin rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_binding_check_no_False_prob_withCap_fused hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23
      hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids hStubs)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Certified Fused Parametric `rowCap` Driver Two-Run `Binding + CheckEnv` `no-False` Headline
(`VSet.{u}` + `ModulesArtifact`).** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap_fused
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
    (hStubs : (l.loweredPreFuse?.map fun lpRun =>
      IxCC.AiurBackend.CertifiedBindings23.checkCertifiedBindings23EntryStubs
        lpRun.program.functions c23.bindings23) = some true)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hGate := (strictOk_parts_fused_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fused_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fused_implies_hyps l fuelEraseMin rootIdx (some fr) constFold hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  exact compiled_ixvm_certified_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fused hΩ
    (certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23
      hFrontDrv hLinkDrv hGate hBind hRunTrans c23 hBindFids hStubs)
    hentries
    (bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq hGate hPtrEq)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- Concrete shipped-artifact witness for certified fused `--preset ixvm` (`rowCap = 2^37`,
`fuelEraseMin = 2^61`, `u32D = 16`, `constFold = true`, `inlinedFnCount = 3394`,
`maxExpandDepth = 5`, `bindSlope = 63`, `bindSlack = 256`). -/
theorem shipped_ixvm_driver_fused_rowCap_2p37_hfuel_2p61_ok :
    2 ^ 37 ≤ Ix.Cert.MultiStark.MAX_BATCH_ROWS ∧
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth (2 ^ 37) 3394 5) ≤ 2 ^ 56 ∧
    checkStaticHfuelParametric true (2 ^ 37) (2 ^ 61) 3394 5 63 256 0 0 0
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth true = true ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 39) 3394 5 true 16 = false ∧
    IxCC.AiurBackend.CertifiedBuild.checkGroupedCallDepthCap (2 ^ 37) 3394 5 true 15 = false := by
  decide

/-! ## Section 3b: Stage-A Zero-Copy `Bytes::Stream` Certified Driver-to-End-to-End Bridge -/

section StageAStream

/-- Any `Driver.linkTypedWithEnv` (`streamElim = true`) result whose entry is selected has
`l.prepared.entries = [l.entry]`. -/
theorem linkTypedWithEnv_stream_prepared_entries_eq
    {env? : Option IxCC.Ixon.V3.Env} {src : IxCC.Src.Program} {P : Program} {i : Nat}
    {sched : CircuitSchedule} {inlineFuse partialEval fieldLower : Bool}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted certifiedLink paramsEntry : Bool}
    {l : TypedLinked}
    (hLink : linkTypedWithEnv env? src P i sched inlineFuse partialEval fieldLower compression
      fuelErase fuelEraseMin deadFieldErase constFold partialEvalTargeted
      certifiedLink paramsEntry true profileRows = .ok l)
    (hSel : ∃ sel, l.prepared.find? l.entry = some sel ∧ sel.resolved.name = l.entry) :
    l.prepared.entries = [l.entry] := by
  unfold linkTypedWithEnv at hLink
  obtain ⟨res, _, h1⟩ := except_bind_ok_cdb hLink
  obtain ⟨prepared, hPrep, hRet⟩ := except_bind_ok_cdb h1
  change Except.ok _ = Except.ok l at hRet
  have hlEq := Except.ok.inj hRet
  subst hlEq
  obtain ⟨s, hsEq⟩ := prepare_singleton_selections_cdb hPrep
  obtain ⟨sel, hfind, hname⟩ := hSel
  have hmem : sel ∈ prepared.selections := by
    simp only [Aiur.Modules.Prepared.find?, List.find?_eq_some_iff_append] at hfind
    rcases hfind with ⟨_, as, bs, hEq, _⟩
    rw [hEq]
    exact List.mem_append_right _ List.mem_cons_self
  rw [hsEq, List.mem_singleton] at hmem
  subst hmem
  simp only [Aiur.Modules.Prepared.entries, hsEq, List.map_singleton, hname]

/-- **Stage-A `BigBoundHookBelow` + `DeadJpErase` + `ConstFoldStep` + `FirChain` Bridge
(`+0` depth slack, `+0` ROM slack):**
Mirror of `CompiledVerifyBridge.paramsEntry_backward_big_bound_constFold_firChain_below` for
Stage-A zero-copy `Bytes::Stream` entry (`paramsEntryStreamBody` on `wOpt` lifted to `wOrig`
via `StreamElimBridge.evalFnN_root_paramsStream_backward_N`). -/
theorem paramsEntryStream_backward_big_bound_constFold_firChain_below_guarded {F : Type}
    [Field F] [DecidableEq F]
    {P0 P1 P2 P3 PSplit PBase P4 : Program}
    {fplan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel firMinFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 PSplit fplan firMinFuel isDead origOf)
    (hdj : IxCC.AiurBackend.FirPassCompose.DeadJpStep PSplit PBase)
    {cert : IxCC.Fir.Shape.ShapeCert} {cf : Bool}
    (hcf : IxCC.AiurBackend.ConstFoldProof.ConstFoldStep PBase P4 cert cf)
    (hslack : minFuel + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf ≤ firMinFuel)
    {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : IxCC.AiurBackend.BigNatLower.BigNatPlan}
    {boundFids : List FunId} {closed extSet : List String}
    {wOpt wOrig : World F}
    (fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F)
    (lw : BigLoweredWorld (functionsOnly P4) cert sched lp bigPlan wOrig boundFids)
    (hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram (functionsOnly P4) cert bigPlan = true)
    (hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld wOpt)
    {root : FunId} {fd : Fun}
    (hfun : (functionsOnly P4).fun? root = some fd)
    (hsz : root < (functionsOnly P4).size)
    (hplan : fplan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc)
    (hdesc : desc.matches (functionsOnly P4) cert root = true)
    (hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean (functionsOnly P4) cert bigPlan desc root = true)
    (hBridge : IxCC.AiurBackend.StreamElimBridge.StreamWorldBridgeN lp.program desc.byteListDesc
      closed (boundFids.map funName) extSet wOpt wOrig)
    (hDescEnums : IxCC.AiurBackend.StreamElimBridge.checkParamsDescEnums lp.program.enums desc = true)
    (hRootSig : IxCC.AiurBackend.StreamElimBridge.checkRootStreamSig lp desc
      (boundFids.map funName) (funName root) = true)
    {entryName : String}
    (hentry : IxCC.AiurBackend.Gadgets.WorldHasFn wOpt entryName paramsEntryParamNames
      (IxCC.AiurBackend.Lower.qualifyExprF F
        (IxCC.AiurBackend.ParamsEntry.paramsEntryStreamBody desc (funName root))))
    (hreaders : IxCC.AiurBackend.ParamsEntry.ParamsStreamReadersWorld wOpt desc)
    {depth bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat} {ds : List F}
    {h' : Heap F}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly P4) cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      IxCC.AiurBackend.BigNatWholeProof.GuardedHookBelow (functionsOnly P4) cert bigPlan wOrig
        boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hDepthCap : depth ≤ maxDepth)
    (hcap : ∀ (hOrig' : Heap F),
      IxCC.AiurBackend.StreamElimBridge.ShadowHeap desc.byteListDesc h' hOrig' →
      ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue F),
        (IxCC.AiurBackend.BigNatWholeProof.bigFast (functionsOnly P4) cert).isPtrData dId = true →
        IxCC.AiurBackend.BigNatWholeProof.BTVR (functionsOnly P4) cert bigPlan
          (IxCC.AiurBackend.BigNatWholeProof.bigFast (functionsOnly P4) cert) hOrig'
          (.base (.data dId)) v w →
        IxCC.AiurBackend.BigNatWholeProof.firValCtorDepth v ≤ valCap)
    (ev : IxCC.AiurBackend.Backward.EvalFnN wOpt depth entryName
      (ds.map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams)
      (d : IxCCAiur.IxVM.Wire.Addr64) (k : Nat),
      k ≤ firMinFuel ∧
      ds = IxCC.AiurBackend.ParamsEntry.addr64ToFields d ∧
      IxCC.AiurBackend.ParamsEntry.addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      IxCC.Fir.run P0 k root
        (IxCC.AiurBackend.ParamsEntry.firEncParams (functionsOnly P4) desc p ::
         IxCC.AiurBackend.ParamsEntry.firEncAddr64Args d) =
        .ok (.lit (.nat 1)) := by
  obtain ⟨p, d, vpOpt, hOpt1, dRoot, hlt, hds, hdLt, hKeys, hHints, hStreamRel, evRootOpt⟩ :=
    IxCC.AiurBackend.ParamsEntry.paramsEntry_stream_eval_root_N hix hreaders hentry ev
  obtain ⟨hOrig1, hOrig', vpOrig, hPRel, hsh', evRootOrig⟩ :=
    IxCC.AiurBackend.StreamElimBridge.evalFnN_root_paramsStream_backward_N
      hBridge hDescEnums hRootSig hStreamRel evRootOpt
  have hStep : ∃ k : Nat,
      k ≤ (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ∧
      IxCC.Fir.Shape.ValsOk cert IxCC.Fir.Shape.arrEnc (cert.fn root).params
        (IxCC.AiurBackend.ParamsEntry.firEncParams (functionsOnly P4) desc p ::
         IxCC.AiurBackend.ParamsEntry.firEncAddr64Args d) ∧
      IxCC.Fir.run (functionsOnly P4) k root
        (IxCC.AiurBackend.ParamsEntry.firEncParams (functionsOnly P4) desc p ::
         IxCC.AiurBackend.ParamsEntry.firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        IxCC.AiurBackend.IxVMCertChain.paramsAndDigest_to_btvrs_valsOk
          hfun hdesc hclean hKeys hHints hPRel hdLt
      have hUnbound : root ∉ boundFids := by
        obtain ⟨_, _, hName, hNot, _⟩ :=
          IxCC.AiurBackend.StreamElimBridge.checkRootStreamSig_sound hRootSig
        exact fun hm => hNot (hName.symm ▸ List.mem_map_of_mem hm)
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        IxCC.AiurBackend.BoundHookBelow.typed_backward_sound_big_bound_nonempty_relative_below_guarded
          fc lw hemp hbc hbud (hcap hOrig' hsh') (hBound hemp) (Nat.le_trans hlt hDepthCap)
          hfun hsz hUnbound (Heap.Extends.refl hOrig') hbtvrs hvalsOk evRootOrig
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) :=
        IxCC.AiurBackend.IxVMCertChain.btvr_fieldNat_eq_one fc hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤ (bindSlope + 1) * depth :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by omega, hvalsOk, hrun4⟩
    | true =>
      have hbindNil : boundFids = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        IxCC.AiurBackend.ParamsEntry.paramsAndDigest_to_tvrs_valsOk
          hfun hdesc hKeys hHints hPRel hdLt
      have hcore := IxCC.AiurBackend.BigNatWholeProof.coreProgram_of_bigCoreProgram_empty hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        IxCC.AiurBackend.TypedBackward.typed_backward_sound_bounded fc
          (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (IxCC.AiurBackend.BigNatChainBridge.bigPtrEqClockBudgetRelative_to_ptrEqClockBudget
            hbc hemp hbud (hcap hOrig' hsh'))
          htvrs hvalsOk evRootOrig
      have hv1 : v = .lit (.nat 1) :=
        IxCC.AiurBackend.IxVMCertChain.tvr_fieldNat_eq_one_cc fc hRetFn htvr
      subst hv1
      have hdLe : depth ≤ (bindSlope + 1) * depth :=
        Nat.le_mul_of_pos_left depth (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * valCap + ptrSlack ≤ Nat.max bindSlack (ptrSlope * valCap + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by omega, hvalsOk, hrun4⟩
  obtain ⟨k, hk, hvalsOk, hrun4⟩ := hStep
  have hrunBase := hcf.run_backward hvalsOk hrun4
  have hevalBase : IxCC.Fir.evalCall PBase
      (k + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf) root
      (IxCC.AiurBackend.ParamsEntry.firEncParams (functionsOnly P4) desc p ::
       IxCC.AiurBackend.ParamsEntry.firEncAddr64Args d) = .ok (.lit (.nat 1)) := by
    rw [IxCC.AiurBackend.StructuredEntry.functionsOnly,
      IxCC.AiurBackend.StructuredEntry.run_withExports] at hrunBase
    rwa [IxCC.Fir.run_eq] at hrunBase
  have hkBase : k + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf ≤ firMinFuel :=
    Nat.le_trans (Nat.add_le_add_right (hk.trans hfuel) _) hslack
  have h0 := IxCC.AiurBackend.FirPassCompose.evalCall_firChain_deadJp_lit
    hc hdj hkBase hplan hexp0 hevalBase
  exact ⟨p, d, k + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf, hkBase,
    hds, hdLt, hKeys, hHints, by rw [IxCC.Fir.run_eq]; exact h0⟩

/-- Specialization for bindings covering all inputs. -/
theorem paramsEntryStream_backward_big_bound_constFold_firChain_below {F : Type}
    [Field F] [DecidableEq F]
    {P0 P1 P2 P3 PSplit PBase P4 : Program}
    {fplan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel firMinFuel : Nat}
    {isDead : IxCC.Key.CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : IxCC.AiurBackend.FirPassCompose.FirChain P0 P1 P2 P3 PSplit fplan firMinFuel isDead origOf)
    (hdj : IxCC.AiurBackend.FirPassCompose.DeadJpStep PSplit PBase)
    {cert : IxCC.Fir.Shape.ShapeCert} {cf : Bool}
    (hcf : IxCC.AiurBackend.ConstFoldProof.ConstFoldStep PBase P4 cert cf)
    (hslack : minFuel + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack cf ≤ firMinFuel)
    {sched : CircuitSchedule} {lp : LoweredProgram} {bigPlan : IxCC.AiurBackend.BigNatLower.BigNatPlan}
    {boundFids : List FunId} {closed extSet : List String}
    {wOpt wOrig : World F}
    (fc : IxCC.AiurBackend.TypedGadgets.FieldCompatible64 F)
    (lw : BigLoweredWorld (functionsOnly P4) cert sched lp bigPlan wOrig boundFids)
    (hbc : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram (functionsOnly P4) cert bigPlan = true)
    (hix : IxCC.AiurBackend.WitnessIO.IxVMIOWorld wOpt)
    {root : FunId} {fd : Fun}
    (hfun : (functionsOnly P4).fun? root = some fd)
    (hsz : root < (functionsOnly P4).size)
    (hplan : fplan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc)
    (hdesc : desc.matches (functionsOnly P4) cert root = true)
    (hclean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean (functionsOnly P4) cert bigPlan desc root = true)
    (hBridge : IxCC.AiurBackend.StreamElimBridge.StreamWorldBridgeN lp.program desc.byteListDesc
      closed (boundFids.map funName) extSet wOpt wOrig)
    (hDescEnums : IxCC.AiurBackend.StreamElimBridge.checkParamsDescEnums lp.program.enums desc = true)
    (hRootSig : IxCC.AiurBackend.StreamElimBridge.checkRootStreamSig lp desc
      (boundFids.map funName) (funName root) = true)
    {entryName : String}
    (hentry : IxCC.AiurBackend.Gadgets.WorldHasFn wOpt entryName paramsEntryParamNames
      (IxCC.AiurBackend.Lower.qualifyExprF F
        (IxCC.AiurBackend.ParamsEntry.paramsEntryStreamBody desc (funName root))))
    (hreaders : IxCC.AiurBackend.ParamsEntry.ParamsStreamReadersWorld wOpt desc)
    {depth bindSlope bindSlack ptrSlope ptrSlack valCap maxDepth : Nat} {ds : List F}
    {h' : Heap F}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly P4) cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false →
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly P4) cert bigPlan wOrig
        boundFids (some (bindSlope, bindSlack)) maxDepth)
    (hEmpty : bigPlan.isEmpty = true → boundFids = [])
    (hDepthCap : depth ≤ maxDepth)
    (hcap : ∀ (hOrig' : Heap F),
      IxCC.AiurBackend.StreamElimBridge.ShadowHeap desc.byteListDesc h' hOrig' →
      ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue F),
        (IxCC.AiurBackend.BigNatWholeProof.bigFast (functionsOnly P4) cert).isPtrData dId = true →
        IxCC.AiurBackend.BigNatWholeProof.BTVR (functionsOnly P4) cert bigPlan
          (IxCC.AiurBackend.BigNatWholeProof.bigFast (functionsOnly P4) cert) hOrig'
          (.base (.data dId)) v w →
        IxCC.AiurBackend.BigNatWholeProof.firValCtorDepth v ≤ valCap)
    (ev : IxCC.AiurBackend.Backward.EvalFnN wOpt depth entryName
      (ds.map .field) [] (.tuple []) h')
    (hfuel :
      (bindSlope + 1) * depth + Nat.max bindSlack (ptrSlope * valCap + ptrSlack) ≤ minFuel) :
    ∃ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams)
      (d : IxCCAiur.IxVM.Wire.Addr64) (k : Nat),
      k ≤ firMinFuel ∧
      ds = IxCC.AiurBackend.ParamsEntry.addr64ToFields d ∧
      IxCC.AiurBackend.ParamsEntry.addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      IxCC.Fir.run P0 k root
        (IxCC.AiurBackend.ParamsEntry.firEncParams (functionsOnly P4) desc p ::
         IxCC.AiurBackend.ParamsEntry.firEncAddr64Args d) =
        .ok (.lit (.nat 1)) :=
  paramsEntryStream_backward_big_bound_constFold_firChain_below_guarded hc hdj hcf hslack fc lw hbc hix
    hfun hsz hplan hexp0 desc hdesc hclean hBridge hDescEnums hRootSig hentry hreaders hbud
    (fun hne => IxCC.AiurBackend.BigNatWholeProof.GuardedHookBelow.of_unrestricted (hBound hne))
    hEmpty hDepthCap hcap ev hfuel

/-- **Stage-A Zero-Copy `Bytes::Stream` Linked Certificate (`CertifiedIxVMLinkedBelowStream`):**
Mirror of `CompiledVerifyBridge.CertifiedIxVMLinkedBelow` for Stage-A certified stream-entry
builds, replacing the impossible `Heap.Extends hBig' h'` with `StreamWorldBridgeN wOpt wOrig`
and `ShadowHeap` (`+0` depth slack, `+0` ROM slack, identical `8` slope & `15 * u32D + 22` slack). -/
structure CertifiedIxVMLinkedBelowStream (front : IxCC.AiurBackend.Driver.Front) (idx : Nat)
    (argsOf : Fields16 → List (SourceValue Fp))
    (entryDepthSlope : Nat := 1) (entryDepthSlack : Nat := 0) where
  linked : TypedLinked
  publicEntry : String
  paramsEntry : String
  levels : IxCC.Recheck.FrontFir
  hRunFir : IxCC.Recheck.runFir front.cfg front.input.program front.cert = .ok levels
  rootAddr : IxCC.Ixon.Address
  srcRoot : IxCC.Src.CId
  root : FunId
  hSrcRoot : levels.src.roots[idx]? = some (rootAddr, srcRoot)
  hFirExport : levels.fir.exports[idx]? = some root
  P1 : Program
  P2 : Program
  P3 : Program
  PSplit : Program
  PBase : Program
  P4 : Program
  fplan : IxCC.AiurBackend.FuelErase.FuelPlan
  minFuel : Nat
  firMinFuel : Nat
  isDead : IxCC.Key.CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : IxCC.AiurBackend.FirPassCompose.FirChain levels.fir P1 P2 P3 PSplit fplan firMinFuel isDead origOf
  deadJpStep : IxCC.AiurBackend.FirPassCompose.DeadJpStep PSplit PBase
  hRetained : fplan.get? root = none
  shape : IxCC.Fir.Shape.ShapeCert
  constFoldFlag : Bool
  constFoldStep : IxCC.AiurBackend.ConstFoldProof.ConstFoldStep PBase P4 shape constFoldFlag
  hFuelSlack : minFuel + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFoldFlag ≤ firMinFuel
  sched : CircuitSchedule
  lp : LoweredProgram
  boundFids : List FunId
  closed : List String
  extSet : List String
  wOpt : World Fp
  wOrig : World Fp
  bindSlope : Nat
  bindSlack : Nat
  maxDepth : Nat
  hBigCore : IxCC.AiurBackend.BigNatWholeProof.bigCoreProgram (functionsOnly P4) shape linked.bigNatPlan = true
  hLow : BigLoweredWorld (functionsOnly P4) shape sched lp linked.bigNatPlan wOrig boundFids
  hBound : linked.bigNatPlan.isEmpty = false →
    IxCC.AiurBackend.BigNatWholeProof.GuardedHookBelow (functionsOnly P4) shape linked.bigNatPlan
      wOrig boundFids (some (bindSlope, bindSlack)) maxDepth
  hEmpty : linked.bigNatPlan.isEmpty = true → boundFids = []
  fd : Fun
  hFun : (functionsOnly P4).fun? root = some fd
  hSz : root < (functionsOnly P4).size
  desc : ParamsDesc
  hDesc : desc.matches (functionsOnly P4) shape root = true
  hClean : IxCC.AiurBackend.IxVMCertChain.paramsBigRepClean (functionsOnly P4) shape linked.bigNatPlan desc root = true
  hIxIO : IxCC.AiurBackend.WitnessIO.IxVMIOWorld wOpt
  hReaders : IxCC.AiurBackend.ParamsEntry.ParamsStreamReadersWorld wOpt desc
  hParamsEntry : IxCC.AiurBackend.Gadgets.WorldHasFn wOpt paramsEntry paramsEntryParamNames
    (IxCC.AiurBackend.Lower.qualifyExprF Fp
      (IxCC.AiurBackend.ParamsEntry.paramsEntryStreamBody desc (funName root)))
  hBridge : IxCC.AiurBackend.StreamElimBridge.StreamWorldBridgeN lp.program desc.byteListDesc
    closed (boundFids.map funName) extSet wOpt wOrig
  hDescEnums : IxCC.AiurBackend.StreamElimBridge.checkParamsDescEnums lp.program.enums desc = true
  hRootSig : IxCC.AiurBackend.StreamElimBridge.checkRootStreamSig lp desc
    (boundFids.map funName) (funName root) = true
  hEntryTransferN : ∀ (depth : Nat) (d : Fields16) (h' : Heap Fp),
    IxCC.AiurBackend.Backward.EvalFnN linked.prepared.environment.source.world depth publicEntry
      (argsOf d) [] (.tuple []) h' →
    ∃ (dBig : Nat),
      dBig ≤ entryDepthSlope * depth + entryDepthSlack ∧
      IxCC.AiurBackend.Backward.EvalFnN wOpt dBig paramsEntry
        ((List.ofFn d).map .field) [] (.tuple []) h'
  hFrontAgree : CompiledVerifyBridge.FrontRootAgreement front.cfg front.input.program front.cert
    levels idx srcRoot desc (functionsOnly P4)

theorem CertifiedIxVMLinkedBelowStream.verify_eq_one_of_evalFnBounded_opt
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    {entryDepthSlope entryDepthSlack : Nat}
    (c : CertifiedIxVMLinkedBelowStream front idx argsOf entryDepthSlope entryDepthSlack)
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h')
    (hMaxDepth :
      entryDepthSlope * Ix.Cert.ProgramBridge.depthCallBound cert rows.length +
        entryDepthSlack ≤ c.maxDepth)
    (hFuel :
      (c.bindSlope + 1) *
          (entryDepthSlope * Ix.Cert.ProgramBridge.depthCallBound cert rows.length +
            entryDepthSlack) +
        Nat.max c.bindSlack
          (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
            ptrSlack) +
        IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack c.constFoldFlag ≤ c.firMinFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := CompiledVerifyBridge.addr64OfFields16 d16
      let p' := IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p
      IxCC.AiurBackend.ParamsEntry.addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  have evN := IxCC.AiurBackend.Backward.EvalFnN.ofEvalFnBounded evB
  obtain ⟨dBig, hdBig, evBig⟩ := c.hEntryTransferN _ d16 h' evN
  have hcap : ∀ (hOrig' : Heap Fp),
      IxCC.AiurBackend.StreamElimBridge.ShadowHeap c.desc.byteListDesc h' hOrig' →
      ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
        (IxCC.AiurBackend.BigNatWholeProof.bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
        IxCC.AiurBackend.BigNatWholeProof.BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
          (IxCC.AiurBackend.BigNatWholeProof.bigFast (functionsOnly c.P4) c.shape) hOrig'
          (.base (.data dId)) v w →
        IxCC.AiurBackend.BigNatWholeProof.firValCtorDepth v ≤
          IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) :=
    fun _ hsh _ _ _ hptr hbtvr =>
      IxCC.AiurBackend.StreamElimBridge.btvr_firValCtorDepth_le_romValDepthBound_of_shadow
        hromValid hcells hsh hptr hbtvr
  have hdBigCap : dBig ≤ c.maxDepth := hdBig.trans hMaxDepth
  let kBudget :=
    (c.bindSlope + 1) * dBig +
      Nat.max c.bindSlack
        (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
          ptrSlack)
  have hSlack : kBudget + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack c.constFoldFlag ≤
      c.firMinFuel := by
    have hmul : (c.bindSlope + 1) * dBig ≤
        (c.bindSlope + 1) *
          (entryDepthSlope * Ix.Cert.ProgramBridge.depthCallBound cert rows.length +
            entryDepthSlack) :=
      Nat.mul_le_mul_left (c.bindSlope + 1) hdBig
    dsimp only [kBudget]
    omega
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, _, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntryStream_backward_big_bound_constFold_firChain_below_guarded c.firChain c.deadJpStep
      c.constFoldStep hSlack fieldCompatible64_goldilocks c.hLow c.hBigCore c.hIxIO
      c.hFun c.hSz c.hRetained hexp0 c.desc c.hDesc c.hClean c.hBridge c.hDescEnums c.hRootSig
      c.hParamsEntry c.hReaders hbud c.hBound c.hEmpty hdBigCap hcap evBig (Nat.le_refl kBudget)
  have hdEq : d = CompiledVerifyBridge.addr64OfFields16 d16 :=
    CompiledVerifyBridge.addr64_eq_of_addr64ToFields hds hdLt
  subst hdEq
  have hv := CompiledVerifyBridge.verify_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport
    c.hFrontAgree hKeys hHints hdLt hrun0
  exact ⟨p, hdLt, hKeys, hHints, CompiledVerifyBridge.byteListOk_toPureVerifyParams_all p, hv⟩

theorem CertifiedIxVMLinkedBelowStream.verify_eq_one_of_checkStaticHfuelParametric_fused
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelowStream front idx argsOf 8 (15 * u32D + 22))
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (CompiledVerifyBridge.effectiveRomDepthBound
          cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true)
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hromLen : rom.entries.length ≤ rowCap)
    (hrowsLen : rows.length ≤ rowCap)
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := CompiledVerifyBridge.addr64OfFields16 d16
      let p' := IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p
      IxCC.AiurBackend.ParamsEntry.addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      (WireLift.ByteListOk p'.claim ∧
        (∀ kv ∈ p'.consts, WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.blobs,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.roles,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.trees,  WireLift.ByteListOk kv.2) ∧
        (∀ kv ∈ p'.advice, WireLift.ByteListOk kv.2)) ∧
      IxCCAiur.IxVM.verify p'
        d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  c.verify_eq_one_of_evalFnBounded_opt cert hbud hcells hromValid evB
    (by
      have hd := CompiledVerifyBridge.depthCallBound_le_groupedCallDepth cert hrowsLen
      unfold IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound at hDepthCap
      omega)
    (CompiledVerifyBridge.inlineFuseClockBoundVal_le_of_checkStaticHfuelParametric_constFold_traceROM
      cert hHfuel hromLen hrowsLen)

/-- **Stage-A `VerifiedIxVMProgramBoundedArgsWithCap` Discharge (identical `8` slope & `15*u32D+22` slack):**
plugs directly into ALL `CompiledChain.compiled_ixvm_*_soundness_bounded_withCap` cryptographic
theorems with zero changes to `CompiledVerifyBridge`, `CompiledEndToEnd`, or `CompiledChain`! -/
theorem verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused
    {rowCap u32D : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedIxVMLinkedBelowStream front idx argsOf 8 (15 * u32D + 22))
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (CompiledVerifyBridge.effectiveRomDepthBound
          cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D c.constFoldFlag = true) :
    CompiledChain.VerifiedIxVMProgramBoundedArgsWithCap rowCap
      c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d16 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_checkStaticHfuelParametric_fused cert hbud hDepthCap hHfuel
      hromLen hrowsLen hcells hromValid evB
  exact ⟨IxCC.AiurBackend.IxVMCertChain.toPureVerifyParams p, hOk, hv⟩

private theorem desc_isSome_of_cutFusedStream {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx front? constFold) :
    l.paramsDesc?.isSome = true := by
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  rw [hDesc]; rfl

private theorem rootId_isSome_of_cutFusedStream {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx front? constFold) :
    (l.firInput.exports[rootIdx]?).isSome = true := by
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  rw [hRoot]; rfl

private theorem fun_isSome_of_cutFusedStream {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx front? constFold) :
    ((functionsOnly l.firWork).fun?
      ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFusedStream hCut))).isSome = true := by
  obtain ⟨root, fd, hRoot, _, hFun, _⟩ := hCut.rootInfo
  rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut) hRoot]
  have hFunLow : (functionsOnly l.firWork).fun? root = some fd := hFun
  rw [hFunLow]; rfl

private theorem loweredRaw_isSome_of_cutFusedStream {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx front? constFold) :
    l.loweredRaw?.isSome = true := by
  obtain ⟨lpOrig, _, hRaw, _⟩ := hCut.fusedStreamHyps
  rw [hRaw]; rfl

private theorem loweredPreFuse_isSome_of_cutFusedStream {l : TypedLinked} {fuelEraseMin rootIdx : Nat}
    {front? : Option Front} {constFold : Bool}
    (hCut : CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx front? constFold) :
    l.loweredPreFuse?.isSome = true := by
  obtain ⟨_, lpRun, _, hPre, _⟩ := hCut.fusedStreamHyps
  rw [hPre]; rfl

private theorem cd3RootAgreement_of_certifiedCutoverFusedStreamHyps_translator
    {l : TypedLinked} {fr : Front}
    {fuelEraseMin rootIdx : Nat} {constFold : Bool} {desc : ParamsDesc}
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hCut : CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx (some fr) constFold)
    (hDesc : l.paramsDesc? = some desc)
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRun : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p, .lit d0, .lit d1, .lit d2, .lit d3,
         .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))) :
    IxCC.AiurBackend.IxVMCertChain.CD3RootAgreement fr.cfg fr.input.program fr.cert fr.levels
      rootIdx manifestRoot desc l.firWork := by
  obtain ⟨⟨rootAddr, hRoot⟩, cids, hCIds, hEq⟩ := checkTranslatorBinding_sound hBind
  obtain ⟨_, _, rA, sR, c0, hRoot', hCIds', hArity, _, _, hP4Ok⟩ :=
    hCut.frontHyps fr rfl desc hDesc
  rw [hRoot, Option.some.injEq, Prod.mk.injEq] at hRoot'
  obtain ⟨rfl, rfl⟩ := hRoot'
  rw [hCIds, Option.some.injEq] at hCIds'
  subst hCIds'
  rw [IxCC.AiurBackend.Translate.checkFrontPureVerifyArity_eq] at hArity
  rw [IxCC.AiurBackend.Translate.checkFrontPureVerifyP4_eq] at hP4Ok
  rw [← hEq] at hRun
  exact IxCC.AiurBackend.Translate.cd3RootAgreement_of_pureVerifyRun hArity hP4Ok hRun

/-- **Stage-A Cutover-to-`CertifiedIxVMLinkedBelowStream` Constructor:**
Builds `CertifiedIxVMLinkedBelowStream fr rootIdx _ 8 (15 * u32SpecDepth + 22)` directly from
`CertifiedCutoverFusedStreamHyps` (identical `8` slope & `15 * u32SpecDepth + 22` slack!). -/
def certifiedIxVMLinkedBelowStream_of_certifiedCutoverFusedStream_guarded
    (l : TypedLinked) (fr : Front) (fuelEraseMin rootIdx : Nat) (constFold : Bool)
    (hCut : CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx (some fr) constFold)
    {lpOrig lpRun : LoweredProgram}
    (hRaw : l.loweredRaw? = some lpOrig)
    (hPre : l.loweredPreFuse? = some lpRun)
    (hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : l.bigNatPlan.isEmpty = false →
      let desc := l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut)
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.BigNatWholeProof.GuardedHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedIxVMLinkedBelowStream fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) where
  linked := l
  publicEntry := l.entry
  paramsEntry := qualified (l.paramsEntryName?.getD (entryName 0))
  levels := fr.levels
  hRunFir := hFront
  rootAddr := ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind hBind)).1
  srcRoot := manifestRoot
  root := (l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFusedStream hCut)
  hSrcRoot := by
    obtain ⟨⟨rootAddr, hRoot⟩, _, _, _⟩ := checkTranslatorBinding_sound hBind
    have hfst : ((fr.levels.src.roots[rootIdx]?).get (rootAddr_isSome_of_bind hBind)).1 = rootAddr :=
      congrArg Prod.fst (option_get_eq_of_eq_some_cdb (rootAddr_isSome_of_bind hBind) hRoot)
    rw [hfst]
    exact hRoot
  hFirExport := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq]
    exact option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
  P1 := l.fuelErase.program
  P2 := l.firDead
  P3 := l.firPoly
  PSplit := l.firSplit
  PBase := l.firBase
  P4 := l.firWork
  fplan := l.fuelErase.plan
  minFuel := fuelEraseMin - IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFold
  firMinFuel := fuelEraseMin
  isDead := l.deadIsDead
  origOf := l.polyOrigOf
  firChain := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hFirEq : fr.levels.fir = l.firInput := (hCut.frontHyps fr rfl _ hDescEq).1
    rw [hFirEq]
    exact hCut.firChain
  deadJpStep := hCut.deadJpStep
  hRetained := by
    obtain ⟨root', _, hRoot', _, _, _, hPlan'⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut) hRoot']
    exact hPlan'
  shape := l.lowered.cert
  constFoldFlag := constFold
  constFoldStep := hCut.constFoldStep
  hFuelSlack := by
    have hFloor : 2 ^ 55 ≤ fuelEraseMin := hCut.fuelFloor55
    cases constFold <;>
      simp only [IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack,
        IxCC.AiurBackend.GuessLower.closedCallFuel] <;> omega
  sched := l.resolvedSched
  lp := lpOrig
  boundFids := l.boundFunIds
  closed :=
    (IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
      l.prepared.environment.source lpOrig lpRun.program.functions
      (l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut)).byteListDesc
      (l.boundFunIds.map funName)).1
  extSet :=
    (IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
      l.prepared.environment.source lpOrig lpRun.program.functions
      (l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut)).byteListDesc
      (l.boundFunIds.map funName)).2.1
  wOpt := IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
    l.prepared.environment.source.world lpRun.program.functions
  wOrig :=
    let desc := l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut)
    let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
      l.prepared.environment.source lpOrig lpRun.program.functions
      desc.byteListDesc (l.boundFunIds.map funName)
    IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
      (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
        l.prepared.environment.source.world lpRun.program.functions)
      lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2
  bindSlope := bindSlope
  bindSlack := bindSlack
  maxDepth := maxDepth
  hBigCore := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    exact (hCut.paramsStreamHyps _ hDescEq _ hRootEq lpRun hPre).2.2.1
  hLow := by
    obtain ⟨lpOrig', lpRun', hRaw', hPre', _, hTierOrig, _, hStageA, _, _⟩ := hCut.fusedStreamHyps
    rw [hRaw, Option.some.injEq] at hRaw'
    rw [hPre, Option.some.injEq] at hPre'
    subst hRaw'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    obtain ⟨_, _, _, hBridgeChk⟩ := hStageA _ hDescEq _ hRootEq
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    have hLibExc := hCut.libNoProgExcept
    simp only [hAliasSpec, hSpecEntry] at hLibExc hBridgeChk
    exact IxCC.AiurBackend.IxVMCertChain.bigLoweredWorld_virtualOrigWorld_of_check
      fieldCompatible64_goldilocks hlow hTierOrig hCut.kernelPrimWorld hLibExc hBridgeChk
  hBound := hBound
  hEmpty := hCut.emptyBindings
  fd := ((functionsOnly l.firWork).fun?
    ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFusedStream hCut))).get
      (fun_isSome_of_cutFusedStream hCut)
  hFun := option_get_eq_some_cdb (fun_isSome_of_cutFusedStream hCut)
  hSz := by
    obtain ⟨root', _, hRoot', _, _, hSz', _⟩ := hCut.rootInfo
    rw [option_get_eq_of_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut) hRoot']
    exact hSz'
  desc := l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut)
  hDesc := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    exact (hCut.paramsStreamHyps _ hDescEq _ hRootEq lpRun hPre).2.2.2.1
  hClean := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    exact (hCut.paramsStreamHyps _ hDescEq _ hRootEq lpRun hPre).2.2.2.2.1
  hIxIO := by
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    have hLibExc := hCut.libNoProgExcept
    have hSkipIO := hCut.skipNonIxVMIO
    simp only [hAliasSpec, hSpecEntry] at hLibExc hSkipIO
    exact IxCC.AiurBackend.IxVMCertChain.ixvmIOWorld_unfusedWorldExcept
      lpRun.program.functions hLibExc hSkipIO hCut.ixvmIOWorld
  hReaders := by
    obtain ⟨_, lpRun', _, hPre', _, _, hNdRun, _, _, _⟩ := hCut.fusedStreamHyps
    rw [hPre, Option.some.injEq] at hPre'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    obtain ⟨_, _, _, _, _, _, hR2, hR3, hR4, hR5, hR6, _⟩ :=
      hCut.paramsStreamHyps _ hDescEq _ hRootEq lpRun hPre
    exact IxCC.AiurBackend.IxVMCertChain.paramsStreamReadersWorld_unfusedWorldExcept
      l.prepared.environment.source hNdRun hR2 hR3 hR4 hR5 hR6
  hParamsEntry := by
    obtain ⟨_, lpRun', _, hPre', _, _, hNdRun, _, _, _⟩ := hCut.fusedStreamHyps
    rw [hPre, Option.some.injEq] at hPre'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    obtain ⟨_, _, _, _, _, hEntryMem, _⟩ := hCut.paramsStreamHyps _ hDescEq _ hRootEq lpRun hPre
    exact IxCC.AiurBackend.InlineFuseProof.overlayWorld_hasFns
      (IxCC.AiurBackend.InlineFuseDriverBridge.stripProgAndSkipWorld [l.entry]
        l.prepared.environment.source.world)
      hNdRun _ hEntryMem
  hBridge := by
    obtain ⟨lpOrig', lpRun', hRaw', hPre', _, _, _, hStageA, _, _⟩ := hCut.fusedStreamHyps
    rw [hRaw, Option.some.injEq] at hRaw'
    rw [hPre, Option.some.injEq] at hPre'
    subst hRaw'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    obtain ⟨hRunSubStream, _, _, hBridgeChk⟩ := hStageA _ hDescEq _ hRootEq
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    have hLibExc := hCut.libNoProgExcept
    have hSkipIO := hCut.skipNonIxVMIO
    simp only [hAliasSpec, hSpecEntry] at hLibExc hSkipIO hBridgeChk
    have hixOpt := IxCC.AiurBackend.IxVMCertChain.ixvmIOWorld_unfusedWorldExcept
      lpRun.program.functions hLibExc hSkipIO hCut.ixvmIOWorld
    exact IxCC.AiurBackend.StreamElimStageBBridge.streamWorldBridgeN_of_virtualOrigWorldAB
      fieldCompatible64_goldilocks.toFieldCompatible
      hBridgeChk hLibExc hixOpt
      (IxCC.AiurBackend.Blake3Spec.blake3LibraryWorld_of_check hCut.blake3World)
      hRunSubStream
  hDescEnums := by
    obtain ⟨lpOrig', lpRun', hRaw', hPre', _, _, _, hStageA, _, _⟩ := hCut.fusedStreamHyps
    rw [hRaw, Option.some.injEq] at hRaw'
    rw [hPre, Option.some.injEq] at hPre'
    subst hRaw'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    exact (hStageA _ hDescEq _ hRootEq).2.1
  hRootSig := by
    obtain ⟨lpOrig', lpRun', hRaw', hPre', _, _, _, hStageA, _, _⟩ := hCut.fusedStreamHyps
    rw [hRaw, Option.some.injEq] at hRaw'
    rw [hPre, Option.some.injEq] at hPre'
    subst hRaw'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    exact (hStageA _ hDescEq _ hRootEq).2.2.1
  hEntryTransferN := fun depth d h' ev => by
    obtain ⟨_, lpRun', _, hPre', _, _, _, _, hDynDrv, hU32Spec⟩ := hCut.fusedStreamHyps
    rw [hPre, Option.some.injEq] at hPre'
    subst hPre'
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    have hRootEq := option_get_eq_some_cdb (rootId_isSome_of_cutFusedStream hCut)
    obtain ⟨spec, hAliasSpec, hSpecEntry, _⟩ := hCut.aliasSelected
    obtain ⟨_, _, _, _, _, hEntryMem, _, _, _, _, _, hAliasFn⟩ :=
      hCut.paramsStreamHyps _ hDescEq _ hRootEq lpRun hPre
    have hAlias := hAliasFn spec hAliasSpec
    rw [hSpecEntry] at hAlias
    obtain ⟨dAlias, hltAlias, evEntry⟩ :=
      IxCC.AiurBackend.IxVMCertChain.evalFnN_alias_step
        (by decide : paramsEntryParamNames.Nodup) hAlias ev
    simp only [hAliasSpec, hSpecEntry] at hDynDrv hU32Spec
    have htriv : ∀ p ∈ (IxCC.AiurBackend.ParamsEntry.paramsEntryStreamFn
        (l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut))
        (l.paramsEntryName?.getD (entryName 0))
        (funName ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFusedStream hCut)))).params,
        IxCC.AiurBackend.InlineFuseProof.isValOkTrivial lpRun.program.enums p.2 = true := by
      intro p hp
      simp only [IxCC.AiurBackend.ParamsEntry.paramsEntryStreamFn, List.mem_map] at hp
      obtain ⟨_, _, rfl⟩ := hp
      rfl
    have hlen : (((List.ofFn d).map Aiur.Value.field : List (Aiur.SourceValue CompiledVerifyBridge.Fp))).length =
        (IxCC.AiurBackend.ParamsEntry.paramsEntryStreamFn
          (l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut))
          (l.paramsEntryName?.getD (entryName 0))
          (funName ((l.firInput.exports[rootIdx]?).get (rootId_isSome_of_cutFusedStream hCut)))).params.length := by
      simp [IxCC.AiurBackend.ParamsEntry.paramsEntryStreamFn, paramsEntryParamNames]
    have evBig :=
      IxCC.AiurBackend.InlineFuseNonVac.inlineFuse_driver_except_dynamic_entry_backward_N
        hDynDrv hU32Spec hEntryMem htriv hlen evEntry
    exact ⟨IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth dAlias,
      by unfold IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound; omega,
      evBig⟩
  hFrontAgree := by
    have hDescEq := option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
    exact frontRootAgreement_of_cd3RootAgreement
      (cd3RootAgreement_of_certifiedCutoverFusedStreamHyps_translator hCut hDescEq hBind hRunTrans)

/-- Cutover constructor for bindings covering all inputs. -/
def certifiedIxVMLinkedBelowStream_of_certifiedCutoverFusedStream
    (l : TypedLinked) (fr : Front) (fuelEraseMin rootIdx : Nat) (constFold : Bool)
    (hCut : CertifiedCutoverFusedStreamHyps l fuelEraseMin rootIdx (some fr) constFold)
    {lpOrig lpRun : LoweredProgram}
    (hRaw : l.loweredRaw? = some lpOrig)
    (hPre : l.loweredPreFuse? = some lpRun)
    (hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (lpOrig, l.bigNatPlan))
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : l.bigNatPlan.isEmpty = false →
      let desc := l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut)
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedIxVMLinkedBelowStream fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) :=
  certifiedIxVMLinkedBelowStream_of_certifiedCutoverFusedStream_guarded l fr fuelEraseMin rootIdx constFold
    hCut hRaw hPre hlow hFront hBind hRunTrans
    (fun hne => IxCC.AiurBackend.BigNatWholeProof.GuardedHookBelow.of_unrestricted (hBound hne))

/-- **Stage-A `Recheck.runFir`-to-`CertifiedIxVMLinkedBelowStream` Constructor:**
Front-agnostic core shared by both `Driver.frontCertified` and `Driver.frontAutoCertified`. -/
def certifiedIxVMLinkedBelowStream_of_runFirFusedStream_guarded
    {fr : Front}
    (hFront : IxCC.Recheck.runFir fr.cfg fr.input.program fr.cert = .ok fr.levels)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.BigNatWholeProof.GuardedHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedIxVMLinkedBelowStream fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) :=
  let hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  let hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  let hRaw : l.loweredRaw? = some (l.loweredRaw?.get (loweredRaw_isSome_of_cutFusedStream hCut)) :=
    option_get_eq_some_cdb (loweredRaw_isSome_of_cutFusedStream hCut)
  let hPre : l.loweredPreFuse? = some (l.loweredPreFuse?.get (loweredPreFuse_isSome_of_cutFusedStream hCut)) :=
    option_get_eq_some_cdb (loweredPreFuse_isSome_of_cutFusedStream hCut)
  let hDesc : l.paramsDesc? = some (l.paramsDesc?.get (desc_isSome_of_cutFusedStream hCut)) :=
    option_get_eq_some_cdb (desc_isSome_of_cutFusedStream hCut)
  let hlow : lowerProgramWithBigNat (functionsOnly l.firWork) l.lowered.cert l.resolvedSched true profileRows =
      .ok (l.loweredRaw?.get (loweredRaw_isSome_of_cutFusedStream hCut), l.bigNatPlan) := by
    obtain ⟨_, _, lpOrig, hRaw', hlow'⟩ := linkTypedWithEnv_certified_low_stream hLinkDrv
    rw [hRaw, Option.some.injEq] at hRaw'
    subst hRaw'
    exact hlow'
  certifiedIxVMLinkedBelowStream_of_certifiedCutoverFusedStream_guarded l fr fuelEraseMin rootIdx constFold
    hCut hRaw hPre hlow hFront hBind hRunTrans
    (hBound _ _ _ hRaw hPre hDesc)

/-- **Stage-A Driver-to-`CertifiedIxVMLinkedBelowStream` Constructor:**
Builds `CertifiedIxVMLinkedBelowStream fr rootIdx _ 8 (15 * u32SpecDepth + 22)` directly from
`Driver.frontCertified`, `Driver.linkTypedWithEnv` (`inlineFuse := true`, `streamElim := true`),
and `(evaluateCertifiedCutoverChecks ... constFold true true true).mandatoryOk = true`. -/
def certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.BigNatWholeProof.GuardedHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedIxVMLinkedBelowStream fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) :=
  certifiedIxVMLinkedBelowStream_of_runFirFusedStream_guarded
    (frontCertified_runFir hFrontDrv) hLinkDrv hGate hBind hRunTrans hBound

/-- Driver constructor for bindings covering all inputs. -/
def certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).mandatoryOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth) :
    CertifiedIxVMLinkedBelowStream fr rootIdx (fun d => (List.ofFn d).map .field)
      8 (15 * IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth + 22) :=
  certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded hFrontDrv hLinkDrv hGate hBind hRunTrans
    (fun lpOrig lpRun desc hRaw hPre hDesc hne =>
      IxCC.AiurBackend.BigNatWholeProof.GuardedHookBelow.of_unrestricted
        (hBound lpOrig lpRun desc hRaw hPre hDesc hne))

theorem bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq
    {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front} {constFold : Bool}
    (hElim : l.byteListElimFired = true)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true) :
    BigPtrEqClockBudgetRelative (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan) := by
  have hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨desc, hDesc⟩ := hCut.paramsActive
  obtain ⟨root, _, hRoot, _⟩ := hCut.rootInfo
  obtain ⟨_, lpRun, _, hPre, _⟩ := hCut.fusedStreamHyps
  have hBCLow := (hCut.paramsStreamHyps desc hDesc root hRoot lpRun hPre).2.2.1
  exact bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
    (bigCoreProgram_checked hBCLow) hPtrEq

theorem strictOk_parts_fusedStream_cdb {l : TypedLinked} {fuelEraseMin rootIdx : Nat} {fr : Front}
    {constFold : Bool}
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true) :
    (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).mandatoryOk = true ∧
    checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true := by
  unfold CertifiedCutoverReport.strictOk at hStrict
  simp only [Bool.and_eq_true] at hStrict
  obtain ⟨⟨hMand, hPtrB⟩, _⟩ := hStrict
  unfold evaluateCertifiedCutoverChecks at hPtrB
  dsimp only at hPtrB
  simp only [Bool.and_eq_true] at hPtrB
  exact ⟨hMand, hPtrB.2⟩

/-- **Stage-A Zero-Copy `Bytes::Stream` Certified Fused Single-Run Classical Byte-ROM Soundness
(16-Field ABI, identical `8` slope & `15 * u32SpecDepth + 22` slack):**
Composes `Driver.frontCertified`, `Driver.linkTypedWithEnv` (`streamElim := true`),
`(evaluateCertifiedCutoverChecks ... true).strictOk = true`, and
`CompiledChain.compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap`. -/
theorem compiled_ixvm_driver_fields16_withCap_fused_stream (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    hFrontDrv hLinkDrv hGate hBind hRunTrans hBound
  exact CompiledChain.compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap V
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Stage-A Zero-Copy `Bytes::Stream` Certified Fused Two-Run Classical Byte-ROM Soundness
(16-Field ABI + `ModulesArtifact`, identical `8` slope & `15 * u32SpecDepth + 22` slack):**
Composes `Driver.frontCertified`, `Driver.linkTypedWithEnv` (`streamElim := true`),
`(evaluateCertifiedCutoverChecks ... true).strictOk = true`, and
`CompiledChain.compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap`. -/
theorem compiled_ixvm_driver_two_run_soundness_withCap_fused_stream (V : Type w) [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    hFrontDrv hLinkDrv hGate hBind hRunTrans hBound
  exact CompiledChain.compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap V
    c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Shipped Per-Chip Fused + Stream-Eliminated Driver Single-Run Soundness
(16-Field ABI, `buildFromExportPerChip`, `CertifiedIxVMLinkedBelowStream`):**
Works directly with `l.prepared.exportExecutionFromInlined`, `buildFromExportPerChip`,
`rootChecksFields16B`, and `checkCompiledIxVMKeyPinPerChip` (shipped `IxVM-C` at
`inlineFuse = true, streamElim = true, constFold = true, pCfg = {}`). -/
theorem compiled_ixvm_driver_fields16_withCap_fused_stream_fromExport_perChip (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    hFrontDrv hLinkDrv hGate hBind hRunTrans hBound
  exact CompiledChain.compiled_ixvm_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip V
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Shipped Per-Chip Fused + Stream-Eliminated Driver Single-Run Soundness
(16-Field ABI, `buildExportedOfPerChip`, `CertifiedIxVMLinkedBelowStream`).** -/
theorem compiled_ixvm_driver_fields16_withCap_fused_stream_perChip (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
                ¬ IxVMCompiledConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_ixvm_driver_fields16_withCap_fused_stream_fromExport_perChip V hFrontDrv hLinkDrv
    hStrict hBind hRunTrans hBound (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Shipped Per-Chip Fused + Stream-Eliminated Driver Two-Run Soundness
(16-Field ABI + `ModulesArtifact`, `buildFromExportPerChip`, `CertifiedIxVMLinkedBelowStream`).** -/
theorem compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_fromExport_perChip (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    hFrontDrv hLinkDrv hGate hBind hRunTrans hBound
  exact CompiledChain.compiled_ixvm_modules_fields16_two_run_soundness_bounded_withCap_fromExport_perChip V
    c.linked.prepared hentries
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Shipped Per-Chip Fused + Stream-Eliminated Driver Two-Run Soundness
(16-Field ABI + `ModulesArtifact`, `buildExportedOfPerChip`, `CertifiedIxVMLinkedBelowStream`).** -/
theorem compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip (V : Type w)
    [Ix.Kernel.SetTheory V]
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ dB dA : Digest16,
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                ¬ IxVMTwoRunConclusion V dA dB)
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) :=
  compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_fromExport_perChip V hFrontDrv
    hLinkDrv hStrict hBind hRunTrans hBound (buildFromExportPerChip_of_buildExportedOfPerChip hb hex)
    hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀

/-- **Shipped Per-Chip Fused + Stream-Eliminated Driver Single-Run `no-False` Soundness
(`VSet.{u}`, 16-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    hFrontDrv hLinkDrv hGate hBind hRunTrans hBound
  exact CompiledChain.compiled_ixvm_fields16_single_run_no_False_prob_withCap_fromExport_perChip hΩ
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Shipped Per-Chip Fused + Stream-Eliminated Driver Single-Run `CheckEnv` `no-False` Soundness
(`VSet.{u}`, 16-Field ABI, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              ∃ (d : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx d (out r.1.2).1 ∧
                IsFalseCheckEnvClaimFor d refClaim refRoleBytes refConstBytes rt falseAddr ∧
                ¬ IxVMNoFalseCheckEnvRunCollision d refClaim refRoleBytes refConstBytes)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    hFrontDrv hLinkDrv hGate hBind hRunTrans hBound
  exact CompiledChain.compiled_ixvm_fields16_single_run_checkEnv_no_False_prob_withCap_fromExport_perChip hΩ
    (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel)
    hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Shipped Per-Chip Fused + Stream-Eliminated Driver Two-Run `Binding + Check` `no-False`
Soundness (`VSet.{u}`, 16-Field ABI + `ModulesArtifact`, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    hFrontDrv hLinkDrv hGate hBind hRunTrans hBound
  exact ⟨⟨pc.cert.toModulesArtifact l.prepared hentries⟩,
    CompiledChain.compiled_ixvm_fields16_two_run_binding_check_no_False_prob_withCap_fromExport_perChip hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
        (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
        hDepthCap hHfuel)
      hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

/-- **Shipped Per-Chip Fused + Stream-Eliminated Driver Two-Run `Binding + CheckEnv` `no-False`
Soundness (`VSet.{u}`, 16-Field ABI + `ModulesArtifact`, `buildFromExportPerChip`).** -/
theorem compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hBound : ∀ lpOrig lpRun desc,
      l.loweredRaw? = some lpOrig → l.loweredPreFuse? = some lpRun →
      l.paramsDesc? = some desc → l.bigNatPlan.isEmpty = false →
      let w := IxCC.AiurBackend.StreamElimStageB.computeStageABWitnesses
        l.prepared.environment.source lpOrig lpRun.program.functions
        desc.byteListDesc (l.boundFunIds.map funName)
      IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly l.firWork)
        l.lowered.cert l.bigNatPlan
        (IxCC.AiurBackend.StreamElimStageB.virtualOrigWorldAB
          (IxCC.AiurBackend.InlineFuseDriverBridge.unfusedWorldExcept [l.entry]
            l.prepared.environment.source.world lpRun.program.functions)
          lpOrig desc.byteListDesc (l.boundFunIds.map funName) w.2.2.2.2.1 w.2.2.2.2.2)
        l.boundFunIds (some (bindSlope, bindSlack)) maxDepth)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
        ∀ outB outA : A → ByteArray × ByteArray × ByteArray,
          prob (fun out l =>
              AcceptedBatchInWithCap rowCap key l out.1.1 (outB out.1.2.1) ∧
              AcceptedBatchInWithCap rowCap key l out.1.1 (outA out.1.2.1) ∧
              ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
                (rt : WRoleTable) (falseAddr : Addr64),
                ClaimsFor entryIdx dB (outB out.1.2.1).1 ∧
                ClaimsFor entryIdx dA (outA out.1.2.1).1 ∧
                IsFalseBindingAndCheckEnvClaimFor dB dA
                  refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
                ¬ (@IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                   @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                    (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                    dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (twoBatchExperiment verifyM key sys T adv outB outA) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) +
              min 1 (tightBound prof.bounds.shards NT N SQ (Q + (NT + N))
                (W + (NT + N) * (prof.bounds.shards + 1))) := by
  have hElim : l.byteListElimFired = true := (linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream
    hFrontDrv hLinkDrv hGate hBind hRunTrans hBound
  exact ⟨⟨pc.cert.toModulesArtifact l.prepared hentries⟩,
    CompiledChain.compiled_ixvm_fields16_two_run_binding_checkEnv_no_False_prob_withCap_fromExport_perChip hΩ
      (verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
        (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
        hDepthCap hHfuel)
      hb hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀⟩

end StageAStream

/-! ## Section 4: Mechanical Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fields16_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fields16_withCap_fused_stream_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_no_False_prob_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_check_no_False_prob_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_withCap_fused_stream_fromExport_perChip

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fields16_withCap_fused_stream

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_withCap_fused_stream

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.linkTypedWithEnv_prepared_entries_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms linkTypedWithEnv_prepared_entries_eq

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelow_of_driverCertified

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertifiedOpt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelow_of_driverCertifiedOpt

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertifiedFused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelow_of_driverCertifiedFused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_soundness_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness_hfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_soundness_hfuel55

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_hfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_hfuel55

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_no_False_prob

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_soundness_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_soundness_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_checkEnv_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms certifiedIxVMLinkedBelow_of_driverCertifiedFused_cert23

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_cutoverOpt_checkActivePtrEq

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.strictOk_parts_opt_cdb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms strictOk_parts_opt_cdb

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_c_driver_opt_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_ixvm_c_driver_opt_ok

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.shipped_ixvm_c_driver_fused_ok' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms shipped_ixvm_c_driver_fused_ok

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigPtrEqClockBudgetRelative_of_cutoverFused_checkActivePtrEq

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_fields16_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_soundness_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_check_no_False_prob_strict_withCap_fused

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_two_run_binding_checkEnv_no_False_prob_strict_withCap_fused

/-- **Driver-Certified Single-Run Advice-Free Content-Fidelity Soundness:**
composes `compiled_ixvm_driver_single_run_soundness` with
`CompiledChain.ixvmCompiledFidelityConclusion_of_compiledConclusion`, upgrading every accepted
single-run proof directly to `IxVMCompiledFidelityConclusion V d` (covering all four kernel
claim kinds and uniform single/mutual/nested inductives with zero `PartitionChannelConsistent`). -/
theorem compiled_ixvm_driver_single_run_fidelity_soundness (V : Type w) [Ix.Kernel.SetTheory V]
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true false profileRows = .ok l)
    (hGate : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).mandatoryOk = true)
    (hPtrEq : checkActivePtrEqCtorBounded (functionsOnly l.firWork)
      l.lowered.cert l.resolvedSched l.bigNatPlan = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams)
      (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
      groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric false (2 ^ 39) fuelEraseMin
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          (2 ^ 39))
        0 constFold = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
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
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ IxVMCompiledFidelityConclusion V d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hPinF, hLen, hChk, verifyM, hComp, hBound⟩ :=
    compiled_ixvm_driver_single_run_soundness V hFrontDrv hLinkDrv hGate hPtrEq hBind hRunTrans
      c23 hBindFids hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel
      hbl hqn hqpow s₀
  refine ⟨hPinF, hLen, hChk, verifyM, hComp, fun A adv Q W hQ hW out => ?_⟩
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hBound A adv Q W hQ hW out)
  obtain ⟨hAcc, d, hCl, hNoFid⟩ := hE
  exact ⟨hAcc, d, hCl, fun hConc => hNoFid (ixvmCompiledFidelityConclusion_of_compiledConclusion V hConc)⟩

/-- info: 'IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_single_run_fidelity_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_driver_single_run_fidelity_soundness

end IxCCAiur.IxVM.CompiledDriverBridge
