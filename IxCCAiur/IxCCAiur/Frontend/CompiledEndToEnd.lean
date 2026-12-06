import IxCCAiur.Frontend.Semantics
import IxCCAiur.IxVM.CompiledVerifyBridge
import IxCCAiur.IxVM.CompiledChain

/-! # End-to-End Certified Soundness for Compiled `Ix.Frontend` (`E11`)

Instantiates the full certified compiler + `.ixa`/VK-pinning + CertiFRI probabilistic
random-oracle soundness stack for all four `VerifyParams`-based frontend circuits
(`IxCCAiur.Frontend.verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, and
`verifyElabIxonLitePure`):

### Trust Boundary (Certified Elaboration Claim vs Kernel Soundness)
Each theorem below certifies **computational integrity of Lean-surface-syntax elaboration**:
an accepted STARK proof proves that the exact pure frontend verifier (`parseModuleBytesRaw`,
`elabModuleSyntaxCorePure`, and for `verifyElabIxonLitePure`, `IxonLite.compileClosedEnvLiteWith`)
mapped the BLAKE3-authenticated UTF-8 source text (or canonical syntax tree) to the committed
output digest. Just as in Lean's own TCB (where the elaborator is untrusted and only the kernel
establishes logical consistency), logical soundness and type-checking of the elaborated `Ixon`
terms are guaranteed by composing the `verifyElabIxonLitePure` output commitment (`outputAddr`)
directly into `IxVM` / `IxCK` (`Check` for `kind = 3`, `CheckEnv` for `kind = 2`).

1. **Compiler-to-Pure-Verifier Bridge (`FrontFrontendAgreement`, `CertifiedFrontendLinked`):**
   - Parameterized over any 9-argument `VerifyParams` frontend verifier `fn` (reusing
     `ParamsEntrySound`, `BigNatBoundChain`, `FirPassCompose.FirChain`,
     `IxCC.Recheck.verify_of_fir_run_one`, and `CompiledVerifyBridge.checkIxVMCertifiedLinked`).
   - `CertifiedFrontendLinked.verify_eq_one_bounded` lifts any accepted Aiur `EvalFn` on
     `[digest8Value d8]` directly to `fn (toPureVerifyParams p) d.w0..d.w7 = 1` with all-channel
     `ByteListOk`.
2. **Unified Non-Vacuous Frontend Conclusions (`CompiledParseConclusion`,
   `CompiledElabConclusion`, `CompiledElabStxConclusion`, `CompiledElabIxonLiteConclusion`):**
   - Discharges `ParseClaimSemantic`, `ElabClaimSemantic`, `ElabStxClaimSemantic`, and
     `ElabIxonLiteClaimSemantic` directly from `verify*Pure = 1`, composing with
     `Ix.Frontend.Circuit.Wire` injectivity (`encodeSyntaxAcc_injective`,
     `encodeAlphaEnv?_injective`) and `CertifiedBindings23.blake3PureWords_eq_hashModel`.
3. **Probabilistic Single-Run Certified Soundness (CertiFRI + `.ixa`/VK Pinning):**
   - `compiled_frontend_package_single_run_soundness` (generic over `verFn` & semantic `P`),
   - `compiled_frontend_parse_certified_soundness` (for `verifyParsePure`),
   - `compiled_frontend_elab_certified_soundness` (for `verifyElabPure`),
   - `compiled_frontend_elab_stx_certified_soundness` (for `verifyElabStxPure`),
   - `compiled_frontend_elab_ixon_lite_certified_soundness` (for `verifyElabIxonLitePure`).

Zero `sorry`, zero deterministic extraction, standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.Frontend.CompiledEndToEnd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.Stark (System Profile)
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open IxCC.Fir (Program Fun FunId)
open IxCC.Key (CtorKey)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Lower (funName)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.TypedGadgets (fieldCompatible64_goldilocks)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.Backward (EvalFnN)
open IxCC.AiurBackend.WitnessIO (IxVMIOWorld)
open IxCC.AiurBackend.BigNatWholeProof
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.BigNatBoundChain
open IxCC.AiurBackend.FirPassCompose (FirChain)
open IxCC.AiurBackend.ParamsEntry
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire (DigestWords)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.IxVM.CompiledVerifyBridge hiding Fp
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.Frontend
open IxCCAiur.Frontend.Semantics

/-! ## Section 1: Generic 9-Argument `VerifyParams` Frontend Compiler Bridge -/

/-- Type of a pure 9-argument `VerifyParams` circuit verifier matching the `--params-entry` ABI. -/
abbrev PureFrontendFn : Type :=
  IxCCAiur.IxVM.VerifyParams → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

/-- Front-half source-to-Lean agreement for a pure 9-argument frontend verifier `verFn`. -/
structure FrontFrontendAgreement (verFn : PureFrontendFn)
    (cfg : IxCC.Recheck.Config) (Psrc : IxCC.Src.Program) (c : IxCC.Recheck.Cert)
    (front : IxCC.Recheck.FrontFir) (idx : Nat) (srcRoot : IxCC.Src.CId)
    (desc : ParamsDesc) (P4 : Program) : Prop where
  covered : front.CoveredFO cfg c idx 9
  agrees : ∀ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : DigestWords),
    p.allKeysLt32 → p.allHintsLt56 → digestAllLt32 d →
    ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
      IxCC.Recheck.StructuredArgs front srcArgs (firEncParams P4 desc p :: firEncDigestArgs d) ∧
      IxCC.Src.run front.src kSrc srcRoot srcArgs = .ok vSrc ∧
      IxCC.Src.readbackAll front.src vSrc =
        some (.nat (verFn (toPureVerifyParams p) d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7))

/-- Bridge a terminating `Fir.run front.fir k root ... = .ok (.lit (.nat 1))` through
`IxCC.Recheck.verify_of_fir_run_one` and `FrontFrontendAgreement` to `verFn = 1`. -/
theorem frontend_eq_one_of_fir_run_one
    {verFn : PureFrontendFn}
    {cfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {c : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {idx : Nat} {rootAddr : IxCC.Ixon.Address}
    {srcRoot : IxCC.Src.CId} {root : FunId} {desc : ParamsDesc} {P4 : Program}
    (hFront : IxCC.Recheck.runFir cfg Psrc c = .ok front)
    (hsrc : front.src.roots[idx]? = some (rootAddr, srcRoot))
    (hexp : front.fir.exports[idx]? = some root)
    (hFrontAgree : FrontFrontendAgreement verFn cfg Psrc c front idx srcRoot desc P4)
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d : DigestWords}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : digestAllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root (firEncParams P4 desc p :: firEncDigestArgs d) =
      .ok (.lit (.nat 1))) :
    verFn (toPureVerifyParams p) d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 := by
  obtain ⟨srcArgs, kSrc, vSrc, hArgs, hSrcRun, hRb⟩ := hFrontAgree.agrees p d hKeys hHints hdLt
  exact IxCC.Recheck.verify_of_fir_run_one hFront hsrc hexp hArgs hFrontAgree.covered
    ⟨kSrc, vSrc, hSrcRun, hRb⟩ hrun

/-- Whole-entry certified compiler certificate for a 9-argument frontend verifier `verFn`
(`verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, or `verifyElabIxonLitePure`), reusing the exact
`ParamsEntrySound` + `BigNatBoundChain` + `FirChain` backend gate of `CertifiedIxVMLinked`. -/
structure CertifiedFrontendLinked (verFn : PureFrontendFn)
    (front : IxCC.AiurBackend.Driver.Front) (idx : Nat) where
  linked : IxCC.AiurBackend.Driver.TypedLinked
  opts : IxVMBuildOptions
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
  P4 : Program
  fplan : IxCC.AiurBackend.FuelErase.FuelPlan
  minFuel : Nat
  isDead : CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirChain levels.fir P1 P2 P3 P4 fplan minFuel isDead origOf
  hRetained : fplan.get? root = none
  shape : ShapeCert
  sched : CircuitSchedule
  lp : LoweredProgram
  bindings : List (FunId × String)
  wBig : World Fp
  bindSlope : Nat
  bindSlack : Nat
  hGate : checkIxVMCertifiedLinked linked opts (functionsOnly P4) shape = true
  hLow : BigLoweredWorld (functionsOnly P4) shape sched lp linked.bigNatPlan
    wBig (bindings.map Prod.fst)
  hBound : ∀ g chip, (g, chip) ∈ bindings →
    BigBoundSoundRelative (functionsOnly P4) shape linked.bigNatPlan wBig
      g chip bindSlope bindSlack
  fd : Fun
  hFun : (functionsOnly P4).fun? root = some fd
  hSz : root < (functionsOnly P4).size
  desc : ParamsDesc
  hDesc : desc.matches (functionsOnly P4) shape root = true
  hClean : paramsBigRepClean (functionsOnly P4) shape linked.bigNatPlan desc root = true
  hIxIO : IxVMIOWorld wBig
  hReaders : ParamsReadersWorld wBig desc
  hParamsEntry : WorldHasFn wBig paramsEntry paramsEntryParamNames
    (IxCC.AiurBackend.Lower.qualifyExprF Fp (paramsEntryBody desc (funName root)))
  hEntryTransfer : ∀ (d : Fields8) (h' : Heap Fp),
    EvalFn linked.prepared.environment.source.world publicEntry
      [.tuple (List.ofFn fun i => .field (d i))] [] (.tuple []) h' →
    ∃ hBig', EvalFn wBig paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig'
  hFrontAgree : FrontFrontendAgreement verFn front.cfg front.input.program front.cert
    levels idx srcRoot desc (functionsOnly P4)

/-- Lift any accepted Aiur `EvalFn` on `c.publicEntry [digest8Value d8]` to `verFn = 1`
with all-channel `ByteListOk` under a depth-bounded `ptrEq` clock budget. -/
theorem CertifiedFrontendLinked.verify_eq_one_bounded
    {verFn : PureFrontendFn} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinked verFn front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig')
    {d8 : Fields8} {h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      c.publicEntry [.tuple (List.ofFn fun i => .field (d8 i))] [] (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := digestWordsOfFields8 d8
      let p' := toPureVerifyParams p
      digestAllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsByteListOk p' ∧
      verFn p' d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 := by
  obtain ⟨_, _, hne, hbc, _, _, _⟩ := checkIxVMCertifiedLinked_spec c.hGate
  obtain ⟨hBig', evBig⟩ := c.hEntryTransfer d8 h' ev
  obtain ⟨depth, H, hExt, hcap, hfuel, evN⟩ := hDepth d8 hBig' evBig
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntry_backward_big_bound_firChain c.firChain fieldCompatible64_goldilocks c.hLow
      hne hbc c.hIxIO c.hFun c.hSz c.hRetained hexp0 c.desc c.hDesc c.hClean
      c.hParamsEntry c.hReaders hExt hbud c.hBound hcap evN hfuel
  have hdEq : d = digestWordsOfFields8 d8 := digestWords_eq_of_digestToFields hds hdLt
  subst hdEq
  have hv := frontend_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport c.hFrontAgree
    hKeys hHints hdLt hrun0
  exact ⟨p, hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_all p, hv⟩

/-- Compiler-side soundness contract satisfied by any certified compiled frontend program. -/
def VerifiedFrontendProgram (verFn : PureFrontendFn)
    (source : Generic.Source Fp) (entry : String) : Prop :=
  ∀ (d8 : Digest8) (h' : Heap Fp),
    EvalFn source.world entry [digest8Value d8] [] (.tuple []) h' →
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      let d := digestWordsOfDigest8 d8
      ParamsByteListOk p ∧
      verFn p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1

theorem verifiedFrontendProgram_of_certified
    {verFn : PureFrontendFn} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinked verFn front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig') :
    VerifiedFrontendProgram verFn c.linked.prepared.environment.source c.publicEntry := by
  intro d8 h' ev
  obtain ⟨p, _, _, _, hOk, hv⟩ := c.verify_eq_one_bounded hbud hDepth ev
  exact ⟨toPureVerifyParams p, hOk, hv⟩

/-! ## Section 2: Unified Semantic Conclusions (`Parse`, `Elab`, `ElabStx`) -/

/-- Non-vacuous semantic conclusion for an accepted compiled `verifyParsePure` proof at `d8`. -/
def CompiledParseConclusion (d8 : Digest8) : Prop :=
  let d := digestWordsOfDigest8 d8
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    verifyParsePure p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
    ParseClaimSemantic p d

/-- Non-vacuous semantic conclusion for an accepted compiled `verifyElabPure` proof at `d8`. -/
def CompiledElabConclusion (d8 : Digest8) : Prop :=
  let d := digestWordsOfDigest8 d8
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    verifyElabPure p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
    ElabClaimSemantic p d

/-- Non-vacuous semantic conclusion for an accepted compiled `verifyElabStxPure` proof at `d8`. -/
def CompiledElabStxConclusion (d8 : Digest8) : Prop :=
  let d := digestWordsOfDigest8 d8
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    verifyElabStxPure p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
    ElabStxClaimSemantic p d

/-- Non-vacuous semantic conclusion for an accepted compiled `verifyElabIxonLitePure` proof at `d8`
    (composable with `IxVM` `Check` / `CheckEnv`). -/
def CompiledElabIxonLiteConclusion (d8 : Digest8) : Prop :=
  let d := digestWordsOfDigest8 d8
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    verifyElabIxonLitePure p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 ∧
    ElabIxonLiteClaimSemantic p d

/-! ## Section 3: Probabilistic CertiFRI Single-Run Soundness (with `.ixa` + VK Pinning) -/

private theorem frontend_facts_of_accepted_batch {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOk key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    Pinned.messagesOk key pre.headers.size pre.messages = true ∧
    Pinned.batchRowsOk key pre = true ∧
    (∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
    (∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ CertiFri.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
    CertiFri.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63 ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d) :=
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOk, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := CertiFri.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨?_, ?_, hheights, htwo, ?_, ?_⟩
  · rw [hpb, hms]; exact hmsg
  · rw [hpb]; exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    have := lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key)
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1) this
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

/-- Generic CertiFRI probabilistic single-run soundness for any certified compiled frontend
circuit `verFn` whose `verFn p d = 1` implies semantic conclusion `Concl d8`. -/
theorem compiled_frontend_package_single_run_soundness
    {verFn : PureFrontendFn} {Concl : Digest8 → Prop}
    (hSem : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d8 : Digest8),
      let d := digestWordsOfDigest8 d8
      ParamsByteListOk p →
      verFn p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1 →
      Concl d8)
    {source : Generic.Source Fp} {entry : String}
    (hProg : VerifiedFrontendProgram verFn source entry)
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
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
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ Concl d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hfacts, hclaimLen, himported, hcommit, L, hUnit⟩ :=
    compiledIxVMLink_of_checks hb hex hk hsys hdec hfixed hroot hpin
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  have hw : key.wireOk = true := by
    simp only [Pinned.keyOk, Bool.and_eq_true] at hkey; exact hkey.2
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, -⟩, -⟩ := hbase
  have hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw)
      (by simpa [Pinned.templateKey_eq] using hckT)
  have hfixedOk : sys.FixedOk := (CertiFri.Stark.System.admissible_sound hadm).1
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out => ?_⟩
  refine le_min (prob_le_one _ _ _) ?_
  refine (prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨hm, hr, hh, ht, hl, hcl⟩ :=
    frontend_facts_of_accepted_batch hsys hcommit hdecK hfixedOk hacc hpol
  obtain ⟨_, _, value, heap, _, _, _, _, hevalB, hrep⟩ :=
    evalFnBounded_of_fieldPlainBase L hS hm hr hh ht hl (hcl entryIdx d hc)
  rw [hUnit] at hrep
  cases hrep
  rename_i hnil
  cases hnil
  obtain ⟨p, hOk, hv⟩ := hProg d heap hevalB.toEvalFn
  exact hnot (hSem p d hOk hv)

/-- **End-to-End Certified `verifyParsePure` Single-Run Soundness (`E11`):**
composes `CertifiedFrontendLinked verifyParsePure`, `.ixa`/VK pinning, and CertiFRI
random-oracle extraction directly into `CompiledParseConclusion d`. -/
theorem compiled_frontend_parse_certified_soundness
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinked verifyParsePure front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig')
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledParseConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_single_run_soundness
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyParsePure_sound hv⟩)
    (verifiedFrontendProgram_of_certified c hbud hDepth)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **End-to-End Certified `verifyElabPure` Single-Run Soundness (`E11`):**
composes `CertifiedFrontendLinked verifyElabPure`, `.ixa`/VK pinning, and CertiFRI
random-oracle extraction directly into `CompiledElabConclusion d`. -/
theorem compiled_frontend_elab_certified_soundness
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinked verifyElabPure front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig')
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledElabConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_single_run_soundness
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabPure_sound hv⟩)
    (verifiedFrontendProgram_of_certified c hbud hDepth)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **End-to-End Certified `verifyElabStxPure` Single-Run Soundness (`E11`):**
composes `CertifiedFrontendLinked verifyElabStxPure`, `.ixa`/VK pinning, and CertiFRI
random-oracle extraction directly into `CompiledElabStxConclusion d`. -/
theorem compiled_frontend_elab_stx_certified_soundness
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinked verifyElabStxPure front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig')
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledElabStxConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_single_run_soundness
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabStxPure_sound hv⟩)
    (verifiedFrontendProgram_of_certified c hbud hDepth)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **End-to-End Certified `verifyElabIxonLitePure` Single-Run Soundness (`E11` + `E12-lite`):**
composes `CertifiedFrontendLinked verifyElabIxonLitePure`, `.ixa`/VK pinning, and CertiFRI
random-oracle extraction directly into `CompiledElabIxonLiteConclusion d`, binding Lean surface
syntax to canonical `Ixon.Constant` (`Check`) / `AssumptionTree` Merkle root (`CheckEnv`). -/
theorem compiled_frontend_elab_ixon_lite_certified_soundness
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinked verifyElabIxonLitePure front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields8) (hBig' : Heap Fp),
      EvalFn c.wBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig' →
      ∃ (depth : Nat) (H : Heap Fp),
        Heap.Extends hBig' H ∧
        (∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
          (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
          BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
            (bigFast (functionsOnly c.P4) c.shape) H
            (.base (.data dId)) v w →
          firValCtorDepth v ≤ valCap) ∧
        (c.bindSlope + 1) * depth + Nat.max c.bindSlack (ptrSlope * valCap + ptrSlack) ≤ c.minFuel ∧
        EvalFnN c.wBig depth c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig')
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf c.linked.prepared.environment.source c.publicEntry groups = .ok ⟨id, cert⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8]
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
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
              ∃ d : Digest8, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_single_run_soundness
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabIxonLitePure_sound hv⟩)
    (verifiedFrontendProgram_of_certified c hbud hDepth)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-! ## Section 4: Axiom Audit Fences -/

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinked.verify_eq_one_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedFrontendLinked.verify_eq_one_bounded

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_parse_certified_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_parse_certified_soundness

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_certified_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_certified_soundness

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_stx_certified_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_stx_certified_soundness

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_certified_soundness

end IxCCAiur.Frontend.CompiledEndToEnd
