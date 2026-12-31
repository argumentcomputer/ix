import IxCCAiur.Frontend.Semantics
import IxCCAiur.IxVM.CompiledVerifyBridge
import IxCCAiur.IxVM.CompiledChain
import IxCCAiur.IxVM.CompiledEndToEnd
import CryptixProofs.CertiFRI.P3.BitsDischarge
import CryptixProofs.CertiFRI.P3.SetupKeyedSim
import IxCCAiur.Compression.Refine.EndToEnd.FrontendLinkGate
import Aiur.MultiStarkBridgeV7
import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Cert.V7.Params

/-! # End-to-End Certified Soundness for Compiled `Ix.Frontend`

Instantiates the full certified compiler + `.ixa`/VK-pinning + CertiFRI probabilistic
random-oracle soundness stack for all four `VerifyParams`-based frontend circuits
(`IxCCAiur.Frontend.verifyParsePure`, `verifyElabPure`, `verifyElabStxPure`, and
`verifyElabIxonLitePure`), and composes `verifyElabIxonLitePure` end-to-end with compiled
`IxVM` (`Check` / `CheckEnv`) in `VSet.{u}`:

### Trust Boundary (Certified Elaboration Claim vs Kernel Soundness)
Each theorem below certifies **computational integrity of Lean-surface-syntax elaboration**:
an accepted STARK proof proves that the exact pure frontend verifier (`parseModuleBytesRaw`,
`elabModuleSyntaxCorePure`, and for `verifyElabIxonLitePure`, `IxonLite.compileClosedEnvLiteWith`)
mapped the BLAKE3-authenticated UTF-8 source text (or canonical syntax tree) to the committed
output digest. Just as in Lean's own TCB (where the elaborator is untrusted and only the kernel
establishes logical consistency), logical soundness and type-checking of the elaborated `Ixon`
terms are guaranteed by composing the `verifyElabIxonLitePure` output commitment (`outputAddr`)
directly into `IxVM` / `IxCK` (`Check` for `kind = 3`, `CheckEnv` for `kind = 2`).

1. **Section 1 — Compiler-to-Pure-Verifier Bridge (`FrontFrontendAgreement`, `CertifiedFrontendLinked`):**
   - Parameterized over any 17-argument `VerifyParams` frontend verifier `fn` (reusing
     `ParamsEntrySound`, `BigNatBoundChain`, `FirPassCompose.FirChain`,
     `IxCC.Recheck.verify_of_fir_run_one`, and `CompiledVerifyBridge.checkIxVMCertifiedLinked`).
   - `CertifiedFrontendLinked.verify_eq_one_bounded` lifts any accepted Aiur `EvalFn` on
     `[digest16Value d16]` directly to `fn (toPureVerifyParams p) d.lo.w0..d.hi.w7 = 1` with all-channel
     `ByteListOk`.
2. **Section 2 — Unified Non-Vacuous Frontend Conclusions (`CompiledParseConclusion`,
   `CompiledElabConclusion`, `CompiledElabStxConclusion`, `CompiledElabIxonLiteConclusion`):**
   - Discharges `ParseClaimSemantic`, `ElabClaimSemantic`, `ElabStxClaimSemantic`, and
     `ElabIxonLiteClaimSemantic` directly from `verify*Pure = 1`, composing with
     `Ix.Frontend.Circuit.Wire` injectivity (`encodeSyntaxAcc_injective`,
     `encodeAlphaEnv?_injective`) and `CertifiedBindings23.blake3PureWords_eq_hashModel`.
3. **Section 3 — Probabilistic Single-Run Certified Soundness (CertiFRI + `.ixa`/VK Pinning):**
   - `compiled_frontend_package_single_run_soundness` (generic over `verFn` & semantic `P`),
   - `compiled_frontend_parse_certified_soundness` (`verifyParsePure`),
   - `compiled_frontend_elab_certified_soundness` (`verifyElabPure`),
   - `compiled_frontend_elab_stx_certified_soundness` (`verifyElabStxPure`),
   - `compiled_frontend_elab_ixon_lite_certified_soundness` (`verifyElabIxonLitePure`).
4. **Section 4 — Axiom Audit Fences** for Sections 1–3.
5. **Section 5 — Zero-`hDepth` `CertifiedFrontendLinkedBelow` & Bounded Program Discharges:**
   - `CertifiedFrontendLinkedBelow`, `VerifiedFrontendProgramBoundedArgsWithCap`,
     `verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow{,_checkActivePtrEq}`.
6. **Section 6 — Zero-`hDepth` 16-Field `--params-entry` & 124-Bit Frontend Soundness:**
   - `compiled_frontend_elab_ixon_lite_certified_bits_124{,_withCap}`.
7. **Section 7 — Deterministic Frontend → `IxonLite` → Compiled `IxVM` Composition (`VSet.{u}`):**
   - `LiteEnvHashInv`, `compileClosedEnvLite_hashInv`, canonical `AssumptionTree` Merkle
     reconstruction, `compiled_frontend_ixon_lite_ixvm_{check,checkEnv}_composed_VSet`, and
     `FrontendIxVMComposedConclusion` / `frontendIxVMComposedConclusion_of_conclusions`.
8. **Section 8 — Probabilistic 123-Bit Two-Key Shared Byte-ROM E2E Composition:**
   - `compiled_frontend_ixon_lite_ixvm_e2e_bits_123{,_withCap}`.
9. **Section 9 — Axiom Locks** for Sections 5–8.

Zero `sorry`, zero deterministic extraction, standard axioms `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.Frontend.CompiledEndToEnd

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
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
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.IxVM.CompiledVerifyBridge hiding Fp
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.Frontend
open IxCCAiur.Frontend.Semantics

/-! ## Section 1: Generic 17-Argument `VerifyParams` Frontend Compiler Bridge -/

/-- Type of a pure 17-argument `VerifyParams` circuit verifier matching the `--params-entry` ABI
(full 64-byte `Addr64` digest: 16 `u32` words). -/
abbrev PureFrontendFn : Type :=
  IxCCAiur.IxVM.VerifyParams →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat

/-- Front-half source-to-Lean agreement for a pure 17-argument frontend verifier `verFn`. -/
structure FrontFrontendAgreement (verFn : PureFrontendFn)
    (cfg : IxCC.Recheck.Config) (Psrc : IxCC.Src.Program) (c : IxCC.Recheck.Cert)
    (front : IxCC.Recheck.FrontFir) (idx : Nat) (srcRoot : IxCC.Src.CId)
    (desc : ParamsDesc) (P4 : Program) : Prop where
  covered : front.CoveredFO cfg c idx 17
  agrees : ∀ (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) (d : Addr64),
    p.allKeysLt32 → p.allHintsLt56 → addr64AllLt32 d →
    ∃ (srcArgs : List IxCC.Src.Value) (kSrc : Nat) (vSrc : IxCC.Src.Value),
      IxCC.Recheck.StructuredArgs front srcArgs (firEncParams P4 desc p :: firEncAddr64Args d) ∧
      IxCC.Src.run front.src kSrc srcRoot srcArgs = .ok vSrc ∧
      IxCC.Src.readbackAll front.src vSrc =
        some (.nat (verFn (toPureVerifyParams p)
          d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7))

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
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d : Addr64}
    (hKeys : p.allKeysLt32) (hHints : p.allHintsLt56) (hdLt : addr64AllLt32 d)
    {k : Nat}
    (hrun : IxCC.Fir.run front.fir k root (firEncParams P4 desc p :: firEncAddr64Args d) =
      .ok (.lit (.nat 1))) :
    verFn (toPureVerifyParams p)
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  obtain ⟨srcArgs, kSrc, vSrc, hArgs, hSrcRun, hRb⟩ := hFrontAgree.agrees p d hKeys hHints hdLt
  exact IxCC.Recheck.verify_of_fir_run_one hFront hsrc hexp hArgs hFrontAgree.covered
    ⟨kSrc, vSrc, hSrcRun, hRb⟩ hrun

/-- Whole-entry certified compiler certificate for a 17-argument frontend verifier `verFn`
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
  hEntryTransfer : ∀ (d : Fields16) (h' : Heap Fp),
    EvalFn linked.prepared.environment.source.world publicEntry
      [.tuple (List.ofFn fun i => .field (d i))] [] (.tuple []) h' →
    ∃ hBig', EvalFn wBig paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig'
  hFrontAgree : FrontFrontendAgreement verFn front.cfg front.input.program front.cert
    levels idx srcRoot desc (functionsOnly P4)

/-- Compiler-side soundness contract satisfied by any certified compiled frontend program. -/
def VerifiedFrontendProgram (verFn : PureFrontendFn)
    (source : Generic.Source Fp) (entry : String) : Prop :=
  ∀ (d16 : Digest16) (h' : Heap Fp),
    EvalFn source.world entry [digest16Value d16] [] (.tuple []) h' →
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      let d := addr64OfDigest16 d16
      ParamsByteListOk p ∧
      verFn p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1

section CertifiedFrontendLinkedBounded

variable
    {verFn : PureFrontendFn} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinked verFn front idx)
    {ptrSlope ptrSlack valCap : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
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

include verFn front idx c ptrSlope ptrSlack valCap hbud hDepth in
/-- Lift any accepted Aiur `EvalFn` on `c.publicEntry [digest16Value d16]` to `verFn = 1`
with all-channel `ByteListOk` under a depth-bounded `ptrEq` clock budget. -/
theorem CertifiedFrontendLinked.verify_eq_one_bounded
    {d16 : Fields16} {h' : Heap Fp}
    (ev : EvalFn c.linked.prepared.environment.source.world
      c.publicEntry [.tuple (List.ofFn fun i => .field (d16 i))] [] (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsByteListOk p' ∧
      verFn p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  obtain ⟨_, _, hne, hbc, _, _, _⟩ := checkIxVMCertifiedLinked_spec c.hGate
  obtain ⟨hBig', evBig⟩ := c.hEntryTransfer d16 h' ev
  obtain ⟨depth, H, hExt, hcap, hfuel, evN⟩ := hDepth d16 hBig' evBig
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, k, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntry_backward_big_bound_firChain c.firChain fieldCompatible64_goldilocks c.hLow
      hne hbc c.hIxIO c.hFun c.hSz c.hRetained hexp0 c.desc c.hDesc c.hClean
      c.hParamsEntry c.hReaders hExt hbud c.hBound hcap evN hfuel
  have hdEq : d = addr64OfFields16 d16 := addr64_eq_of_addr64ToFields hds hdLt
  subst hdEq
  have hv := frontend_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport c.hFrontAgree
    hKeys hHints hdLt hrun0
  exact ⟨p, hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_all p, hv⟩

include verFn front idx c ptrSlope ptrSlack valCap hbud hDepth in
theorem verifiedFrontendProgram_of_certified :
    VerifiedFrontendProgram verFn c.linked.prepared.environment.source c.publicEntry := by
  intro d16 h' ev
  obtain ⟨p, _, _, _, hOk, hv⟩ := c.verify_eq_one_bounded hbud hDepth ev
  exact ⟨toPureVerifyParams p, hOk, hv⟩

end CertifiedFrontendLinkedBounded

/-! ## Section 2: Unified Semantic Conclusions (`Parse`, `Elab`, `ElabStx`, `ElabIxonLite`) -/

/-- Non-vacuous semantic conclusion for an accepted compiled `verifyParsePure` proof at `d16`. -/
def CompiledParseConclusion (d16 : Digest16) : Prop :=
  let d := addr64OfDigest16 d16
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    verifyParsePure p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    ParseClaimSemantic p d

/-- Non-vacuous semantic conclusion for an accepted compiled `verifyElabPure` proof at `d16`. -/
def CompiledElabConclusion (d16 : Digest16) : Prop :=
  let d := addr64OfDigest16 d16
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    verifyElabPure p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    ElabClaimSemantic p d

/-- Non-vacuous semantic conclusion for an accepted compiled `verifyElabStxPure` proof at `d16`. -/
def CompiledElabStxConclusion (d16 : Digest16) : Prop :=
  let d := addr64OfDigest16 d16
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    verifyElabStxPure p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    ElabStxClaimSemantic p d

/-- Non-vacuous semantic conclusion for an accepted compiled `verifyElabIxonLitePure` proof at `d16`
    (composable with `IxVM` `Check` / `CheckEnv`). -/
def CompiledElabIxonLiteConclusion (d16 : Digest16) : Prop :=
  let d := addr64OfDigest16 d16
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    verifyElabIxonLitePure p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    ElabIxonLiteClaimSemantic p d

/-! ## Section 3: Probabilistic CertiFRI Single-Run Soundness (with `.ixa` + VK Pinning) -/

private abbrev AcceptedBatchFacts (rowCap : Nat) (key : Key)
    (sys : System Goldilocks Digest) (pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest) : Prop :=
  Pinned.messagesOk key pre.headers.size pre.messages = true ∧
  Pinned.batchRowsOkWithCap rowCap key pre = true ∧
  (∀ q ∈ shardPairs pre,
    (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
    2 ^ q.2.1.logDegrees.getD q.2.2.2 0 = (sys.circuits.getD q.2.2.1 default).preprocessedHeight) ∧
  (∀ q ∈ shardPairs pre,
    q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity (F := Goldilocks)) ∧
  Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) sys pre + 1 < 2 ^ 63

private theorem fe_wireOk_of_pinnedKeyOk {k : Key} (hk : Pinned.keyOk k = true) :
    k.wireOk = true := by
  unfold Pinned.keyOk at hk
  simp only [Bool.and_eq_true] at hk
  exact hk.1.2

private theorem pinned_key_decode_and_fixedOk {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hsys : key.toPinnedSystem = some sys)
    (hcommit : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T]) :
    (∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d)) ∧
    Pinned.familySystem key = some (sys.withFixedCommit default) ∧
    (keyWith key default).check = true ∧
    (sys.withFixedCommit default).admissible = true ∧
    Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 5 (Pinned.aiurProfile key).bounds
      (sys.withFixedCommit default) = true ∧
    Cryptix.CertiFRI.Stark.Admissible.mainWidthOk (sys.withFixedCommit default) = true ∧
    (∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d)) ∧
    sys.FixedOk := by
  have hw := fe_wireOk_of_pinnedKeyOk hkey
  have hsysT := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hcommit
  have hfam : Pinned.familySystem key = some (sys.withFixedCommit default) := by
    simp [Pinned.familySystem, hfixed, Pinned.templateKey_eq, hsysT]
  simp only [Pinned.keyedBaseOk, hfixed, Bool.false_or, hfam, Bool.and_eq_true] at hbase
  obtain ⟨hckT, ⟨hadm, hpinOk⟩, hmainOk⟩ := hbase
  have hckT' : (keyWith key default).check = true := by
    simpa [Pinned.templateKey_eq] using hckT
  exact ⟨hsysT, hfam, hckT', hadm, hpinOk, hmainOk,
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hckT',
    (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1⟩

private theorem frontend_facts_of_accepted_batch_withCap {rowCap : Nat} {key : Key}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hks : key.toPinnedSystem = some sys)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hfixed : sys.FixedOk)
    {G : DomainSep.KeyedInput → Digest} {d : Digest} {o : ByteArray × ByteArray × ByteArray}
    (hacc : (Pinned.aiurProfile key).verifyBytesPinnedOf G (encodeKey (keyWith key d))
      o.1 o.2.1 o.2.2 = true)
    (hpol : Pinned.batchPolicyOkWithCap rowCap key o.2.1 o.2.2 = true) :
    let pre := (pinnedBatchOf o.2.2).batch.preamble
    AcceptedBatchFacts rowCap key sys pre ∧
    (∀ idx dd, ClaimsFor idx dd o.1 → batchClaimsFp pre = [claimFp idx dd]) := by
  have hsys := VerifyBytesPinnedImported.toPinnedSystem_keyWith hks hroot
  have hheights := VerifyBytesPinnedKeyed.heights_of_verifyBytesPinnedOf hdecK hsys hacc
  have htwo := VerifyBytesPinnedKeyed.twoAdic_of_verifyBytesPinnedOf hdecK hsys hfixed hacc
  obtain ⟨-, -, key', sys', expected, msgs, pb, hk', hs', -, hc, hm, hb, -, hchk, hcl, hms, -⟩ :=
    Profile.verifyBytesPinnedOf_accepts hacc
  rw [hdecK d] at hk'
  cases hk'
  rw [hsys d] at hs'
  cases hs'
  have hpb : pinnedBatchOf o.2.2 = pb := by simp [pinnedBatchOf, hb]
  simp only [Pinned.batchPolicyOkWithCap, hm, hb, Bool.and_eq_true] at hpol
  obtain ⟨⟨hmsg, hrows⟩, -⟩ := hpol
  simp only [Profile.pinnedBatchCheckOf, Profile.pinnedPreambleChecks, Bool.and_eq_true] at hchk
  obtain ⟨-, -, hlk⟩ := Cryptix.CertiFRI.Stark.Admissible.rowBudgetOk_spec hchk.1.2
  have hbs : Pinned.pinnedBuild key = some sys := by
    unfold Key.toPinnedSystem at hks
    split at hks
    · exact hks
    · cases hks
  refine ⟨⟨?_, ?_, hheights, htwo, ?_⟩, ?_⟩
  · rw [hpb, hms]
    exact hmsg
  · rw [hpb]
    exact hrows
  · rw [Pinned.aiurProfile_bounds hbs] at hlk
    rw [hpb]
    exact lt_of_le_of_lt (Nat.add_le_add_right hlk 1)
      (lookupRowsBudget_lt sys (Pinned.aiurSizeBounds key))
  · rintro idx dd ⟨cc, hdc, hcc⟩
    rw [hc] at hdc
    cases hdc
    rw [hpb, batchClaimsFp_eq, hcl]
    simp [hcc]

private theorem frontend_pin_facts_of_checks
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  cases Option.some.inj (hdec'.symm.trans hdec)
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  cases Option.some.inj (hdec''.symm.trans hdec)
  rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
  · rw [hfixed] at hnf
    cases hnf
  · cases Option.some.inj (hsys'.symm.trans hsys)
    cases Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
    exact ⟨hfacts, hclaimLen, himp⟩

private theorem frontend_programLink_of_cert_exact
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d)) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
      ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
        L.result = R.result ∧
        (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, cert⟩ := by
  intro T
  obtain ⟨hidOk, -, -, fm, hfm, P⟩ := formalKeyOfCertOf_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCertOf_fixedTableSem hk hsys
  rw [hfm] at hfm'
  cases hfm'
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan (certBytecodeOf cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := Ix.Cert.MultiStark.FormalKey.keyGraphSem_of_refines P.refines hsys
    fixedSem := hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }, rfl, rfl⟩⟩

/-- Generic CertiFRI probabilistic single-run soundness for any certified compiled frontend
circuit `verFn` whose `verFn p d = 1` implies semantic conclusion `Concl d16`. -/
theorem compiled_frontend_package_single_run_soundness
    {verFn : PureFrontendFn} {Concl : Digest16 → Prop}
    (hSem : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d16 : Digest16),
      let d := addr64OfDigest16 d16
      ParamsByteListOk p →
      verFn p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 →
      Concl d16)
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
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ Concl d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ :=
    frontend_pin_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, _⟩ :=
    frontend_programLink_of_cert_exact hb hex hk hsys (rootFactsTuple16_of_checks hroot)
  have hUnit : L.result = .tuple [] := hLres
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  obtain ⟨_, _, _, _, _, _, hdecK, hfixedOk⟩ :=
    pinned_key_decode_and_fixedOk hkey hbase hfixed hsys hcommit
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out =>
    le_min (prob_le_one _ _ _) ((prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out))⟩
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨⟨hm, hr, hh, ht, hl⟩, hcl⟩ := frontend_facts_of_accepted_batch_withCap hsys hcommit
    hdecK hfixedOk hacc (Pinned.batchPolicyOkWithCap_max .. ▸ hpol)
  rw [Pinned.batchRowsOkWithCap_max] at hr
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
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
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
    (hroot : rootChecksOfB cert [16]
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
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
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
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
    (hroot : rootChecksOfB cert [16]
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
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
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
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
    (hroot : rootChecksOfB cert [16]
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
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
    (hDepth : ∀ (d : Fields16) (hBig' : Heap Fp),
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
    (hroot : rootChecksOfB cert [16]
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
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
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


/-! ## Section 5: Zero-`hDepth` `CertifiedFrontendLinkedBelow` & Bounded Program Discharges -/

/-- **Depth-Capped Whole-Entry Certified Frontend Certificate (`CertifiedFrontendLinkedBelow`):**
Generalizes `CertifiedFrontendLinked` to:
- accept `CodecBytesBoundSound.BigBoundHookBelow ... maxDepth` (including `CertifiedBindings23Cert`),
- support both non-empty and empty `BigNatPlan`,
- support arbitrary public entry argument ABI `argsOf` (both `[Field; 16]` tuple and 16-scalar `--params-entry`),
- carry depth- and heap-extension-preserving `hEntryTransferN`, eliminating `hDepth` completely. -/
structure CertifiedFrontendLinkedBelow (verFn : PureFrontendFn)
    (front : IxCC.AiurBackend.Driver.Front) (idx : Nat)
    (argsOf : Fields16 → List (SourceValue Fp)) where
  linked : IxCC.AiurBackend.Driver.TypedLinked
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
  boundFids : List FunId
  wBig : World Fp
  bindSlope : Nat
  bindSlack : Nat
  maxDepth : Nat
  hBigCore : bigCoreProgram (functionsOnly P4) shape linked.bigNatPlan = true
  hLow : BigLoweredWorld (functionsOnly P4) shape sched lp linked.bigNatPlan
    wBig boundFids
  hBound : linked.bigNatPlan.isEmpty = false →
    IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly P4) shape
      linked.bigNatPlan wBig boundFids (some (bindSlope, bindSlack)) maxDepth
  hEmpty : linked.bigNatPlan.isEmpty = true → boundFids = []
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
  hEntryTransferN : ∀ (depth : Nat) (d : Fields16) (h' : Heap Fp),
    EvalFnN linked.prepared.environment.source.world depth publicEntry
      (argsOf d) [] (.tuple []) h' →
    ∃ (dBig : Nat) (hBig' : Heap Fp),
      dBig ≤ depth ∧
      Heap.Extends hBig' h' ∧
      EvalFnN wBig dBig paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig'
  hFrontAgree : FrontFrontendAgreement verFn front.cfg front.input.program front.cert
    levels idx srcRoot desc (functionsOnly P4)

/-- Lift any `CertifiedFrontendLinked` equipped with a depth- and heap-extension-preserving
entry transfer into `CertifiedFrontendLinkedBelow` at any `maxDepth`. -/
def CertifiedFrontendLinked.toBelow
    {verFn : PureFrontendFn} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinked verFn front idx) (maxDepth : Nat)
    (hEntryTransferN : ∀ (depth : Nat) (d : Fields16) (h' : Heap Fp),
      EvalFnN c.linked.prepared.environment.source.world depth c.publicEntry
        [.tuple (List.ofFn fun i => .field (d i))] [] (.tuple []) h' →
      ∃ (dBig : Nat) (hBig' : Heap Fp),
        dBig ≤ depth ∧
        Heap.Extends hBig' h' ∧
        EvalFnN c.wBig dBig c.paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig') :
    CertifiedFrontendLinkedBelow verFn front idx
      (fun d => [.tuple (List.ofFn fun i => .field (d i))]) where
  linked := c.linked
  publicEntry := c.publicEntry
  paramsEntry := c.paramsEntry
  levels := c.levels
  hRunFir := c.hRunFir
  rootAddr := c.rootAddr
  srcRoot := c.srcRoot
  root := c.root
  hSrcRoot := c.hSrcRoot
  hFirExport := c.hFirExport
  P1 := c.P1
  P2 := c.P2
  P3 := c.P3
  P4 := c.P4
  fplan := c.fplan
  minFuel := c.minFuel
  isDead := c.isDead
  origOf := c.origOf
  firChain := c.firChain
  hRetained := c.hRetained
  shape := c.shape
  sched := c.sched
  lp := c.lp
  boundFids := c.bindings.map Prod.fst
  wBig := c.wBig
  bindSlope := c.bindSlope
  bindSlack := c.bindSlack
  maxDepth := maxDepth
  hBigCore := (checkIxVMCertifiedLinked_spec c.hGate).2.2.2.1
  hLow := c.hLow
  hBound := fun _ =>
    IxCC.AiurBackend.BoundHookBelow.bigBoundHookBelow_of_bigBoundHookCap
      (IxCC.AiurBackend.BoundHookBelow.bigBoundHookCap_of_bigBoundHook maxDepth
        (bigBoundHook_of_relative (Nat.le_refl c.bindSlack) c.hBound))
  hEmpty := fun h => absurd h (by rw [(checkIxVMCertifiedLinked_spec c.hGate).2.2.1]; decide)
  fd := c.fd
  hFun := c.hFun
  hSz := c.hSz
  desc := c.desc
  hDesc := c.hDesc
  hClean := c.hClean
  hIxIO := c.hIxIO
  hReaders := c.hReaders
  hParamsEntry := c.hParamsEntry
  hEntryTransferN := hEntryTransferN
  hFrontAgree := c.hFrontAgree

/-- Depth- and ROM-bounded compiler-side soundness contract at explicit verifier row cap `rowCap`
(`rowCap ≤ 2^39`) for a compiled frontend verifier `verFn`. -/
def VerifiedFrontendProgramBoundedArgsWithCap (rowCap : Nat) (verFn : PureFrontendFn)
    (source : Generic.Source Fp) (entry : String)
    (argsOf : Digest16 → List (SourceValue Fp))
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  ∀ (d16 : Digest16) (rom : Aiur.WidthROM Fp) (rows : List (Aiur.Circuit.WeightedRow Fp))
    (heap : Heap Fp),
    rom.Valid →
    rom.entries.length ≤ rowCap →
    rows.length ≤ rowCap →
    Aiur.HeapInROM (cert.compiled.traceROM rom) heap →
    (cert.compiled.traceROM rom).Valid →
    Generic.OpenSource.EvalFnBounded source.world
      (depthCallBound cert rows.length) entry (argsOf d16) [] (.tuple []) heap →
    ∃ p : IxCCAiur.IxVM.VerifyParams,
      let d := addr64OfDigest16 d16
      ParamsByteListOk p ∧
      verFn p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1

/-- Depth- and ROM-bounded compiler-side soundness contract at `rowCap = 2^39`. -/
abbrev VerifiedFrontendProgramBoundedArgs (verFn : PureFrontendFn)
    (source : Generic.Source Fp) (entry : String)
    (argsOf : Digest16 → List (SourceValue Fp))
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  VerifiedFrontendProgramBoundedArgsWithCap (2 ^ 39) verFn source entry argsOf cert

/-- Depth- and ROM-bounded compiler-side contract for the 16-scalar-field `--params-entry` ABI
at explicit row cap `rowCap`. -/
abbrev VerifiedFrontendProgramFields16BoundedWithCap (rowCap : Nat) (verFn : PureFrontendFn)
    (source : Generic.Source Fp) (entry : String)
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn source entry
    (fun d => (List.ofFn d).map .field) cert

/-- Depth- and ROM-bounded compiler-side contract for the 16-scalar-field `--params-entry` ABI
at `rowCap = 2^39`. -/
abbrev VerifiedFrontendProgramFields16Bounded (verFn : PureFrontendFn)
    (source : Generic.Source Fp) (entry : String)
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id) : Prop :=
  VerifiedFrontendProgramBoundedArgs verFn source entry (fun d => (List.ofFn d).map .field) cert

/-- Any unbounded `VerifiedFrontendProgram` satisfies `VerifiedFrontendProgramBoundedArgs`. -/
theorem VerifiedFrontendProgram.toBounded {verFn : PureFrontendFn}
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (h : VerifiedFrontendProgram verFn source entry) :
    VerifiedFrontendProgramBoundedArgs verFn source entry (fun d => [digest16Value d]) cert :=
  fun d16 _ _ heap _ _ _ _ _ hevalB => h d16 heap hevalB.toEvalFn

section CertifiedBelowNoCap

variable
    {verFn : PureFrontendFn} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedFrontendLinkedBelow verFn front idx argsOf)
    {id : String → Except String Nat}
    (cert : Ix.Cert.ProgramBridge.CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)

include verFn front idx argsOf c id cert ptrSlope ptrSlack hbud in
/-- **Automatic `hDepth`-Free Compiler-to-PureFrontendFn Bridge:**
lifts any CertiFRI/Aiur-extracted `EvalFnBounded` at `depthCallBound cert rows.length`
with `HeapInROM (cert.compiled.traceROM rom) h'` and `(cert.compiled.traceROM rom).Valid` to
`verFn = 1` with all-channel `ByteListOk`. -/
theorem CertifiedFrontendLinkedBelow.verify_eq_one_of_evalFnBounded
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h')
    (hMaxDepth : Ix.Cert.ProgramBridge.depthCallBound cert rows.length ≤ c.maxDepth)
    (hFuel :
      (c.bindSlope + 1) * Ix.Cert.ProgramBridge.depthCallBound cert rows.length +
        Nat.max c.bindSlack
          (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
            ptrSlack) ≤ c.minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsByteListOk p' ∧
      verFn p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 := by
  have evN := EvalFnN.ofEvalFnBounded evB
  obtain ⟨dBig, hBig', hdBig, hExt, evBig⟩ := c.hEntryTransferN _ d16 h' evN
  have hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
      (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
      BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
        (bigFast (functionsOnly c.P4) c.shape) h' (.base (.data dId)) v w →
      firValCtorDepth v ≤
        IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) :=
    fun _ _ _ hptr hbtvr =>
      IxCC.AiurBackend.BigNatChainBridge.btvr_firValCtorDepth_le_romValDepthBound
        hromValid hcells hptr hbtvr
  have hdBigCap : dBig ≤ c.maxDepth := hdBig.trans hMaxDepth
  have hFuelBig :
      (c.bindSlope + 1) * dBig +
        Nat.max c.bindSlack
          (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
            ptrSlack) ≤ c.minFuel := by
    have hmul : (c.bindSlope + 1) * dBig ≤
        (c.bindSlope + 1) * Ix.Cert.ProgramBridge.depthCallBound cert rows.length :=
      Nat.mul_le_mul_left (c.bindSlope + 1) hdBig
    omega
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, _, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntry_backward_big_bound_firChain_below c.firChain fieldCompatible64_goldilocks c.hLow
      c.hBigCore c.hIxIO c.hFun c.hSz c.hRetained hexp0 c.desc c.hDesc c.hClean
      c.hParamsEntry c.hReaders hExt hbud c.hBound c.hEmpty hdBigCap hcap evBig hFuelBig
  have hdEq : d = addr64OfFields16 d16 := addr64_eq_of_addr64ToFields hds hdLt
  subst hdEq
  have hv := frontend_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport c.hFrontAgree
    hKeys hHints hdLt hrun0
  exact ⟨p, hdLt, hKeys, hHints, byteListOk_toPureVerifyParams_all p, hv⟩

include verFn front idx argsOf c id cert ptrSlope ptrSlack hbud in
/-- Discharge `VerifiedFrontendProgramBoundedArgs` at `rowCap = 2^39`. -/
theorem verifiedFrontendProgramBoundedArgs_of_certifiedBelow
    (hDepthCap :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 = true) :
    VerifiedFrontendProgramBoundedArgs verFn
      c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d16 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ := c.verify_eq_one_of_evalFnBounded cert hbud hcells hromValid evB
    ((depthCallBound_le_groupedCallDepth cert hrowsLen).trans hDepthCap)
    (groupedClockBoundVal_le_of_checkStaticHfuelParametric_traceROM cert hHfuel hromLen hrowsLen)
  exact ⟨toPureVerifyParams p, hOk, hv⟩

section Hfuel55

variable
    (hMaxDepth : 2 ^ 55 + 1 ≤ c.maxDepth)
    (hHfuel55 :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuel55 false c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth 0
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        = true)

include verFn front idx argsOf c id cert ptrSlope ptrSlack hbud hMaxDepth hHfuel55 in
/-- Static `2^55` `hfuel` discharge for `CertifiedFrontendLinkedBelow`. -/
theorem CertifiedFrontendLinkedBelow.verify_eq_one_of_checkStaticHfuel55
    {d16 : Fields16} {rom : Aiur.WidthROM Fp} {rows : List (Aiur.Circuit.WeightedRow Fp)}
    {h' : Heap Fp}
    (hromLen : rom.entries.length ≤ 2 ^ 39)
    (hrowsLen : rows.length ≤ 2 ^ 39)
    (hcells : Aiur.HeapInROM (cert.compiled.traceROM rom) h')
    (hromValid : (cert.compiled.traceROM rom).Valid)
    (evB : Aiur.Generic.OpenSource.EvalFnBounded c.linked.prepared.environment.source.world
      (Ix.Cert.ProgramBridge.depthCallBound cert rows.length) c.publicEntry (argsOf d16) []
      (.tuple []) h') :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsByteListOk p' ∧
      verFn p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  c.verify_eq_one_of_evalFnBounded cert hbud hcells hromValid evB
    (Nat.le_of_succ_le (depthCallBound_add_one_le_of_checkStaticHfuel55 cert hHfuel55 hrowsLen hMaxDepth))
    (groupedClockBoundVal_le_of_checkStaticHfuel55_traceROM cert hHfuel55 hromLen hrowsLen)

include verFn front idx argsOf c id cert ptrSlope ptrSlack hbud hMaxDepth hHfuel55 in
/-- Discharge `VerifiedFrontendProgramBoundedArgs` at `2^55` static fuel gate (`checkStaticHfuel55`). -/
theorem verifiedFrontendProgramBoundedArgs_of_certifiedBelow_hfuel55 :
    VerifiedFrontendProgramBoundedArgs verFn
      c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d16 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_checkStaticHfuel55 cert hbud hMaxDepth hHfuel55
      hromLen hrowsLen hcells hromValid evB
  exact ⟨toPureVerifyParams p, hOk, hv⟩

end Hfuel55

end CertifiedBelowNoCap

section CertifiedBelowWithCap

variable
    {rowCap : Nat} {verFn : PureFrontendFn} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedFrontendLinkedBelow verFn front idx argsOf)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)

section Parametric

variable
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 = true)

include rowCap verFn front idx argsOf c id cert ptrSlope ptrSlack hbud hDepthCap hHfuel in
/-- Static parametric `hfuel` discharge for `CertifiedFrontendLinkedBelow` (`rowCap ≤ 2^39`). -/
theorem CertifiedFrontendLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric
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
      let d := addr64OfFields16 d16
      let p' := toPureVerifyParams p
      addr64AllLt32 d ∧
      p.allKeysLt32 ∧
      p.allHintsLt56 ∧
      ParamsByteListOk p' ∧
      verFn p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 :=
  c.verify_eq_one_of_evalFnBounded cert hbud hcells hromValid evB
    ((depthCallBound_le_groupedCallDepth cert hrowsLen).trans hDepthCap)
    (groupedClockBoundVal_le_of_checkStaticHfuelParametric_traceROM cert hHfuel hromLen hrowsLen)

include rowCap verFn front idx argsOf c id cert ptrSlope ptrSlack hbud hDepthCap hHfuel in
/-- Discharge `VerifiedFrontendProgramBoundedArgsWithCap rowCap` from `CertifiedFrontendLinkedBelow`
and static depth/fuel checks (`groupedCallDepth` and `checkStaticHfuelParametric`), ZERO `hDepth`. -/
theorem verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow :
    VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn
      c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d16 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  obtain ⟨p, _, _, _, hOk, hv⟩ :=
    c.verify_eq_one_of_checkStaticHfuelParametric cert hbud hDepthCap hHfuel
      hromLen hrowsLen hcells hromValid evB
  exact ⟨toPureVerifyParams p, hOk, hv⟩

end Parametric

include rowCap verFn front idx argsOf c id cert in
/-- Discharge `VerifiedFrontendProgramBoundedArgsWithCap rowCap` and `BigPtrEqClockBudgetRelative`
from `checkActivePtrEqCtorBounded`, ZERO `hDepth` and ZERO `hbud`. -/
theorem verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq
    (hPtrEq :
      IxCC.AiurBackend.CertifiedBuild.checkActivePtrEqCtorBounded (functionsOnly c.P4)
        c.shape c.sched c.linked.bigNatPlan = true)
    (hDepthCap :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack
        (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (functionsOnly c.P4)
          c.shape c.sched c.linked.bigNatPlan)
        (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlack (functionsOnly c.P4)
          c.shape c.sched c.linked.bigNatPlan)
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums
          (IxCC.AiurBackend.CertifiedBuild.activePtrEqSlope (functionsOnly c.P4)
            c.shape c.sched c.linked.bigNatPlan) rowCap)
        0 = true) :
    VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn
      c.linked.prepared.environment.source c.publicEntry argsOf cert :=
  verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow c cert
    (IxCC.AiurBackend.CertifiedBuild.bigPtrEqClockBudgetRelative_of_checkActivePtrEqCtorBounded
      (bigCoreProgram_checked c.hBigCore) hPtrEq)
    hDepthCap hHfuel

end CertifiedBelowWithCap

/-! ## Section 6: Zero-`hDepth` 16-Field `--params-entry` & 124-Bit Frontend Soundness -/

private theorem compiledCert_sigma_cast {source : Generic.Source Fp} {entry : String}
    {P : ∀ {id : String → Except String Nat}, CompiledCertOf source entry id → Prop}
    {id₁ id₂ : String → Except String Nat}
    {c₁ : CompiledCertOf source entry id₁} {c₂ : CompiledCertOf source entry id₂}
    (hEq : (⟨id₁, c₁⟩ : Σ i, CompiledCertOf source entry i) = ⟨id₂, c₂⟩)
    (h : P c₂) : P c₁ := by
  cases hEq
  exact h

section FrontendPackageWithCap

variable
    {verFn : PureFrontendFn} {Concl : Digest16 → Prop}
    (hSem : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d16 : Digest16),
      let d := addr64OfDigest16 d16
      ParamsByteListOk p →
      verFn p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 →
      Concl d16)
    {rowCap : Nat}
    {source : Generic.Source Fp} {entry : String}

include verFn Concl hSem rowCap source entry in
/-- Lift `BatchStatementHoldsFieldPlainBase` under `Pinned.batchRowsOkWithCap rowCap` directly
through `evalFnBoundedCells_of_fieldPlainBase_withCap` and `VerifiedFrontendProgramBoundedArgsWithCap`. -/
theorem frontendConcl_of_fieldPlainBase_bounded_withCap
    {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {entryIdx : Nat}
    {argsOf : Digest16 → List (SourceValue Fp)}
    (L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d))
    (hProg : VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn source entry argsOf L.cert)
    (hUnit : L.result = .tuple [])
    {B : Cryptix.CertiFRI.Stark.BatchBounds}
    {pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest} {d : Digest16}
    (hS : BatchStatementHoldsFieldPlainBase
      GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre)
    (hm : Pinned.messagesOk key pre.headers.size pre.messages = true)
    (hr : Pinned.batchRowsOkWithCap rowCap key pre = true)
    (hh : ∀ q ∈ shardPairs pre,
      (sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ (q.2.1.logDegrees.getD q.2.2.2 0) = (sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (ht : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ Cryptix.CertiFRI.TwoAdicOps.twoAdicity Goldilocks)
    (hl : Cryptix.CertiFRI.Stark.Admissible.preambleRows (fun ci => ci.graph.lookups.size) sys pre + 1 < 2 ^ 63)
    (hc : batchClaimsFp pre = [claimFp entryIdx d]) :
    Concl d := by
  obtain ⟨rom, rows, value, heap, hvalid, hromLen, hrowsLen, _, _, hevalB, hrep, hcells, hromValid⟩ :=
    evalFnBoundedCells_of_fieldPlainBase_withCap L hS hm hr hh ht hl hc
  rw [hUnit] at hrep
  cases hrep
  rename_i hnil
  cases hnil
  obtain ⟨p, hOk, hv⟩ := hProg d rom rows heap hvalid hromLen hrowsLen hcells hromValid hevalB
  exact hSem p d hOk hv

include verFn Concl hSem rowCap source entry in
/-- **Parametric `rowCap` Core Bounded Single-Run Frontend Soundness (Arbitrary `argsOf` & `RootFactsOf`):**
bounds the failure probability under `AcceptedBatchInWithCap rowCap` by `min 1 (tightBound ...)`. -/
theorem compiled_frontend_package_args_single_run_soundness_bounded_withCap
    {argsOf : Digest16 → List (SourceValue Fp)}
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn source entry argsOf cert)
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
    (R : RootFactsOf cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hUnit : R.result = .tuple [])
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ Concl d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ := frontend_pin_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ := frontend_programLink_of_cert_exact hb hex hk hsys R
  have hProgL := compiledCert_sigma_cast
    (P := fun c => VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn source entry argsOf c)
    hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  obtain ⟨_, _, _, _, _, _, hdecK, hfixedOk⟩ :=
    pinned_key_decode_and_fixedOk hkey hbase hfixed hsys hcommit
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out =>
    le_min (prob_le_one _ _ _) ((prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out))⟩
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨⟨hm, hr, hh, ht, hl⟩, hcl⟩ :=
    frontend_facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk hacc hpol
  exact hnot (frontendConcl_of_fieldPlainBase_bounded_withCap hSem L hProgL (hLres.trans hUnit)
    hS hm hr hh ht hl (hcl entryIdx d hc))

include verFn Concl hSem rowCap source entry in
/-- **Parametric `rowCap` Bounded Single-Run Frontend Soundness (16-Scalar-Field `--params-entry` ABI).** -/
theorem compiled_frontend_package_fields16_single_run_soundness_bounded_withCap
    {groups : List (String × List String)}
    {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id}
    (hProg : VerifiedFrontendProgramFields16BoundedWithCap rowCap verFn source entry cert)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ Concl d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  rw [callableIndexFast_eq] at hroot
  exact compiled_frontend_package_args_single_run_soundness_bounded_withCap hSem hProg
    hb hex hk hsys hdec hkey hbase hplain hfixed (rootFactsFields16_of_checks hroot)
    (rootFactsFields16_of_checks_result hroot) hpin hT hbl hqn hqpow s₀

include verFn Concl hSem rowCap source entry in
/-- **Per-Chip Parametric `rowCap` Core Bounded Single-Run Frontend Soundness over Arbitrary `ex`
& `argsOf`:**
Per-chip degree-budget companion to
`compiled_frontend_package_args_single_run_soundness_bounded_withCap` (`buildFromExportPerChip`,
`formalKeyOfCertPerChip`, `checkCompiledIxVMKeyPinPerChip`). -/
theorem compiled_frontend_package_args_single_run_soundness_bounded_withCap_fromExport_perChip
    {argsOf : Digest16 → List (SourceValue Fp)}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn source entry argsOf pc.cert)
    {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf pc.cert (Ix.Cert.MultiStark.FormalKey.callableIndexOf (certBytecodeOf pc.cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hUnit : R.result = .tuple [])
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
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
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  obtain ⟨hfacts, hclaimLen, himported⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hLres, hLcert⟩ :=
    programLink_formalKey_exact_fromExport_perChip hb hk hsys R
  have hProgL := compiledCert_sigma_cast
    (P := fun c => VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn source entry argsOf c)
    hLcert hProg
  obtain ⟨-, -, -, -, verifyM, hcomp, hbound⟩ :=
    Pinned.soundness_verifyBatchBytes_imported_field_base_tight hdec hkey hbase hplain hfixed hsys
      hT hcommit hbl hqn hqpow s₀
  obtain ⟨_, _, _, _, _, _, hdecK, hfixedOk⟩ :=
    pinned_key_decode_and_fixedOk hkey hbase hfixed hsys hcommit
  refine ⟨hfacts, hclaimLen, himported, verifyM, hcomp, fun A adv Q W hQ hW out =>
    le_min (prob_le_one _ _ _) ((prob_mono (fun r l hE => ?_) _ _).trans (hbound A adv Q W hQ hW out))⟩
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hE
  refine ⟨⟨G, hG, hacc⟩, fun hS => ?_⟩
  obtain ⟨⟨hm, hr, hh, ht, hl⟩, hcl⟩ :=
    frontend_facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk hacc hpol
  exact hnot (frontendConcl_of_fieldPlainBase_bounded_withCap hSem L hProgL (hLres.trans hUnit)
    hS hm hr hh ht hl (hcl entryIdx d hc))

include verFn Concl hSem rowCap source entry in
/-- **Per-Chip Parametric `rowCap` Bounded Single-Run Frontend Soundness
(16-Scalar-Field `--params-entry` ABI, `buildFromExportPerChip`).** -/
theorem compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedFrontendProgramFields16BoundedWithCap rowCap verFn source entry pc.cert)
    {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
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
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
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
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) := by
  rw [callableIndexFast_eq] at hroot
  exact compiled_frontend_package_args_single_run_soundness_bounded_withCap_fromExport_perChip
    hSem hProg hb hk hsys hdec hkey hbase hplain hfixed (rootFactsFields16_of_checks hroot)
    (rootFactsFields16_of_checks_result hroot) hpin hT hbl hqn hqpow s₀

include verFn Concl hSem rowCap source entry in
/-- **Per-Chip Parametric `rowCap` Bounded Single-Run Frontend Soundness
(16-Scalar-Field `--params-entry` ABI, `buildExportedOfPerChip`).** -/
theorem compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip source entry id}
    (hProg : VerifiedFrontendProgramFields16BoundedWithCap rowCap verFn source entry pc.cert)
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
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
      (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables) = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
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
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip
    hSem hProg (buildFromExportPerChip_of_buildExportedOfPerChip hb hex) hk hsys hdec hkey hbase
    hplain hfixed hroot hpin hT hbl hqn hqpow s₀

end FrontendPackageWithCap

private theorem fe_aiurProfile_shards_le (k : Key) :
    (Pinned.aiurProfile k).bounds.shards ≤ 2 ^ 16 := by
  unfold Pinned.aiurProfile Pinned.aiurBounds
  cases Pinned.pinnedBuild k with
  | none => simp [Pinned.aiurSizeBounds, MAX_BATCH_SHARDS]
  | some _ => simp [Pinned.aiurBoundsOf, Pinned.aiurSizeBounds, MAX_BATCH_SHARDS]

private theorem fe_budget_of_bits {k lam : ℕ} {p T : ℝ}
    (hkl : k ≤ lam) (hp : p ≤ T / 2 ^ lam) (hT : T ≤ 2 ^ k) :
    p ≤ 1 / (2 : ℝ) ^ (lam - k) :=
  hp.trans (div_two_pow_le_of_le hkl hT)

private theorem fe_single_run_tight_le_bits_124 {key : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} (hsys : key.toPinnedSystem = some sys)
    (hkey : Pinned.keyOk key = true) (hT : fixedTraceOk sys T = true) (Q W : ℕ) :
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
    min 1 (tightBound prof.bounds.shards NT N SQ Q W) ≤ work / 2 ^ 124 := by
  have hS : (Pinned.aiurProfile key).bounds.shards ≤ 2 ^ 16 := fe_aiurProfile_shards_le key
  have hw : key.wireOk = true := fe_wireOk_of_pinnedKeyOk hkey
  have hN := two_nt_add_pinnedBatchQueries_le_pow48 (fixedRootQueries_le_of_fixedTraceOk hT) hS
    (numQueries_lt_of_toPinnedSystem hw hsys)
  have hSQ := pinnedSQ_le_two_mul_16 sys (Pinned.aiurProfile key).bounds
    (fixedRootQueries GoldilocksExt3.starkModel sys T) hS
  exact tightBound_bits_124 _ _ _ _ Q W hS hN hSQ

section FrontendElabIxonLiteFields16WithCap

variable
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelow verifyElabIxonLitePure front idx
      (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        0 = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)

include rowCap front idx c ptrSlope ptrSlack hbud groups id cert ex entryIdx key sys
  packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
  hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- **Parametric `rowCap` Zero-`hDepth` Single-Run `verifyElabIxonLitePure` Soundness (16-Field ABI):**
eliminates open `hDepth` completely via `CertifiedFrontendLinkedBelow`, `rootChecksFields16B`, and
static `groupedCallDepth` / `checkStaticHfuelParametric`. -/
theorem compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap :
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
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_fields16_single_run_soundness_bounded_withCap
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabIxonLitePure_sound hv⟩)
    (verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow c cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

include rowCap front idx c ptrSlope ptrSlack hbud groups id cert ex entryIdx key sys
  packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
  hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- **Compiled Frontend `verifyElabIxonLitePure` 124-Bit Soundness (Parametric `rowCap`, Zero `hDepth`,
16-Field `--params-entry` ABI):**
matching `Refine.EndToEnd.CompiledIxVM128.compiled_ixvm_certified_single_run_bits_124`.
Bad acceptance probability against `CompiledElabIxonLiteConclusion` is at most
`work / 2^124` (`≤ 1 / 2^64` at `work ≤ 2^60`, `≤ 1 / 2^44` at `work ≤ 2^80`). -/
theorem compiled_frontend_elab_ixon_lite_certified_bits_124_withCap :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  obtain ⟨hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap c hbud
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel
      hbl hqn hqpow s₀
  refine ⟨hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW out => ?_⟩
  have h124 := (hbound A adv Q W hQ hW out).trans (fe_single_run_tight_le_bits_124 hsys hkey hT Q W)
  exact ⟨h124,
    fe_budget_of_bits (k := 60) (lam := 124) (by omega) h124,
    fe_budget_of_bits (k := 80) (lam := 124) (by omega) h124⟩

end FrontendElabIxonLiteFields16WithCap

/-- **Compiled Frontend `verifyElabIxonLitePure` 124-Bit Soundness (`rowCap = 2^39`, Zero `hDepth`,
16-Field `--params-entry` ABI):**
canonical `AcceptedBatchIn` form matching `compiled_ixvm_certified_single_run_bits_124`. -/
theorem compiled_frontend_elab_ixon_lite_certified_bits_124
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelow verifyElabIxonLitePure front idx
      (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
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
    (hroot : rootChecksFields16B cert
      (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hT : fixedTraceOk sys
      (FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables) = true)
    (hDepthCap :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 = true)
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
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  have hmax : (2 ^ 39 : Nat) = Ix.Cert.MultiStark.MAX_BATCH_ROWS := by decide
  simpa only [hmax, acceptedBatchInWithCap_max] using
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap (rowCap := 2 ^ 39)
      c hbud hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
      hDepthCap hHfuel hbl hqn hqpow s₀

section FrontendElabIxonLiteFields16WithCapPerChip

variable
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelow verifyElabIxonLitePure front idx
      (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip c.linked.prepared.environment.source c.publicEntry groups pCfg =
      .ok ⟨id, pc⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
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
        pc.cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        0 = true)
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest)

include rowCap front idx c ptrSlope ptrSlack hbud groups pCfg id pc ex entryIdx key sys
  packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
  hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- **Per-Chip Parametric `rowCap` Zero-`hDepth` Single-Run `verifyElabIxonLitePure` Soundness
(16-Field ABI, `buildExportedOfPerChip`):**
Per-chip degree-budget companion to
`compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap`. -/
theorem compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap_perChip :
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
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabIxonLitePure_sound hv⟩)
    (verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow c pc.cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

include rowCap front idx c ptrSlope ptrSlack hbud groups pCfg id pc ex entryIdx key sys
  packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
  hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel hbl hqn hqpow s₀ in
/-- **Per-Chip Compiled Frontend `verifyElabIxonLitePure` 124-Bit Soundness
(Parametric `rowCap`, Zero `hDepth`, 16-Field `--params-entry` ABI, `buildExportedOfPerChip`):**
Per-chip degree-budget companion to
`compiled_frontend_elab_ixon_lite_certified_bits_124_withCap`. -/
theorem compiled_frontend_elab_ixon_lite_certified_bits_124_withCap_perChip :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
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
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  obtain ⟨hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap_perChip c hbud
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hDepthCap hHfuel
      hbl hqn hqpow s₀
  refine ⟨hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW out => ?_⟩
  have h124 := (hbound A adv Q W hQ hW out).trans (fe_single_run_tight_le_bits_124 hsys hkey hT Q W)
  exact ⟨h124,
    fe_budget_of_bits (k := 60) (lam := 124) (by omega) h124,
    fe_budget_of_bits (k := 80) (lam := 124) (by omega) h124⟩

end FrontendElabIxonLiteFields16WithCapPerChip

/-- **Per-Chip Compiled Frontend `verifyElabIxonLitePure` 124-Bit Soundness (`rowCap = 2^39`,
Zero `hDepth`, 16-Field `--params-entry` ABI, `buildExportedOfPerChip`):**
canonical `AcceptedBatchIn` form matching `compiled_frontend_elab_ixon_lite_certified_bits_124`. -/
theorem compiled_frontend_elab_ixon_lite_certified_bits_124_perChip
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelow verifyElabIxonLitePure front idx
      (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip c.linked.prepared.environment.source c.publicEntry groups pCfg =
      .ok ⟨id, pc⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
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
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) c.minFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope (2 ^ 39))
        0 = true)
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
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchIn key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  have hmax : (2 ^ 39 : Nat) = Ix.Cert.MultiStark.MAX_BATCH_ROWS := by decide
  simpa only [hmax, acceptedBatchInWithCap_max] using
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap_perChip (rowCap := 2 ^ 39)
      c hbud hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT
      hDepthCap hHfuel hbl hqn hqpow s₀

/-! ## Section 7: Deterministic Frontend → `IxonLite` → Compiled `IxVM` Composition (`VSet.{u}` Model & `no-False`) -/

universe w u

/-- Witness-local finite-domain 64-byte `B2M16` binding on a concrete `tbl : List ByteArray`:
no collision among elements of `tbl`, and no 65/129-byte Merkle preimage in `tbl` hashes to `0^64`. -/
structure Blake3BindingOn (tbl : List ByteArray) : Prop where
  no_collision : ∀ a ∈ tbl, ∀ b ∈ tbl,
    _root_.Address.blake3Pure a = _root_.Address.blake3Pure b → a = b
  no_zero_merkle : ∀ a ∈ tbl, (a.size = 65 ∨ a.size = 129) →
    _root_.Address.blake3Pure a ≠
      IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.zeroAddr64

/-! ### `IxonLite` Hash-Consistent Constant Store & Merkle Preimage Lemmas -/

private theorem ofFeDigest_toFeDigest (d : Addr64) :
    ofFeDigest (toFeDigest d) = d := by
  cases d with
  | mk lo hi =>
    cases lo; cases hi
    simp [ofFeDigest, toFeDigest]

private theorem ofFeDigest_blake3FeDigest (bs : Ix.Frontend.Circuit.Wire.ByteList) :
    ofFeDigest (blake3FeDigest bs) = b2m16PureAddr64 (toIxvmByteList bs) := by
  unfold blake3FeDigest blake3FeWords
  exact ofFeDigest_toFeDigest _

private theorem addr64Ok_ofFeDigest_blake3FeDigest (bs : Ix.Frontend.Circuit.Wire.ByteList) :
    IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest (blake3FeDigest bs)) := by
  rw [ofFeDigest_blake3FeDigest]
  exact IxCCAiur.IxVM.WireLift.addr64Ok_b2m16PureAddr64 _

private theorem addressOfAddr64_blake3 (ba : ByteArray) :
    IxCCAiur.IxVM.Wire.addressOfAddr64
      (IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure ba)) =
      _root_.Address.blake3Pure ba :=
  IxCCAiur.IxVM.WireLift.addressOfAddr64_ofAddress (_root_.Address.b2m16Pure_size ba)

private theorem toIxvmByteList_encodeWordLE32 (w : Nat)
    (tail : Ix.Frontend.Circuit.Wire.ByteList) :
    toIxvmByteList (Ix.Frontend.Circuit.Wire.encodeWordLE32 w tail) =
      IxCCAiur.IxVM.Wire.prependWordLE w (toIxvmByteList tail) := by
  unfold Ix.Frontend.Circuit.Wire.encodeWordLE32 IxCCAiur.IxVM.Wire.prependWordLE
    IxCCAiur.IxVM.Wire.splitWord4
  simp only [toIxvmByteList, Nat.add_eq, Nat.sub_eq, Nat.add_sub_cancel]
  have h2 : (w.div 256).div 256 = w.div 65536 := by
    change (w / 256) / 256 = w / 65536
    rw [Nat.div_div_eq_div_mul]
  have h3 : (w.div 65536).div 256 = w.div 16777216 := by
    change (w / 65536) / 256 = w / 16777216
    rw [Nat.div_div_eq_div_mul]
  rw [h2, h3]

private theorem toIxvmByteList_encodeDigestWordsAcc (d : Ix.Frontend.Circuit.Wire.DigestWords)
    (tail : Ix.Frontend.Circuit.Wire.ByteList) :
    toIxvmByteList (Ix.Frontend.Circuit.Wire.encodeDigestWordsAcc d tail) =
      IxCCAiur.IxVM.Wire.prependAddr64 (ofFeDigest d) (toIxvmByteList tail) := by
  cases d
  unfold Ix.Frontend.Circuit.Wire.encodeDigestWordsAcc IxCCAiur.IxVM.Wire.prependAddr64
    IxCCAiur.IxVM.Wire.prependDigestWords ofFeDigest
  simp only [Nat.add_eq, Nat.sub_eq, Nat.add_sub_cancel, toIxvmByteList_encodeWordLE32]

private theorem ofFeDigest_hashMerkleLeaf (a : Ix.Frontend.Circuit.Wire.DigestWords) :
    ofFeDigest (Ix.Frontend.Circuit.IxonLite.hashMerkleLeaf blake3FeDigest a) =
      IxCCAiur.IxVM.hashLeaf65Pure (ofFeDigest a) := by
  unfold Ix.Frontend.Circuit.IxonLite.hashMerkleLeaf IxCCAiur.IxVM.hashLeaf65Pure
  rw [ofFeDigest_blake3FeDigest]
  simp only [toIxvmByteList, Nat.add_eq, Nat.sub_eq, Nat.add_sub_cancel,
    toIxvmByteList_encodeDigestWordsAcc]
  rfl

private theorem ofFeDigest_hashMerkleNode (l r : Ix.Frontend.Circuit.Wire.DigestWords) :
    ofFeDigest (Ix.Frontend.Circuit.IxonLite.hashMerkleNode blake3FeDigest l r) =
      IxCCAiur.IxVM.hashNode129Pure (ofFeDigest l) (ofFeDigest r) := by
  unfold Ix.Frontend.Circuit.IxonLite.hashMerkleNode IxCCAiur.IxVM.hashNode129Pure
  rw [ofFeDigest_blake3FeDigest]
  simp only [toIxvmByteList, Nat.add_eq, Nat.sub_eq, Nat.add_sub_cancel,
    toIxvmByteList_encodeDigestWordsAcc]
  rfl

private theorem fe_addr64ListToList_append :
    ∀ xs ys : IxCCAiur.IxVM.Wire.Addr64List,
      IxCCAiur.IxVM.Wire.addr64ListToList (IxCCAiur.IxVM.Wire.addr64ListAppend xs ys) =
        IxCCAiur.IxVM.Wire.addr64ListToList xs ++
          IxCCAiur.IxVM.Wire.addr64ListToList ys
  | .nil, _ => rfl
  | .cons h t, ys => congrArg (h :: ·) (fe_addr64ListToList_append t ys)

/-- Hash-authentication invariant maintained by `IxonLite.compileClosedEnvLiteWith blake3FeDigest`:
every entry in `consts`, `claimable`, and `named` maps back to a compiled wire constant in
`env.consts` whose pure BLAKE3 digest equals its address. -/
def LiteEnvHashInv (env : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv) : Prop :=
  (∀ a cBytes, (a, cBytes) ∈ env.consts → blake3FeDigest cBytes = a) ∧
  (∀ a ∈ env.claimable, ∃ cBytes, (a, cBytes) ∈ env.consts ∧ blake3FeDigest cBytes = a) ∧
  (∀ nm a, (nm, a) ∈ env.named → ∃ cBytes, (a, cBytes) ∈ env.consts ∧ blake3FeDigest cBytes = a)

private theorem ite_cons_ite {α : Type} (c : Bool) (x y : α) (xs : List α) :
    (if c then x :: (if c then y :: xs else xs) else (if c then y :: xs else xs)) =
    (if c then x :: y :: xs else xs) := by
  cases c
  · rfl
  · rfl

private theorem liteEnvHashInv_push {env : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    (hInv : LiteEnvHashInv env) (bs : Ix.Frontend.Circuit.Wire.ByteList)
    (addClaim : Bool) (inert' : List Ix.Frontend.Circuit.Wire.DigestWords)
    (nm : Option Ix.Name)
    (blobs' : List (Ix.Frontend.Circuit.Wire.DigestWords × Ix.Frontend.Circuit.Wire.ByteList)) :
    LiteEnvHashInv
      { consts := (blake3FeDigest bs, bs) :: env.consts
        claimable := if addClaim then blake3FeDigest bs :: env.claimable else env.claimable
        inert := inert'
        named := match nm with
          | some n => (n, blake3FeDigest bs) :: env.named
          | none => env.named
        blobs := blobs' } := by
  generalize hx : blake3FeDigest bs = x
  refine ⟨?_, ?_, ?_⟩
  · intro a cBytes hmem
    rcases List.mem_cons.mp hmem with hhead | htail
    · rw [Prod.mk.injEq] at hhead
      rw [hhead.1, hhead.2, hx]
    · exact hInv.1 a cBytes htail
  · intro a hmem
    cases addClaim with
    | true =>
      rcases List.mem_cons.mp hmem with rfl | hOld
      · exact ⟨bs, List.Mem.head _, hx⟩
      · obtain ⟨cB, hcB, hhB⟩ := hInv.2.1 a hOld
        exact ⟨cB, List.Mem.tail _ hcB, hhB⟩
    | false =>
      obtain ⟨cB, hcB, hhB⟩ := hInv.2.1 a hmem
      exact ⟨cB, List.Mem.tail _ hcB, hhB⟩
  · intro nm' a hmem
    cases nm with
    | none =>
      obtain ⟨cB, hcB, hhB⟩ := hInv.2.2 nm' a hmem
      exact ⟨cB, List.Mem.tail _ hcB, hhB⟩
    | some n =>
      rcases List.mem_cons.mp hmem with hhd | htl
      · rw [Prod.mk.injEq] at hhd
        rw [hhd.2]
        exact ⟨bs, List.Mem.head _, hx⟩
      · obtain ⟨cB, hcB, hhB⟩ := hInv.2.2 nm' a htl
        exact ⟨cB, List.Mem.tail _ hcB, hhB⟩

private theorem addCtorProjsLite_hashInv (blockAddr : Ix.Frontend.Circuit.Wire.DigestWords)
    (isSafe usesInert : Bool) :
    ∀ (ctors : List Ix.ConstructorVal) (cidx : Nat)
      (acc res : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv),
      LiteEnvHashInv acc →
      Ix.Frontend.Circuit.IxonLite.addCtorProjsLite blake3FeDigest blockAddr
        isSafe usesInert cidx ctors acc = .ok res →
      LiteEnvHashInv res
  | [], _, acc, res, hInv, h => by
    unfold Ix.Frontend.Circuit.IxonLite.addCtorProjsLite at h
    cases h
    exact hInv
  | c :: rest, cidx, acc, res, hInv, h => by
    unfold Ix.Frontend.Circuit.IxonLite.addCtorProjsLite at h
    split at h
    · cases h
    · rename_i pBytes _
      exact addCtorProjsLite_hashInv blockAddr isSafe usesInert rest (cidx + 1) _ res
        (liteEnvHashInv_push hInv pBytes (isSafe && !usesInert) _ (some c.cnst.name) acc.blobs) h

private theorem compileDefLikeLite_hashInv
    {acc res : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {nm : Ix.Name} {lvls : List Ix.Name} {ty val : Ix.Expr}
    {kindTag : Nat} {safety : Lean.DefinitionSafety} {isSafe : Bool}
    (hInv : LiteEnvHashInv acc)
    (h : Ix.Frontend.Circuit.IxonLite.compileDefLikeLiteWith blake3FeDigest
      acc nm lvls ty val kindTag safety isSafe = .ok res) :
    LiteEnvHashInv res := by
  unfold Ix.Frontend.Circuit.IxonLite.compileDefLikeLiteWith at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact liteEnvHashInv_push hInv _ _ _ (some nm) _

private theorem compileInductLite_hashInv
    {env : Ix.Frontend.Elab.IxElabEnv} {acc res : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {nm : Ix.Name} {ind : Ix.InductiveVal}
    (hInv : LiteEnvHashInv acc)
    (h : Ix.Frontend.Circuit.IxonLite.compileInductLiteWith blake3FeDigest env acc nm ind = .ok res) :
    LiteEnvHashInv res := by
  unfold Ix.Frontend.Circuit.IxonLite.compileInductLiteWith at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · cases h
  next ctorVals _ =>
    split at h
    · cases h
    split at h
    · cases h
    next tbl _ =>
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      next blockBytes _ =>
        split at h
        · cases h
        next indProjBytes _ =>
          let addClaim :=
            (!ind.isUnsafe) && !(Ix.Frontend.Circuit.IxonLite.anyDigestIn tbl.refs acc.inert)
          have hBlk := liteEnvHashInv_push hInv blockBytes addClaim acc.inert none acc.blobs
          have hInd := liteEnvHashInv_push hBlk indProjBytes addClaim
            (if Ix.Frontend.Circuit.IxonLite.anyDigestIn tbl.refs acc.inert
             then blake3FeDigest indProjBytes :: blake3FeDigest blockBytes :: acc.inert
             else acc.inert)
            (some nm) (Ix.Frontend.Circuit.IxonLite.mergeBlobs tbl.blobs acc.blobs)
          rw [ite_cons_ite] at hInd
          exact addCtorProjsLite_hashInv (blake3FeDigest blockBytes) (!ind.isUnsafe)
            (Ix.Frontend.Circuit.IxonLite.anyDigestIn tbl.refs acc.inert) ctorVals 0 _ res hInd h

private theorem compileOneConstLite_hashInv
    {env : Ix.Frontend.Elab.IxElabEnv} {acc res : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {ci : Ix.ConstantInfo} (hInv : LiteEnvHashInv acc)
    (h : Ix.Frontend.Circuit.IxonLite.compileOneConstLiteWith blake3FeDigest env acc ci = .ok res) :
    LiteEnvHashInv res := by
  unfold Ix.Frontend.Circuit.IxonLite.compileOneConstLiteWith at h
  dsimp only at h
  cases hlu : Ix.Frontend.Circuit.IxonLite.lookupNameAddr
      (Ix.Frontend.Expr.ConstantInfo.getCnstPure ci).name acc.named with
  | some _ =>
    rw [hlu] at h
    cases h
    exact hInv
  | none =>
    rw [hlu] at h
    cases ci with
    | axiomInfo a =>
      unfold Ix.Frontend.Circuit.IxonLite.compileAxiomLiteWith at h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      cases h
      exact liteEnvHashInv_push hInv _ _ _ (some a.cnst.name) _
    | defnInfo _ =>
      dsimp only at h
      split at h
      · cases h
      exact compileDefLikeLite_hashInv hInv h
    | thmInfo _ =>
      dsimp only at h
      split at h
      · cases h
      exact compileDefLikeLite_hashInv hInv h
    | opaqueInfo _ =>
      dsimp only at h
      split at h
      · cases h
      exact compileDefLikeLite_hashInv hInv h
    | quotInfo q =>
      unfold Ix.Frontend.Circuit.IxonLite.compileQuotLiteWith at h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      cases h
      exact liteEnvHashInv_push hInv _ _ _ (some q.cnst.name) _
    | inductInfo _ => exact compileInductLite_hashInv hInv h
    | ctorInfo _ => cases h
    | recInfo r =>
      unfold Ix.Frontend.Circuit.IxonLite.compileRecLiteWith at h
      dsimp only at h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      split at h
      · cases h
      cases h
      exact liteEnvHashInv_push hInv _ _ _ (some r.cnst.name) _

private theorem compileConstOrderLiteLoop_hashInv
    (env : Ix.Frontend.Elab.IxElabEnv) :
    ∀ (order : List Ix.Name) (acc res : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv),
      LiteEnvHashInv acc →
      Ix.Frontend.Circuit.IxonLite.compileConstOrderLiteLoop blake3FeDigest env order acc = .ok res →
      LiteEnvHashInv res
  | [], acc, res, hInv, h => by
    unfold Ix.Frontend.Circuit.IxonLite.compileConstOrderLiteLoop at h
    cases h
    exact hInv
  | nm :: rest, acc, res, hInv, h => by
    unfold Ix.Frontend.Circuit.IxonLite.compileConstOrderLiteLoop at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i ci _ acc1 hc
        exact compileConstOrderLiteLoop_hashInv env rest acc1 res
          (compileOneConstLite_hashInv hInv hc) h

private theorem mem_filterNotInert (inert : List Ix.Frontend.Circuit.Wire.DigestWords) :
    ∀ (xs : List Ix.Frontend.Circuit.Wire.DigestWords)
      (a : Ix.Frontend.Circuit.Wire.DigestWords),
      a ∈ Ix.Frontend.Circuit.IxonLite.filterNotInert inert xs → a ∈ xs
  | [], _, ha => by cases ha
  | x :: xs, a, ha => by
    unfold Ix.Frontend.Circuit.IxonLite.filterNotInert at ha
    split at ha
    · exact List.Mem.tail _ (mem_filterNotInert inert xs a ha)
    · rcases List.mem_cons.mp ha with rfl | ht
      · exact List.Mem.head _
      · exact List.Mem.tail _ (mem_filterNotInert inert xs a ht)

private theorem liteEnvHashInv_reverse {res : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    (hRes : LiteEnvHashInv res)
    {claimable' inert' : List Ix.Frontend.Circuit.Wire.DigestWords}
    {blobs' : List (Ix.Frontend.Circuit.Wire.DigestWords × Ix.Frontend.Circuit.Wire.ByteList)}
    (hClaim : ∀ a ∈ claimable', a ∈ res.claimable) :
    LiteEnvHashInv
      { consts := res.consts.reverse
        claimable := claimable'
        inert := inert'
        named := res.named.reverse
        blobs := blobs' } := by
  refine ⟨fun a cB hm => hRes.1 a cB (List.mem_reverse.mp hm), fun a hm => ?_, fun nm a hm => ?_⟩
  · obtain ⟨cB, hcB, hhB⟩ := hRes.2.1 a (hClaim a hm)
    exact ⟨cB, List.mem_reverse.mpr hcB, hhB⟩
  · obtain ⟨cB, hcB, hhB⟩ := hRes.2.2 nm a (List.mem_reverse.mp hm)
    exact ⟨cB, List.mem_reverse.mpr hcB, hhB⟩

/-- Every environment compiled by `IxonLite.compileClosedEnvLiteWith blake3FeDigest` satisfies
`LiteEnvHashInv`. -/
theorem compileClosedEnvLite_hashInv {elabEnv : Ix.Frontend.Elab.IxElabEnv}
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    (h : Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest elabEnv = .ok liteEnv) :
    LiteEnvHashInv liteEnv := by
  have hEmptyInv : LiteEnvHashInv Ix.Frontend.Circuit.IxonLite.IxonLiteEnv.empty :=
    ⟨(fun _ _ hm => by cases hm), (fun _ hm => by cases hm), (fun _ _ hm => by cases hm)⟩
  unfold Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith at h
  cases hl : Ix.Frontend.Circuit.IxonLite.compileConstOrderLiteLoop
      blake3FeDigest elabEnv elabEnv.constOrder.reverse Ix.Frontend.Circuit.IxonLite.IxonLiteEnv.empty with
  | error _ =>
    rw [hl] at h
    cases h
  | ok res =>
    rw [hl] at h
    have hRes := compileConstOrderLiteLoop_hashInv elabEnv elabEnv.constOrder.reverse
      Ix.Frontend.Circuit.IxonLite.IxonLiteEnv.empty res hEmptyInv hl
    dsimp only at h
    cases hin : res.inert with
    | nil =>
      rw [hin] at h
      cases h
      exact liteEnvHashInv_reverse hRes fun _ hm => List.mem_reverse.mp hm
    | cons _ _ =>
      rw [hin] at h
      cases h
      exact liteEnvHashInv_reverse hRes fun _ hm =>
        List.mem_reverse.mp (mem_filterNotInert _ _ _ hm)

private theorem lookupNameAddr_mem {target : Ix.Name} {a : Ix.Frontend.Circuit.Wire.DigestWords} :
    ∀ xs : List (Ix.Name × Ix.Frontend.Circuit.Wire.DigestWords),
      Ix.Frontend.Circuit.IxonLite.lookupNameAddr target xs = some a →
      ∃ nm', (nm', a) ∈ xs
  | [], h => by cases h
  | (nm, x) :: rest, h => by
    unfold Ix.Frontend.Circuit.IxonLite.lookupNameAddr at h
    split at h
    · cases h
      exact ⟨nm, List.Mem.head _⟩
    · obtain ⟨nm', hm⟩ := lookupNameAddr_mem rest h
      exact ⟨nm', List.Mem.tail _ hm⟩

/-! ### Canonical `AssumptionTree` Merkle Reconstruction & Collision-Free Seed Bridge -/

/-- Exact 65-byte Merkle leaf preimage `0x00 || addr64`. -/
def merkleLeafBytes65 (a : Addr64) : ByteArray :=
  IxCCAiur.IxVM.Wire.byteArrayOfByteList (.cons 0 (IxCCAiur.IxVM.Wire.addr64ToByteList a))

/-- Exact 129-byte Merkle internal node preimage `0x01 || left64 || right64`. -/
def merkleNodeBytes129 (l r : Addr64) : ByteArray :=
  IxCCAiur.IxVM.Wire.byteArrayOfByteList
    (.cons 1 (IxCCAiur.IxVM.Wire.prependAddr64 l (IxCCAiur.IxVM.Wire.addr64ToByteList r)))

private theorem merkleLeafBytes65_size (a : Addr64) : (merkleLeafBytes65 a).size = 65 := by
  unfold merkleLeafBytes65
  rw [IxCCAiur.IxVM.WireLift.byteArrayOfByteList_size]
  rfl

private theorem merkleNodeBytes129_size (l r : Addr64) : (merkleNodeBytes129 l r).size = 129 := by
  unfold merkleNodeBytes129
  rw [IxCCAiur.IxVM.WireLift.byteArrayOfByteList_size]
  rfl

private theorem blake3Pure_merkleLeafBytes65 (a : Addr64) :
    IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure (merkleLeafBytes65 a)) =
      IxCCAiur.IxVM.hashLeaf65Pure a := by
  unfold merkleLeafBytes65 IxCCAiur.IxVM.hashLeaf65Pure
  exact (IxCCAiur.IxVM.PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress _).symm

private theorem blake3Pure_merkleNodeBytes129 (l r : Addr64) :
    IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure (merkleNodeBytes129 l r)) =
      IxCCAiur.IxVM.hashNode129Pure l r := by
  unfold merkleNodeBytes129 IxCCAiur.IxVM.hashNode129Pure
  exact (IxCCAiur.IxVM.PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress _).symm

private theorem prependAddr64_inj {a b : Addr64} {ta tb : IxCCAiur.IxVM.Wire.ByteList}
    (ha : IxCCAiur.IxVM.WireLift.Addr64Ok a)
    (hb : IxCCAiur.IxVM.WireLift.Addr64Ok b)
    (heq : IxCCAiur.IxVM.Wire.prependAddr64 a ta =
      IxCCAiur.IxVM.Wire.prependAddr64 b tb) :
    a = b ∧ ta = tb := by
  have hP := congrArg IxCCAiur.IxVM.Wire.parseAddr64 heq
  rw [IxCCAiur.IxVM.WireLift.parseAddr64_prependAddr64 ha ta,
      IxCCAiur.IxVM.WireLift.parseAddr64_prependAddr64 hb tb] at hP
  exact ⟨congrArg IxCCAiur.IxVM.Wire.ParseAddr64.addr hP,
    congrArg IxCCAiur.IxVM.Wire.ParseAddr64.rest hP⟩

private theorem merkleLeafBytes65_inj {a b : Addr64}
    (ha : IxCCAiur.IxVM.WireLift.Addr64Ok a)
    (hb : IxCCAiur.IxVM.WireLift.Addr64Ok b)
    (heq : merkleLeafBytes65 a = merkleLeafBytes65 b) : a = b := by
  unfold merkleLeafBytes65 at heq
  have hList := IxCCAiur.IxVM.AxiomsTreeSemantics.byteArrayOfByteList_inj_of_ok
    (xs := .cons 0 (IxCCAiur.IxVM.Wire.addr64ToByteList a))
    (ys := .cons 0 (IxCCAiur.IxVM.Wire.addr64ToByteList b))
    ⟨by decide, IxCCAiur.IxVM.WireLift.byteListOk_addr64ToByteList a⟩
    ⟨by decide, IxCCAiur.IxVM.WireLift.byteListOk_addr64ToByteList b⟩ heq
  injection hList with _ hDig
  exact (prependAddr64_inj ha hb hDig).1

private theorem merkleNodeBytes129_inj {l1 r1 l2 r2 : Addr64}
    (hl1 : IxCCAiur.IxVM.WireLift.Addr64Ok l1)
    (hr1 : IxCCAiur.IxVM.WireLift.Addr64Ok r1)
    (hl2 : IxCCAiur.IxVM.WireLift.Addr64Ok l2)
    (hr2 : IxCCAiur.IxVM.WireLift.Addr64Ok r2)
    (heq : merkleNodeBytes129 l1 r1 = merkleNodeBytes129 l2 r2) : l1 = l2 ∧ r1 = r2 := by
  unfold merkleNodeBytes129 at heq
  have hList := IxCCAiur.IxVM.AxiomsTreeSemantics.byteArrayOfByteList_inj_of_ok
    (xs := .cons 1 (IxCCAiur.IxVM.Wire.prependAddr64 l1 (IxCCAiur.IxVM.Wire.addr64ToByteList r1)))
    (ys := .cons 1 (IxCCAiur.IxVM.Wire.prependAddr64 l2 (IxCCAiur.IxVM.Wire.addr64ToByteList r2)))
    ⟨by decide, IxCCAiur.IxVM.WireLift.byteListOk_prependAddr64 l1
      (IxCCAiur.IxVM.WireLift.byteListOk_addr64ToByteList r1)⟩
    ⟨by decide, IxCCAiur.IxVM.WireLift.byteListOk_prependAddr64 l2
      (IxCCAiur.IxVM.WireLift.byteListOk_addr64ToByteList r2)⟩ heq
  injection hList with _ hPrep
  obtain ⟨hl, hRest⟩ := prependAddr64_inj hl1 hl2 hPrep
  exact ⟨hl, (prependAddr64_inj hr1 hr2 hRest).1⟩

/-- Canonical binary `AssumptionTree` syntax tree matching both `IxonLite.canonicalMerkleRootWith`
and `PureVerify.parseATreeBodyPure`. -/
inductive CanonATree where
  | empty
  | leaf (a : Addr64)
  | node (l r : CanonATree)

namespace CanonATree

def hash : CanonATree → Addr64
  | .empty => IxCCAiur.IxVM.Wire.zeroAddr64
  | .leaf a => IxCCAiur.IxVM.hashLeaf65Pure a
  | .node l r => IxCCAiur.IxVM.hashNode129Pure l.hash r.hash

def leaves : CanonATree → List Addr64
  | .empty => []
  | .leaf a => [a]
  | .node l r => l.leaves ++ r.leaves

def preimages : CanonATree → List ByteArray
  | .empty => []
  | .leaf a => [merkleLeafBytes65 a]
  | .node l r => merkleNodeBytes129 l.hash r.hash :: (l.preimages ++ r.preimages)

def LeavesOk (t : CanonATree) : Prop :=
  ∀ a ∈ t.leaves, IxCCAiur.IxVM.WireLift.Addr64Ok a

theorem hashOk : ∀ t : CanonATree, IxCCAiur.IxVM.WireLift.Addr64Ok t.hash
  | .empty => IxCCAiur.IxVM.WireLift.addr64Ok_zero
  | .leaf a => by
      unfold hash IxCCAiur.IxVM.hashLeaf65Pure
      exact IxCCAiur.IxVM.WireLift.addr64Ok_b2m16PureAddr64 _
  | .node l r => by
      unfold hash IxCCAiur.IxVM.hashNode129Pure
      exact IxCCAiur.IxVM.WireLift.addr64Ok_b2m16PureAddr64 _

private theorem addr_blake3_merkleLeaf (a : Addr64) :
    _root_.Address.blake3Pure (merkleLeafBytes65 a) =
      IxCCAiur.IxVM.Wire.addressOfAddr64 (CanonATree.leaf a).hash := by
  have h := congrArg IxCCAiur.IxVM.Wire.addressOfAddr64 (blake3Pure_merkleLeafBytes65 a)
  rwa [addressOfAddr64_blake3] at h

private theorem addr_blake3_merkleNode (l r : CanonATree) :
    _root_.Address.blake3Pure (merkleNodeBytes129 l.hash r.hash) =
      IxCCAiur.IxVM.Wire.addressOfAddr64 (CanonATree.node l r).hash := by
  have h := congrArg IxCCAiur.IxVM.Wire.addressOfAddr64
    (blake3Pure_merkleNodeBytes129 l.hash r.hash)
  rwa [addressOfAddr64_blake3] at h

private theorem rootNonempty_preimage :
    ∀ t : CanonATree,
      t = .empty ∨
      ∃ ba ∈ t.preimages,
        (ba.size = 65 ∨ ba.size = 129) ∧
        _root_.Address.blake3Pure ba = IxCCAiur.IxVM.Wire.addressOfAddr64 t.hash
  | .empty => Or.inl rfl
  | .leaf a => Or.inr ⟨merkleLeafBytes65 a, List.Mem.head _, Or.inl (merkleLeafBytes65_size a),
      addr_blake3_merkleLeaf a⟩
  | .node l r => Or.inr ⟨merkleNodeBytes129 l.hash r.hash, List.Mem.head _,
      Or.inr (merkleNodeBytes129_size l.hash r.hash), addr_blake3_merkleNode l r⟩

/-- Pair-wise reduction matching `IxonLite.reduceMerklePairLevel`. -/
def reducePairLevel : List CanonATree → List CanonATree
  | [] => []
  | [l] => [.node l .empty]
  | l :: r :: rest => .node l r :: reducePairLevel rest

/-- Fuel-bounded root construction matching `IxonLite.reduceMerkleFuel`. -/
def reduceFuel : Nat → List CanonATree → Option CanonATree
  | _, [] => none
  | _, [root] => some root
  | 0, _ => none
  | fuel + 1, level => reduceFuel fuel (reducePairLevel level)

/-- Canonical `CanonATree` built from a list of leaf addresses via `sortDedupDigests`. -/
def ofCanonicalList? (addrs : List Ix.Frontend.Circuit.Wire.DigestWords) : Option CanonATree :=
  let sorted := Ix.Frontend.Circuit.IxonLite.sortDedupDigests addrs
  match sorted with
  | [] => none
  | _ =>
    let trees := sorted.map (fun a => CanonATree.leaf (ofFeDigest a))
    reduceFuel (trees.length + 1) trees

/-- Parse an `AssumptionTree` body into `CanonATree × rest` mirroring `PureVerify.parseATreeBodyPure`. -/
def parseBodyWithRest : Nat → IxCCAiur.IxVM.Wire.ByteList →
    Option (CanonATree × IxCCAiur.IxVM.Wire.ByteList)
  | 0, _ => none
  | _ + 1, .nil => none
  | fuel + 1, .cons tag rest =>
    match Nat.beq tag 0 with
    | true =>
      let pA := IxCCAiur.IxVM.Wire.parseAddr64 rest
      match pA.ok with
      | false => none
      | true => some (.leaf pA.addr, pA.rest)
    | false =>
      match Nat.beq tag 1 with
      | true => some (.empty, rest)
      | false =>
        match Nat.beq tag 2 with
        | false => none
        | true =>
          match parseBodyWithRest fuel rest with
          | none => none
          | some (ptL, restL) =>
            match parseBodyWithRest fuel restL with
            | none => none
            | some (ptR, restR) => some (.node ptL ptR, restR)

private theorem map_len_eq {α β γ : Type} {f : α → γ} {g : β → γ} {xs : List α} {ys : List β}
    (h : xs.map f = ys.map g) : xs.length = ys.length := by
  simpa using congrArg List.length h

private theorem reducePairLevel_spec :
    ∀ (trees : List CanonATree) (level : List Ix.Frontend.Circuit.Wire.DigestWords),
      trees.map CanonATree.hash = level.map ofFeDigest →
      (∀ t ∈ trees, t.LeavesOk) →
      (reducePairLevel trees).map CanonATree.hash =
        (Ix.Frontend.Circuit.IxonLite.reduceMerklePairLevel blake3FeDigest level).map ofFeDigest ∧
      (∀ t' ∈ reducePairLevel trees, t'.LeavesOk) ∧
      (∀ t ∈ trees, ∀ a ∈ t.leaves, ∃ t' ∈ reducePairLevel trees, a ∈ t'.leaves)
  | [], [], _, _ => ⟨rfl, fun _ h => False.elim (List.not_mem_nil h),
      fun _ h => False.elim (List.not_mem_nil h)⟩
  | [t0], [d], h, hall => by
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    refine ⟨?_, ?_, ?_⟩
    · simp only [reducePairLevel, Ix.Frontend.Circuit.IxonLite.reduceMerklePairLevel,
        List.map_cons, List.map_nil, List.cons.injEq, and_true, hash, h]
      exact (ofFeDigest_hashMerkleNode d Ix.Frontend.Circuit.Wire.zeroDigestWords).symm
    · intro t' ht' a ha
      simp only [reducePairLevel, List.mem_singleton] at ht'
      subst ht'
      simp only [leaves, List.append_nil] at ha
      exact hall t0 (List.Mem.head _) a ha
    · intro t ht a ha
      rw [List.mem_singleton] at ht
      rw [ht] at ha
      exact ⟨.node t0 .empty, List.Mem.head _, by simp [leaves, ha]⟩
  | tL :: tR :: trees, dL :: dR :: level, h, hall => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨ihH, ihOk, ihMem⟩ := reducePairLevel_spec trees level h.2.2
      fun t ht => hall t (List.Mem.tail _ (List.Mem.tail _ ht))
    refine ⟨?_, ?_, ?_⟩
    · simp only [reducePairLevel, Ix.Frontend.Circuit.IxonLite.reduceMerklePairLevel,
        List.map_cons, List.cons.injEq, hash, h.1, h.2.1]
      exact ⟨(ofFeDigest_hashMerkleNode dL dR).symm, ihH⟩
    · intro t' ht'
      rcases List.mem_cons.mp ht' with rfl | ht''
      · intro a ha
        rcases List.mem_append.mp ha with hL | hR
        · exact hall tL (List.Mem.head _) a hL
        · exact hall tR (List.Mem.tail _ (List.Mem.head _)) a hR
      · exact ihOk t' ht''
    · intro t ht a ha
      rcases List.mem_cons.mp ht with hhd | ht2
      · rw [hhd] at ha
        exact ⟨.node tL tR, List.Mem.head _, by simp [leaves, ha]⟩
      · rcases List.mem_cons.mp ht2 with hhd2 | hrest
        · rw [hhd2] at ha
          exact ⟨.node tL tR, List.Mem.head _, by simp [leaves, ha]⟩
        · obtain ⟨t', ht', ha'⟩ := ihMem t hrest a ha
          exact ⟨t', List.Mem.tail _ ht', ha'⟩
  | [], _ :: _, h, _ => by cases map_len_eq h
  | [_], [], h, _ => by cases map_len_eq h
  | [_], _ :: _ :: _, h, _ => by cases map_len_eq h
  | _ :: _ :: _, [], h, _ => by cases map_len_eq h
  | _ :: _ :: _, [_], h, _ => by cases map_len_eq h

private theorem reduceFuel_singleton (fuel : Nat) (t : CanonATree) :
    reduceFuel fuel [t] = some t := by
  cases fuel with
  | zero => rfl
  | succ _ => rfl

private theorem reduceFuel_spec :
    ∀ (fuel : Nat) (trees : List CanonATree) (level : List Ix.Frontend.Circuit.Wire.DigestWords)
      (rootDig : Ix.Frontend.Circuit.Wire.DigestWords),
      trees.map CanonATree.hash = level.map ofFeDigest →
      (∀ t ∈ trees, t.LeavesOk) →
      Ix.Frontend.Circuit.IxonLite.reduceMerkleFuel blake3FeDigest fuel level = some rootDig →
      ∃ ct : CanonATree,
        reduceFuel fuel trees = some ct ∧
        ct.hash = ofFeDigest rootDig ∧
        ct.LeavesOk ∧
        (∀ t ∈ trees, ∀ a ∈ t.leaves, a ∈ ct.leaves)
  | 0, [], [], _, _, _, h => by cases h
  | _ + 1, [], [], _, _, _, h => by cases h
  | fuel, [t], [d], rootDig, hEq, hOk, h => by
    unfold Ix.Frontend.Circuit.IxonLite.reduceMerkleFuel at h
    cases h
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hEq
    refine ⟨t, reduceFuel_singleton fuel t, hEq, hOk t (List.Mem.head _), fun t' ht' a ha => ?_⟩
    rw [List.mem_singleton] at ht'
    rwa [← ht']
  | 0, _ :: _ :: _, _ :: _ :: _, _, _, _, h => by cases h
  | fuel + 1, tL :: tR :: rest, dL :: dR :: dRest, rootDig, hEq, hOk, h => by
    unfold Ix.Frontend.Circuit.IxonLite.reduceMerkleFuel at h
    obtain ⟨hPairH, hPairOk, hPairMem⟩ := reducePairLevel_spec _ _ hEq hOk
    obtain ⟨ct, hRed, hHash, hCtOk, hLeaf⟩ := reduceFuel_spec fuel _ _ rootDig hPairH hPairOk h
    refine ⟨ct, hRed, hHash, hCtOk, fun t ht a ha => ?_⟩
    obtain ⟨t', ht', ha'⟩ := hPairMem t ht a ha
    exact hLeaf t' ht' a ha'
  | _, [], _ :: _, _, hEq, _, _ => by cases map_len_eq hEq
  | _, _ :: _, [], _, hEq, _, _ => by cases map_len_eq hEq
  | _, [_], _ :: _ :: _, _, hEq, _, _ => by cases map_len_eq hEq
  | _, _ :: _ :: _, [_], _, hEq, _, _ => by cases map_len_eq hEq

private theorem u32WireByte_eq_of_ite {a b : Nat} {k : Ordering}
    (h : (if a < b then Ordering.lt else if b < a then Ordering.gt else k) = .eq) :
    a = b ∧ k = .eq := by
  split at h
  · cases h
  · split at h
    · cases h
    · exact ⟨by omega, h⟩

private theorem ofFeDigest_eq_of_u32WireCmp_eq {x y : Nat}
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (heq : Ix.Frontend.Circuit.IxonLite.u32WireCmp x y = .eq) : x = y := by
  unfold Ix.Frontend.Circuit.IxonLite.u32WireCmp at heq
  dsimp only at heq
  obtain ⟨h0, heq⟩ := u32WireByte_eq_of_ite heq
  obtain ⟨h1, heq⟩ := u32WireByte_eq_of_ite heq
  obtain ⟨h2, heq⟩ := u32WireByte_eq_of_ite heq
  obtain ⟨h3, _⟩ := u32WireByte_eq_of_ite heq
  omega

private theorem u32WireCmp_chain_eq {x y : Nat} {k : Ordering}
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32)
    (h : (match Ix.Frontend.Circuit.IxonLite.u32WireCmp x y with | .eq => k | o => o) = .eq) :
    x = y ∧ k = .eq := by
  cases hc : Ix.Frontend.Circuit.IxonLite.u32WireCmp x y with
  | lt =>
    rw [hc] at h
    cases h
  | gt =>
    rw [hc] at h
    cases h
  | eq =>
    rw [hc] at h
    exact ⟨ofFeDigest_eq_of_u32WireCmp_eq hx hy hc, h⟩

private theorem ofFeDigest_eq_of_digestWordsWireCmp_eq
    {a b : Ix.Frontend.Circuit.Wire.DigestWords}
    (ha : IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest a))
    (hb : IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest b))
    (heq : Ix.Frontend.Circuit.IxonLite.digestWordsWireCmp a b = .eq) :
    ofFeDigest a = ofFeDigest b := by
  cases a
  cases b
  unfold Ix.Frontend.Circuit.IxonLite.digestWordsWireCmp at heq
  simp only [ofFeDigest, IxCCAiur.IxVM.WireLift.Addr64Ok, IxCCAiur.IxVM.WireLift.DigestWordsOk,
    Nat.add_eq, Nat.sub_eq, Nat.add_sub_cancel] at ha hb heq ⊢
  obtain ⟨e0, heq⟩ := u32WireCmp_chain_eq ha.1.1 hb.1.1 heq
  obtain ⟨e1, heq⟩ := u32WireCmp_chain_eq ha.1.2.1 hb.1.2.1 heq
  obtain ⟨e2, heq⟩ := u32WireCmp_chain_eq ha.1.2.2.1 hb.1.2.2.1 heq
  obtain ⟨e3, heq⟩ := u32WireCmp_chain_eq ha.1.2.2.2.1 hb.1.2.2.2.1 heq
  obtain ⟨e4, heq⟩ := u32WireCmp_chain_eq ha.1.2.2.2.2.1 hb.1.2.2.2.2.1 heq
  obtain ⟨e5, heq⟩ := u32WireCmp_chain_eq ha.1.2.2.2.2.2.1 hb.1.2.2.2.2.2.1 heq
  obtain ⟨e6, heq⟩ := u32WireCmp_chain_eq ha.1.2.2.2.2.2.2.1 hb.1.2.2.2.2.2.2.1 heq
  obtain ⟨e7, heq⟩ := u32WireCmp_chain_eq ha.1.2.2.2.2.2.2.2 hb.1.2.2.2.2.2.2.2 heq
  obtain ⟨e8, heq⟩ := u32WireCmp_chain_eq ha.2.1 hb.2.1 heq
  obtain ⟨e9, heq⟩ := u32WireCmp_chain_eq ha.2.2.1 hb.2.2.1 heq
  obtain ⟨e10, heq⟩ := u32WireCmp_chain_eq ha.2.2.2.1 hb.2.2.2.1 heq
  obtain ⟨e11, heq⟩ := u32WireCmp_chain_eq ha.2.2.2.2.1 hb.2.2.2.2.1 heq
  obtain ⟨e12, heq⟩ := u32WireCmp_chain_eq ha.2.2.2.2.2.1 hb.2.2.2.2.2.1 heq
  obtain ⟨e13, heq⟩ := u32WireCmp_chain_eq ha.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.1 heq
  obtain ⟨e14, heq⟩ := u32WireCmp_chain_eq ha.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.1 heq
  have e15 := ofFeDigest_eq_of_u32WireCmp_eq ha.2.2.2.2.2.2.2.2 hb.2.2.2.2.2.2.2.2 heq
  simp only [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]

private theorem digestWordsOk_of_mem_insertSortedDigest
    (a : Ix.Frontend.Circuit.Wire.DigestWords)
    (ha : IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest a)) :
    ∀ xs : List Ix.Frontend.Circuit.Wire.DigestWords,
      (∀ x ∈ xs, IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest x)) →
      (∀ y ∈ Ix.Frontend.Circuit.IxonLite.insertSortedDigest a xs,
        IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest y)) ∧
      (∀ y ∈ xs, ofFeDigest y ∈ (Ix.Frontend.Circuit.IxonLite.insertSortedDigest a xs).map ofFeDigest) ∧
      ofFeDigest a ∈ (Ix.Frontend.Circuit.IxonLite.insertSortedDigest a xs).map ofFeDigest
  | [], _ =>
    ⟨fun y hy => by
      simp only [Ix.Frontend.Circuit.IxonLite.insertSortedDigest, List.mem_singleton] at hy
      exact hy ▸ ha,
     fun _ hy => False.elim (List.not_mem_nil hy), List.Mem.head _⟩
  | x :: xs, hxs => by
    unfold Ix.Frontend.Circuit.IxonLite.insertSortedDigest
    cases hcmp : Ix.Frontend.Circuit.IxonLite.digestWordsWireCmp a x with
    | lt =>
      refine ⟨fun y hy => ?_, fun y hy => List.Mem.tail _ (List.mem_map_of_mem hy), List.Mem.head _⟩
      rcases List.mem_cons.mp hy with rfl | hy2
      · exact ha
      · exact hxs y hy2
    | eq =>
      have heq := ofFeDigest_eq_of_digestWordsWireCmp_eq ha (hxs x (List.Mem.head _)) hcmp
      exact ⟨hxs, fun _ hy => List.mem_map_of_mem hy, heq ▸ List.Mem.head _⟩
    | gt =>
      obtain ⟨ihOk, ihOld, ihNew⟩ := digestWordsOk_of_mem_insertSortedDigest a ha xs
        fun y hy => hxs y (List.Mem.tail _ hy)
      refine ⟨fun y hy => ?_, fun y hy => ?_, List.Mem.tail _ ihNew⟩
      · rcases List.mem_cons.mp hy with rfl | hy2
        · exact hxs _ (List.Mem.head _)
        · exact ihOk y hy2
      · rcases List.mem_cons.mp hy with rfl | hy2
        · exact List.Mem.head _
        · exact List.Mem.tail _ (ihOld y hy2)

private theorem sortDedupDigests_spec :
    ∀ addrs : List Ix.Frontend.Circuit.Wire.DigestWords,
      (∀ a ∈ addrs, IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest a)) →
      (∀ x ∈ Ix.Frontend.Circuit.IxonLite.sortDedupDigests addrs,
        IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest x)) ∧
      (∀ a ∈ addrs, ofFeDigest a ∈ (Ix.Frontend.Circuit.IxonLite.sortDedupDigests addrs).map ofFeDigest)
  | [], _ => ⟨(fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | a :: rest, h => by
    obtain ⟨ihOk, ihMem⟩ := sortDedupDigests_spec rest (fun x hx => h x (List.Mem.tail _ hx))
    obtain ⟨hOk', hOld', hNew'⟩ := digestWordsOk_of_mem_insertSortedDigest a (h a (List.Mem.head _))
      (Ix.Frontend.Circuit.IxonLite.sortDedupDigests rest) ihOk
    refine ⟨hOk', fun y hy => ?_⟩
    cases List.mem_cons.mp hy with
    | inl hEq => exact hEq ▸ hNew'
    | inr hrest =>
      obtain ⟨z, hzMem, hzEq⟩ := List.mem_map.mp (ihMem y hrest)
      rw [← hzEq]
      exact hOld' z hzMem

private theorem length_mapMerkleLeaves :
    ∀ l : List Ix.Frontend.Circuit.Wire.DigestWords,
      (l.map (fun a => CanonATree.leaf (ofFeDigest a))).length =
      (Ix.Frontend.Circuit.IxonLite.mapMerkleLeaves blake3FeDigest l).length
  | [] => rfl
  | x :: xs => by
    simpa [List.length_map, Ix.Frontend.Circuit.IxonLite.mapMerkleLeaves] using
      congrArg Nat.succ (length_mapMerkleLeaves xs)

private theorem map_hash_leaf_eq :
    ∀ l : List Ix.Frontend.Circuit.Wire.DigestWords,
      (l.map (fun a => CanonATree.leaf (ofFeDigest a))).map CanonATree.hash =
      (Ix.Frontend.Circuit.IxonLite.mapMerkleLeaves blake3FeDigest l).map ofFeDigest
  | [] => rfl
  | x :: xs => by
    show IxCCAiur.IxVM.hashLeaf65Pure (ofFeDigest x) ::
        ((xs.map (fun a => CanonATree.leaf (ofFeDigest a))).map CanonATree.hash) =
      ofFeDigest (Ix.Frontend.Circuit.IxonLite.hashMerkleLeaf blake3FeDigest x) ::
        ((Ix.Frontend.Circuit.IxonLite.mapMerkleLeaves blake3FeDigest xs).map ofFeDigest)
    rw [ofFeDigest_hashMerkleLeaf x, map_hash_leaf_eq xs]

/-- Canonical Merkle reconstruction matching `IxonLite.canonicalMerkleRootWith blake3FeDigest`. -/
theorem ofCanonicalList_of_canonicalMerkleRootWith
    {addrs : List Ix.Frontend.Circuit.Wire.DigestWords}
    {rootDig : Ix.Frontend.Circuit.Wire.DigestWords}
    (hOk : ∀ a ∈ addrs, IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest a))
    (hRoot : Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest addrs = some rootDig) :
    ∃ ct : CanonATree,
      ofCanonicalList? addrs = some ct ∧
      ct.hash = ofFeDigest rootDig ∧
      ct.LeavesOk ∧
      ∀ a ∈ addrs, ofFeDigest a ∈ ct.leaves := by
  obtain ⟨hSortOk, hSortMem⟩ := sortDedupDigests_spec addrs hOk
  unfold Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith at hRoot
  unfold ofCanonicalList?
  cases hs : Ix.Frontend.Circuit.IxonLite.sortDedupDigests addrs with
  | nil =>
    rw [hs] at hRoot
    cases hRoot
  | cons hd tl =>
    rw [hs] at hRoot
    dsimp only at hRoot ⊢
    have hTreesOk : ∀ t ∈ (hd :: tl).map (fun a => CanonATree.leaf (ofFeDigest a)), t.LeavesOk := by
      intro t ht a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      simp only [CanonATree.leaves, List.mem_singleton] at ha
      subst ha
      exact hSortOk x (hs ▸ hx)
    rw [length_mapMerkleLeaves (hd :: tl)]
    obtain ⟨ct, hRed, hCtHash, hCtOk, hCtLeaf⟩ :=
      reduceFuel_spec ((Ix.Frontend.Circuit.IxonLite.mapMerkleLeaves blake3FeDigest (hd :: tl)).length + 1)
        ((hd :: tl).map (fun a => CanonATree.leaf (ofFeDigest a)))
        (Ix.Frontend.Circuit.IxonLite.mapMerkleLeaves blake3FeDigest (hd :: tl))
        rootDig (map_hash_leaf_eq (hd :: tl)) hTreesOk hRoot
    refine ⟨ct, hRed, hCtHash, hCtOk, fun a ha => ?_⟩
    have hm := hSortMem a ha
    rw [hs] at hm
    obtain ⟨x, hx, hax⟩ := List.mem_map.mp hm
    rw [← hax]
    exact hCtLeaf (.leaf (ofFeDigest x)) (List.mem_map_of_mem hx) (ofFeDigest x) (List.Mem.head _)


private theorem byteListOk_popWordLE_rest :
    ∀ {t : IxCCAiur.IxVM.Wire.ByteList}, IxCCAiur.IxVM.WireLift.ByteListOk t →
      IxCCAiur.IxVM.WireLift.ByteListOk (IxCCAiur.IxVM.Wire.popWordLE t).rest
  | .nil, _ => trivial
  | .cons _ .nil, ht => ht
  | .cons _ (.cons _ .nil), ht => ht
  | .cons _ (.cons _ (.cons _ .nil)), ht => ht
  | .cons _ (.cons _ (.cons _ (.cons _ _))), ht => ht.2.2.2.2

private theorem byteListOk_parseAddrWords_rest {s : IxCCAiur.IxVM.Wire.ByteList}
    (hs : IxCCAiur.IxVM.WireLift.ByteListOk s) :
    IxCCAiur.IxVM.WireLift.ByteListOk (IxCCAiur.IxVM.Wire.parseAddrWords s).rest := by
  unfold IxCCAiur.IxVM.Wire.parseAddrWords
  dsimp only
  split
  · exact byteListOk_popWordLE_rest (byteListOk_popWordLE_rest (byteListOk_popWordLE_rest
      (byteListOk_popWordLE_rest (byteListOk_popWordLE_rest (byteListOk_popWordLE_rest
        (byteListOk_popWordLE_rest (byteListOk_popWordLE_rest hs)))))))
  · exact hs

private theorem byteListOk_parseAddr64_rest {s : IxCCAiur.IxVM.Wire.ByteList}
    (hs : IxCCAiur.IxVM.WireLift.ByteListOk s) :
    IxCCAiur.IxVM.WireLift.ByteListOk (IxCCAiur.IxVM.Wire.parseAddr64 s).rest := by
  unfold IxCCAiur.IxVM.Wire.parseAddr64
  dsimp only
  split
  · exact hs
  · split
    · exact hs
    · exact byteListOk_parseAddrWords_rest (byteListOk_parseAddrWords_rest hs)

private theorem parseBodyWithRest_of_parseATreeBodyPure :
    ∀ (fuel : Nat) (s : IxCCAiur.IxVM.Wire.ByteList),
      IxCCAiur.IxVM.WireLift.ByteListOk s →
      (IxCCAiur.IxVM.parseATreeBodyPure fuel s).ok = true →
      ∃ pt : CanonATree,
        parseBodyWithRest fuel s = some (pt, (IxCCAiur.IxVM.parseATreeBodyPure fuel s).rest) ∧
        pt.hash = (IxCCAiur.IxVM.parseATreeBodyPure fuel s).rootHash ∧
        pt.LeavesOk ∧
        pt.leaves = IxCCAiur.IxVM.Wire.addr64ListToList
          (IxCCAiur.IxVM.parseATreeBodyPure fuel s).leaves ∧
        IxCCAiur.IxVM.WireLift.ByteListOk (IxCCAiur.IxVM.parseATreeBodyPure fuel s).rest
  | 0, _, _, h => by cases h
  | _ + 1, .nil, _, h => by cases h
  | fuel + 1, .cons tag rest, hs, h => by
    unfold parseBodyWithRest
    unfold IxCCAiur.IxVM.parseATreeBodyPure at h ⊢
    cases h0 : Nat.beq tag 0 with
    | true =>
      simp only [h0] at h ⊢
      cases hp : (IxCCAiur.IxVM.Wire.parseAddr64 rest).ok with
      | false => simp [hp] at h
      | true =>
        dsimp only
        refine ⟨.leaf (IxCCAiur.IxVM.Wire.parseAddr64 rest).addr, rfl, rfl, ?_, rfl,
          byteListOk_parseAddr64_rest hs.2⟩
        intro a ha
        simp only [leaves, List.mem_singleton] at ha
        subst ha
        exact IxCCAiur.IxVM.VerifySemantics.addr64Ok_parseAddr64 hs.2
    | false =>
      simp only [h0] at h ⊢
      cases h1 : Nat.beq tag 1 with
      | true =>
        exact ⟨.empty, rfl, rfl, (fun _ ha => False.elim (List.not_mem_nil ha)), rfl, hs.2⟩
      | false =>
        simp only [h1] at h ⊢
        cases h2 : Nat.beq tag 2 with
        | false => simp [h2] at h
        | true =>
          simp only [h2] at h ⊢
          cases hLok : (IxCCAiur.IxVM.parseATreeBodyPure fuel rest).ok with
          | false => simp [hLok] at h
          | true =>
            simp only [hLok] at h ⊢
            cases hRok :
                (IxCCAiur.IxVM.parseATreeBodyPure fuel
                  (IxCCAiur.IxVM.parseATreeBodyPure fuel rest).rest).ok with
            | false => simp [hRok] at h
            | true =>
              dsimp only
              obtain ⟨ptL, hEqL, hHashL, hOkL, hLeavesL, hRestOkL⟩ :=
                parseBodyWithRest_of_parseATreeBodyPure fuel rest hs.2 hLok
              rw [hEqL]
              dsimp only
              obtain ⟨ptR, hEqR, hHashR, hOkR, hLeavesR, hRestOkR⟩ :=
                parseBodyWithRest_of_parseATreeBodyPure fuel
                  (IxCCAiur.IxVM.parseATreeBodyPure fuel rest).rest hRestOkL hRok
              rw [hEqR]
              refine ⟨.node ptL ptR, rfl,
                congrArg₂ IxCCAiur.IxVM.hashNode129Pure hHashL hHashR, ?_, ?_, hRestOkR⟩
              · intro a ha
                rcases List.mem_append.mp ha with haL | haR
                · exact hOkL a haL
                · exact hOkR a haR
              · simp only [leaves, hLeavesL, hLeavesR, fe_addr64ListToList_append]

private theorem not_hash_empty_of_nonempty {tbl : List ByteArray}
    (hBind : Blake3BindingOn tbl) {t : CanonATree}
    (hne : t ≠ .empty) (hHash : t.hash = CanonATree.empty.hash)
    (hPre : ∀ ba ∈ t.preimages, ba ∈ tbl) : False := by
  rcases CanonATree.rootNonempty_preimage t with h | ⟨ba, hba, hsz, hAddr⟩
  · exact hne h
  · exact hBind.no_zero_merkle ba (hPre ba hba) hsz (hAddr.trans (congrArg _ hHash))

private theorem leaf_ne_node_of_blake3Binding {tbl : List ByteArray}
    (hBind : Blake3BindingOn tbl) {a : Addr64} {l r : CanonATree}
    (hHash : (CanonATree.leaf a).hash = (CanonATree.node l r).hash)
    (hPreL : ∀ ba ∈ (CanonATree.leaf a).preimages, ba ∈ tbl)
    (hPreN : ∀ ba ∈ (CanonATree.node l r).preimages, ba ∈ tbl) : False := by
  have hEq := hBind.no_collision (merkleLeafBytes65 a) (hPreL _ (List.Mem.head _))
    (merkleNodeBytes129 l.hash r.hash) (hPreN _ (List.Mem.head _)) (by
      rw [addr_blake3_merkleLeaf, addr_blake3_merkleNode]
      exact congrArg IxCCAiur.IxVM.Wire.addressOfAddr64 hHash)
  have hSz := congrArg ByteArray.size hEq
  rw [merkleLeafBytes65_size, merkleNodeBytes129_size] at hSz
  omega

private theorem leaves_eq_of_blake3Binding {tbl : List ByteArray}
    (hBind : Blake3BindingOn tbl) :
    ∀ (ct pt : CanonATree),
      ct.hash = pt.hash →
      ct.LeavesOk → pt.LeavesOk →
      (∀ ba ∈ ct.preimages, ba ∈ tbl) →
      (∀ ba ∈ pt.preimages, ba ∈ tbl) →
      ct.leaves = pt.leaves := by
  intro ct
  induction ct with
  | empty =>
    intro pt hHash _ _ _ hPreP
    cases pt with
    | empty => rfl
    | leaf _ => exact False.elim (not_hash_empty_of_nonempty hBind CanonATree.noConfusion hHash.symm hPreP)
    | node _ _ => exact False.elim (not_hash_empty_of_nonempty hBind CanonATree.noConfusion hHash.symm hPreP)
  | leaf a =>
    intro pt hHash hOkC hOkP hPreC hPreP
    cases pt with
    | empty => exact False.elim (not_hash_empty_of_nonempty hBind CanonATree.noConfusion hHash hPreC)
    | leaf b =>
      have hEq := hBind.no_collision (merkleLeafBytes65 a) (hPreC _ (List.Mem.head _))
        (merkleLeafBytes65 b) (hPreP _ (List.Mem.head _)) (by
          rw [addr_blake3_merkleLeaf, addr_blake3_merkleLeaf]
          exact congrArg IxCCAiur.IxVM.Wire.addressOfAddr64 hHash)
      rw [merkleLeafBytes65_inj (hOkC a (List.Mem.head _)) (hOkP b (List.Mem.head _)) hEq]
    | node _ _ => exact False.elim (leaf_ne_node_of_blake3Binding hBind hHash hPreC hPreP)
  | node l1 r1 ihl ihr =>
    intro pt hHash hOkC hOkP hPreC hPreP
    cases pt with
    | empty => exact False.elim (not_hash_empty_of_nonempty hBind CanonATree.noConfusion hHash hPreC)
    | leaf _ => exact False.elim (leaf_ne_node_of_blake3Binding hBind hHash.symm hPreP hPreC)
    | node l2 r2 =>
      have hEq := hBind.no_collision (merkleNodeBytes129 l1.hash r1.hash) (hPreC _ (List.Mem.head _))
        (merkleNodeBytes129 l2.hash r2.hash) (hPreP _ (List.Mem.head _)) (by
          rw [addr_blake3_merkleNode, addr_blake3_merkleNode]
          exact congrArg IxCCAiur.IxVM.Wire.addressOfAddr64 hHash)
      obtain ⟨hl, hr⟩ := merkleNodeBytes129_inj l1.hashOk r1.hashOk l2.hashOk r2.hashOk hEq
      have hL := ihl l2 hl
        (fun x hx => hOkC x (List.mem_append_left _ hx))
        (fun x hx => hOkP x (List.mem_append_left _ hx))
        (fun ba hba => hPreC ba (List.Mem.tail _ (List.mem_append_left _ hba)))
        (fun ba hba => hPreP ba (List.Mem.tail _ (List.mem_append_left _ hba)))
      have hR := ihr r2 hr
        (fun x hx => hOkC x (List.mem_append_right _ hx))
        (fun x hx => hOkP x (List.mem_append_right _ hx))
        (fun ba hba => hPreC ba (List.Mem.tail _ (List.mem_append_right _ hba)))
        (fun ba hba => hPreP ba (List.Mem.tail _ (List.mem_append_right _ hba)))
      simp only [leaves, hL, hR]

end CanonATree

/-- Reconstruct all `AssumptionTree` Merkle preimages from an encoded `p.trees` payload. -/
def parseATreePreimagesOfRaw : IxCCAiur.IxVM.Wire.ByteList → List ByteArray
  | .cons 226 body =>
    match CanonATree.parseBodyWithRest IxCCAiur.IxVM.Wire.wireParseFuel body with
    | some (pt, .nil) => pt.preimages
    | _ => []
  | _ => []

/-- Enumerate projection preimages of a single mutual block member for `BlockProjImageIn`. -/
def mutConstProjImages (blk : Addr64) (idx : Nat) :
    IxCCAiur.IxVM.IxonWire.WMutConst → List ByteArray
  | .indc ind =>
    IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCCAiur.IxVM.IxonWire.serWProjConstant 6 idx none blk) ::
      ind.ctors.map (fun ct =>
        IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCCAiur.IxVM.IxonWire.serWProjConstant 4 idx (some ct.cidx) blk))
  | .recr _ =>
    [IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCCAiur.IxVM.IxonWire.serWProjConstant 5 idx none blk)]
  | .defn _ =>
    [IxCCAiur.IxVM.Wire.byteArrayOfByteList (IxCCAiur.IxVM.IxonWire.serWProjConstant 7 idx none blk)]

/-- Enumerate projection preimages across a `.muts` block. -/
def mutsProjImagesAux (blk : Addr64) (idx : Nat) :
    List IxCCAiur.IxVM.IxonWire.WMutConst → List ByteArray
  | [] => []
  | m :: ms => mutConstProjImages blk idx m ++ mutsProjImagesAux blk (idx + 1) ms

/-- Concrete finite list of all `.muts` block projection preimages in `pV.consts`. -/
def blockProjImagesOfParams (pV : IxCCAiur.IxVM.VerifyParams) : List ByteArray :=
  pV.consts.flatMap fun (_, blkRaw) =>
    let blk := IxCCAiur.IxVM.b2m16PureAddr64 blkRaw
    match IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs blkRaw with
    | some blkPC =>
      match blkPC.c.info with
      | .muts ms => mutsProjImagesAux blk 0 ms
      | _ => []
    | none => []

private theorem mem_mutsProjImagesAux (blk : Addr64) :
    ∀ (ms : List IxCCAiur.IxVM.IxonWire.WMutConst) (base idx : Nat) (img : ByteArray),
      ((∃ (ind : IxCCAiur.IxVM.IxonWire.WInd) (ct : IxCCAiur.IxVM.IxonWire.WCtor),
          ms[idx]? = some (.indc ind) ∧ ct ∈ ind.ctors ∧
          img = IxCCAiur.IxVM.Wire.byteArrayOfByteList
            (IxCCAiur.IxVM.IxonWire.serWProjConstant 4 (base + idx) (some ct.cidx) blk)) ∨
       (∃ (r : IxCCAiur.IxVM.IxonWire.WRec),
          ms[idx]? = some (.recr r) ∧
          img = IxCCAiur.IxVM.Wire.byteArrayOfByteList
            (IxCCAiur.IxVM.IxonWire.serWProjConstant 5 (base + idx) none blk)) ∨
       (∃ (ind : IxCCAiur.IxVM.IxonWire.WInd),
          ms[idx]? = some (.indc ind) ∧
          img = IxCCAiur.IxVM.Wire.byteArrayOfByteList
            (IxCCAiur.IxVM.IxonWire.serWProjConstant 6 (base + idx) none blk)) ∨
       (∃ (wd : IxCCAiur.IxVM.IxonWire.WDef),
          ms[idx]? = some (.defn wd) ∧
          img = IxCCAiur.IxVM.Wire.byteArrayOfByteList
            (IxCCAiur.IxVM.IxonWire.serWProjConstant 7 (base + idx) none blk))) →
      img ∈ mutsProjImagesAux blk base ms
  | [], _, _, _, h => by
    rcases h with ⟨_, _, hg, _⟩ | ⟨_, hg, _⟩ | ⟨_, hg, _⟩ | ⟨_, hg, _⟩
    · simp at hg
    · simp at hg
    · simp at hg
    · simp at hg
  | m :: rest, base, 0, img, h => by
    refine List.mem_append_left _ ?_
    rw [Nat.add_zero] at h
    rcases h with ⟨ind, ct, hm, hct, rfl⟩ | ⟨r, hm, rfl⟩ | ⟨ind, hm, rfl⟩ | ⟨wd, hm, rfl⟩
    · cases Option.some.inj hm
      exact List.Mem.tail _ (List.mem_map.mpr ⟨ct, hct, rfl⟩)
    · cases Option.some.inj hm
      exact List.Mem.head _
    · cases Option.some.inj hm
      exact List.Mem.head _
    · cases Option.some.inj hm
      exact List.Mem.head _
  | m :: rest, base, idx + 1, img, h => by
    refine List.mem_append_right _ ?_
    have hShift : base + (idx + 1) = (base + 1) + idx := by omega
    rw [hShift] at h
    exact mem_mutsProjImagesAux blk rest (base + 1) idx img
      (by simpa only [List.getElem?_cons_succ] using h)

private theorem mem_blockProjImagesOfParams {pV : IxCCAiur.IxVM.VerifyParams} {img : ByteArray}
    (h : IxCCAiur.IxVM.AxiomsTreeSemantics.BlockProjImageIn pV img) :
    img ∈ blockProjImagesOfParams pV := by
  obtain ⟨blk, blkRaw, blkPC, ms, hMem, hHash, hParse, hInfo, hCase⟩ := h
  refine List.mem_flatMap.mpr ⟨(blk.lo, blkRaw), hMem, ?_⟩
  simp only [hHash, hParse, hInfo]
  rcases hCase with ⟨idx, ind, ct, hm, hct, rfl⟩ | ⟨idx, r, hm, rfl⟩ |
      ⟨idx, ind, hm, rfl⟩ | ⟨idx, wd, hm, rfl⟩
  · exact mem_mutsProjImagesAux blk ms 0 idx _ (Or.inl ⟨ind, ct, hm, hct, by simp⟩)
  · exact mem_mutsProjImagesAux blk ms 0 idx _ (Or.inr (Or.inl ⟨r, hm, by simp⟩))
  · exact mem_mutsProjImagesAux blk ms 0 idx _ (Or.inr (Or.inr (Or.inl ⟨ind, hm, by simp⟩)))
  · exact mem_mutsProjImagesAux blk ms 0 idx _ (Or.inr (Or.inr (Or.inr ⟨wd, hm, by simp⟩)))

/-- Computable finite witness-local 64-byte `B2M16` preimage pool for a Frontend (`IxonLite`) +
Compiled `IxVM` verification pair `(pV, liteEnv)`. -/
def frontendIxVMPreimageTbl (pV : IxCCAiur.IxVM.VerifyParams)
    (liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv) : List ByteArray :=
  IxCCAiur.IxVM.Wire.byteArrayOfByteList pV.claim ::
    (pV.roles.map (fun kv => IxCCAiur.IxVM.Wire.byteArrayOfByteList kv.2) ++
     pV.consts.map (fun kv => IxCCAiur.IxVM.Wire.byteArrayOfByteList kv.2) ++
     blockProjImagesOfParams pV ++
     pV.trees.flatMap (fun kv => parseATreePreimagesOfRaw kv.2) ++
     (CanonATree.ofCanonicalList? liteEnv.claimable).elim [] CanonATree.preimages ++
     liteEnv.consts.map (fun kv => IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList kv.2)))

private theorem role_mem_preimageTbl {pV : IxCCAiur.IxVM.VerifyParams}
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {a : DigestWords} {raw : IxCCAiur.IxVM.Wire.ByteList}
    (h : (a, raw) ∈ pV.roles) :
    IxCCAiur.IxVM.Wire.byteArrayOfByteList raw ∈ frontendIxVMPreimageTbl pV liteEnv := by
  refine List.Mem.tail _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))))
  exact List.mem_map.mpr ⟨(a, raw), h, rfl⟩

private theorem const_mem_preimageTbl {pV : IxCCAiur.IxVM.VerifyParams}
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {a : DigestWords} {raw : IxCCAiur.IxVM.Wire.ByteList}
    (h : (a, raw) ∈ pV.consts) :
    IxCCAiur.IxVM.Wire.byteArrayOfByteList raw ∈ frontendIxVMPreimageTbl pV liteEnv := by
  refine List.Mem.tail _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))))
  exact List.mem_map.mpr ⟨(a, raw), h, rfl⟩

private theorem proj_mem_preimageTbl {pV : IxCCAiur.IxVM.VerifyParams}
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv} {img : ByteArray}
    (h : IxCCAiur.IxVM.AxiomsTreeSemantics.BlockProjImageIn pV img) :
    img ∈ frontendIxVMPreimageTbl pV liteEnv :=
  List.Mem.tail _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ (mem_blockProjImagesOfParams h)))))

private theorem authTree_mem_preimageTbl {pV : IxCCAiur.IxVM.VerifyParams}
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {root : Addr64} {seeds : List Addr64}
    (hPOk : ParamsByteListOk pV)
    (hAuth : IxCCAiur.IxVM.VerifySemantics.AuthATreeIn pV root seeds) :
    ∃ pt : CanonATree,
      pt.hash = root ∧
      pt.LeavesOk ∧
      pt.leaves = seeds ∧
      ∀ ba ∈ pt.preimages, ba ∈ frontendIxVMPreimageTbl pV liteEnv := by
  obtain ⟨raw, body, hMem, rfl, hPok, hRest, hHash, hLeaves⟩ := hAuth
  have hBodyOk : IxCCAiur.IxVM.WireLift.ByteListOk body :=
    (hPOk.2.2.2.2.1 (root.lo, .cons 226 body) hMem).2
  obtain ⟨pt, hBodyEq, hPtHash, hPtOk, hPtLeaves, _⟩ :=
    CanonATree.parseBodyWithRest_of_parseATreeBodyPure IxCCAiur.IxVM.Wire.wireParseFuel body hBodyOk hPok
  refine ⟨pt, hPtHash.trans hHash, hPtOk, hPtLeaves.trans hLeaves, fun ba hba => ?_⟩
  refine List.Mem.tail _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ ?_)))
  refine List.mem_flatMap.mpr ⟨(root.lo, .cons 226 body), hMem, ?_⟩
  simpa only [parseATreePreimagesOfRaw, hBodyEq, hRest] using hba

private theorem canonRoot_mem_preimageTbl {pV : IxCCAiur.IxVM.VerifyParams}
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {rootDig : Ix.Frontend.Circuit.Wire.DigestWords}
    (hInv : LiteEnvHashInv liteEnv)
    (hRoot : Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest
      liteEnv.claimable = some rootDig) :
    ∃ ct : CanonATree,
      ct.hash = ofFeDigest rootDig ∧
      ct.LeavesOk ∧
      (∀ a ∈ liteEnv.claimable, ofFeDigest a ∈ ct.leaves) ∧
      ∀ ba ∈ ct.preimages, ba ∈ frontendIxVMPreimageTbl pV liteEnv := by
  have hClaimOk : ∀ a ∈ liteEnv.claimable,
      IxCCAiur.IxVM.WireLift.Addr64Ok (ofFeDigest a) := by
    intro a ha
    obtain ⟨cB, _, rfl⟩ := hInv.2.1 a ha
    exact addr64Ok_ofFeDigest_blake3FeDigest cB
  obtain ⟨ct, hCtEq, hCtHash, hCtOk, hCtMem⟩ :=
    CanonATree.ofCanonicalList_of_canonicalMerkleRootWith hClaimOk hRoot
  refine ⟨ct, hCtHash, hCtOk, hCtMem, fun ba hba => ?_⟩
  refine List.Mem.tail _ (List.mem_append_left _ (List.mem_append_right _ ?_))
  rw [hCtEq]
  exact hba

private theorem liteConst_mem_preimageTbl (pV : IxCCAiur.IxVM.VerifyParams)
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {a : Ix.Frontend.Circuit.Wire.DigestWords} {cBytes : Ix.Frontend.Circuit.Wire.ByteList}
    (h : (a, cBytes) ∈ liteEnv.consts) :
    IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes) ∈
      frontendIxVMPreimageTbl pV liteEnv :=
  List.Mem.tail _ (List.mem_append_right _ (List.mem_map.mpr ⟨(a, cBytes), h, rfl⟩))

private theorem blake3BindingOn_not_threeWay {pV : IxCCAiur.IxVM.VerifyParams}
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {tbl : List ByteArray} (hSub : ∀ x ∈ frontendIxVMPreimageTbl pV liteEnv, x ∈ tbl)
    (hBind : Blake3BindingOn tbl)
    {bindAddr : Addr64} {rawRole : IxCCAiur.IxVM.Wire.ByteList}
    (hRoleMem : (bindAddr.lo, rawRole) ∈ pV.roles)
    {a : Ix.Frontend.Circuit.Wire.DigestWords} {cBytes : Ix.Frontend.Circuit.Wire.ByteList}
    (hConstMem : (a, cBytes) ∈ liteEnv.consts) :
    let refClaim := IxCCAiur.IxVM.Wire.byteArrayOfByteList pV.claim
    let refRole := IxCCAiur.IxVM.Wire.byteArrayOfByteList rawRole
    let refConst := IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)
    ¬ (IxCCAiur.IxVM.AxiomsTreeSemantics.ClaimBytesCollision pV refClaim ∨
       IxCCAiur.IxVM.AxiomsTreeSemantics.RoleTableBytesCollision pV bindAddr refRole ∨
       IxCCAiur.IxVM.AxiomsTreeSemantics.ConstBytesCollision pV refConst) := by
  intro refClaim refRole refConst hCol
  rcases hCol with hClm | hRol | hCon
  · exact hClm.1 rfl
  · obtain ⟨raw', hMem', hNe', hEq'⟩ := hRol
    exact hNe' (hBind.no_collision _ (hSub _ (role_mem_preimageTbl hMem'))
      _ (hSub _ (role_mem_preimageTbl hRoleMem)) hEq')
  · rcases hCon with ⟨raw', hMem', hNe', hEq'⟩ | ⟨img, hProj, hNe', hEq'⟩
    · exact hNe' (hBind.no_collision _ (hSub _ (const_mem_preimageTbl hMem'))
        _ (hSub _ (liteConst_mem_preimageTbl pV hConstMem)) hEq')
    · exact hNe' (hBind.no_collision _ (hSub _ (proj_mem_preimageTbl hProj))
        _ (hSub _ (liteConst_mem_preimageTbl pV hConstMem)) hEq')

private theorem byteArray_eq_of_seedStored_blake3Binding
    {pV : IxCCAiur.IxVM.VerifyParams} {rt : IxCCAiur.IxVM.IxonWire.WRoleTable}
    {env : Ix.Kernel.Env .anon} {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {tbl : List ByteArray} (hSub : ∀ x ∈ frontendIxVMPreimageTbl pV liteEnv, x ∈ tbl)
    (hBind : Blake3BindingOn tbl)
    {a : Ix.Frontend.Circuit.Wire.DigestWords} {cBytes : Ix.Frontend.Circuit.Wire.ByteList}
    (hConstMem : (a, cBytes) ∈ liteEnv.consts) (hHash : blake3FeDigest cBytes = a)
    (hSeed : IxCCAiur.IxVM.VerifySemantics.SeedStoredInEnv rt pV env (ofFeDigest a)) :
    ∃ (rawV : IxCCAiur.IxVM.Wire.ByteList) (pc : IxCCAiur.IxVM.IxonWire.ParsedWConst),
      ((ofFeDigest a).lo, rawV) ∈ pV.consts ∧
      IxCCAiur.IxVM.b2m16PureAddr64 rawV = ofFeDigest a ∧
      IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs rawV = some pc ∧
      IxCCAiur.IxVM.Wire.byteArrayOfByteList rawV =
        IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes) := by
  obtain ⟨rawV, pc, hMemV, hHashV, hParseV, _⟩ := hSeed
  refine ⟨rawV, pc, hMemV, hHashV, hParseV, ?_⟩
  refine hBind.no_collision _ (hSub _ (const_mem_preimageTbl hMemV))
    _ (hSub _ (liteConst_mem_preimageTbl pV hConstMem)) ?_
  refine IxCCAiur.IxVM.PartitionGlue.addressBlake3_eq_of_b2m16PureAddr64_eq_words ?_
  rw [hHashV, ← ofFeDigest_blake3FeDigest, hHash]

/-! ### Deterministic Frontend (`verifyElabIxonLitePure`) + Compiled `IxVM` (`Check` & `CheckEnv`) Theorems -/

private theorem resolveSingleConstTarget_mem_named {stx : Ix.Frontend.Stx}
    {liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv}
    {targetName : Ix.Name} {targetAddr : Ix.Frontend.Circuit.Wire.DigestWords}
    (hRes : Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget stx liteEnv =
      some (targetName, targetAddr)) :
    ∃ nm', (nm', targetAddr) ∈ liteEnv.named := by
  unfold Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget at hRes
  split at hRes
  · cases hRes
  split at hRes
  · cases hRes
  split at hRes
  · cases hRes
  rename_i _ _ _ _ _ ta hlu
  split at hRes
  · injection hRes with hPair
    cases (Prod.mk.injEq ..).mp hPair |>.2
    exact lookupNameAddr_mem _ hlu
  · cases hRes

private theorem ixvm_noFalse_ref_prep
    {pV : IxCCAiur.IxVM.VerifyParams} {dV : Digest16}
    {rawRole : IxCCAiur.IxVM.Wire.ByteList} {bindAddr : Addr64}
    (hOkV : ParamsByteListOk pV)
    (hvV : IxCCAiur.IxVM.verify pV
      (addr64OfDigest16 dV).lo.w0 (addr64OfDigest16 dV).lo.w1
      (addr64OfDigest16 dV).lo.w2 (addr64OfDigest16 dV).lo.w3
      (addr64OfDigest16 dV).lo.w4 (addr64OfDigest16 dV).lo.w5
      (addr64OfDigest16 dV).lo.w6 (addr64OfDigest16 dV).lo.w7
      (addr64OfDigest16 dV).hi.w0 (addr64OfDigest16 dV).hi.w1
      (addr64OfDigest16 dV).hi.w2 (addr64OfDigest16 dV).hi.w3
      (addr64OfDigest16 dV).hi.w4 (addr64OfDigest16 dV).hi.w5
      (addr64OfDigest16 dV).hi.w6 (addr64OfDigest16 dV).hi.w7 = 1)
    (hRoleMem : (bindAddr.lo, rawRole) ∈ pV.roles)
    (hRoleHash : IxCCAiur.IxVM.b2m16PureAddr64 rawRole = bindAddr) :
    let refClaim := IxCCAiur.IxVM.Wire.byteArrayOfByteList pV.claim
    let refRole := IxCCAiur.IxVM.Wire.byteArrayOfByteList rawRole
    IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      addr64OfDigest16 dV ∧
    IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim = pV.claim ∧
    IxCCAiur.IxVM.Wire.byteListOfByteArray refRole = rawRole ∧
    IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refRole) = bindAddr := by
  have hClaimHashV : IxCCAiur.IxVM.b2m16PureAddr64 pV.claim = addr64OfDigest16 dV := by
    unfold IxCCAiur.IxVM.verify IxCCAiur.IxVM.verifyClaimStore at hvV
    cases hrc : pV.index.readClaim
        (IxCCAiur.IxVM.Wire.addr64OfWords16
          (addr64OfDigest16 dV).lo.w0 (addr64OfDigest16 dV).lo.w1
          (addr64OfDigest16 dV).lo.w2 (addr64OfDigest16 dV).lo.w3
          (addr64OfDigest16 dV).lo.w4 (addr64OfDigest16 dV).lo.w5
          (addr64OfDigest16 dV).lo.w6 (addr64OfDigest16 dV).lo.w7
          (addr64OfDigest16 dV).hi.w0 (addr64OfDigest16 dV).hi.w1
          (addr64OfDigest16 dV).hi.w2 (addr64OfDigest16 dV).hi.w3
          (addr64OfDigest16 dV).hi.w4 (addr64OfDigest16 dV).hi.w5
          (addr64OfDigest16 dV).hi.w6 (addr64OfDigest16 dV).hi.w7) with
    | none =>
      rw [hrc] at hvV
      cases hvV
    | some _ =>
      obtain ⟨hcb, hh⟩ := IxCCAiur.IxVM.readClaim_sound hrc
      have hpeq : pV.index.claim = pV.claim := rfl
      rw [hpeq] at hcb
      subst hcb
      exact hh
  refine ⟨?_, IxCCAiur.IxVM.WireLift.byteListOfByteArray_ofByteList hOkV.1,
    IxCCAiur.IxVM.WireLift.byteListOfByteArray_ofByteList (hOkV.2.2.2.1 _ hRoleMem), ?_⟩
  · rw [← IxCCAiur.IxVM.PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress]
    exact hClaimHashV
  · rw [← IxCCAiur.IxVM.PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress]
    exact hRoleHash

/-- **Deterministic Trace-Level Composition (`verifyElabIxonLitePure` `kind = 3` + Compiled `IxVM` `Check`):**
From an accepted `verifyElabIxonLitePure` run `(pF, dFw)` of kind `3` (single constant target) and an
accepted self-contained Compiled `IxVM` `Check` run `(pV, dVw)` whose committed `targetAddr` equals
`pF.claim.outputAddr`:
1. Constructs concrete elaborated Lean module `(srcIxvm, stx, pEnv', elabEnv, liteEnv)` with
   `resolveSingleConstTarget stx liteEnv = some (targetName, targetAddr)` and `(targetAddr, cBytes) ∈ liteEnv.consts`.
2. Unconditionally (without `tbl`) yields verified `WRoleTable`, strictly non-empty `Ix.Kernel.Env .anon`,
   concrete `Ix.Kernel.Model VSet.{u} env`, `Ix.Kernel.Consistent env`, and `SeedStoredInEnv rt pV env (ofFeDigest targetAddr)`.
3. For any `tbl` covering `frontendIxVMPreimageTbl pV liteEnv` satisfying `Blake3BindingOn tbl`:
   - `pV.consts` stores exact `cBytes` (`ByteArray` equality);
   - **No proof of `False`:** `¬ IsRefFalseConst rt (byteArrayOfByteList (toIxvmByteList cBytes)) falseAddr`! -/
theorem compiled_frontend_ixon_lite_ixvm_check_composed_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pF pV : IxCCAiur.IxVM.VerifyParams} {dF dV : Digest16}
    (_hOkF : ParamsByteListOk pF)
    (hvF : verifyElabIxonLitePure pF
      (addr64OfDigest16 dF).lo.w0 (addr64OfDigest16 dF).lo.w1
      (addr64OfDigest16 dF).lo.w2 (addr64OfDigest16 dF).lo.w3
      (addr64OfDigest16 dF).lo.w4 (addr64OfDigest16 dF).lo.w5
      (addr64OfDigest16 dF).lo.w6 (addr64OfDigest16 dF).lo.w7
      (addr64OfDigest16 dF).hi.w0 (addr64OfDigest16 dF).hi.w1
      (addr64OfDigest16 dF).hi.w2 (addr64OfDigest16 dF).hi.w3
      (addr64OfDigest16 dF).hi.w4 (addr64OfDigest16 dF).hi.w5
      (addr64OfDigest16 dF).hi.w6 (addr64OfDigest16 dF).hi.w7 = 1)
    (hKindF : (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).kind = 3)
    (hOkV : ParamsByteListOk pV)
    (hvV : IxCCAiur.IxVM.verify pV
      (addr64OfDigest16 dV).lo.w0 (addr64OfDigest16 dV).lo.w1
      (addr64OfDigest16 dV).lo.w2 (addr64OfDigest16 dV).lo.w3
      (addr64OfDigest16 dV).lo.w4 (addr64OfDigest16 dV).lo.w5
      (addr64OfDigest16 dV).lo.w6 (addr64OfDigest16 dV).lo.w7
      (addr64OfDigest16 dV).hi.w0 (addr64OfDigest16 dV).hi.w1
      (addr64OfDigest16 dV).hi.w2 (addr64OfDigest16 dV).hi.w3
      (addr64OfDigest16 dV).hi.w4 (addr64OfDigest16 dV).hi.w5
      (addr64OfDigest16 dV).hi.w6 (addr64OfDigest16 dV).hi.w7 = 1)
    (hKindV : (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).kind = .check)
    (hSCV : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained pV.claim)
    (hLink : ofFeDigest (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).outputAddr =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).rest).rest).addr) :
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    let claimF := Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)
    ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Ix.Frontend.Stx)
      (pEnv' : Ix.Frontend.Parser.IxParserEnv) (elabEnv : Ix.Frontend.Elab.IxElabEnv)
      (liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv)
      (targetName : Ix.Name) (targetAddr : Ix.Frontend.Circuit.Wire.DigestWords)
      (cBytes : Ix.Frontend.Circuit.Wire.ByteList)
      (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (env : Ix.Kernel.Env .anon),
      ((ofFeDigest claimF.sourceAddr).lo, srcIxvm) ∈ pF.blobs ∧
      IxCCAiur.IxVM.b2m16PureAddr64 srcIxvm = ofFeDigest claimF.sourceAddr ∧
      Ix.Frontend.Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
      Ix.Frontend.Parser.parseModuleBytesRaw (ixvmWireToSym srcIxvm)
        Ix.Frontend.Parser.defaultParserEnv = some (stx, pEnv') ∧
      Ix.Frontend.Elab.elabModuleSyntaxCorePure stx Ix.Frontend.Elab.IxElabEnv.empty
        claimF.seedPrelude = .ok elabEnv ∧
      Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest elabEnv = .ok liteEnv ∧
      Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget stx liteEnv = some (targetName, targetAddr) ∧
      (targetAddr, cBytes) ∈ liteEnv.consts ∧
      blake3FeDigest cBytes = targetAddr ∧
      ofFeDigest targetAddr = ofFeDigest claimF.outputAddr ∧
      IxCCAiur.IxVM.VerifySemantics.AuthRoleTableIn pV
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).rest).bindingAddr rt ∧
      env.consts ≠ [] ∧
      IxCCAiur.IxVM.Soundness.KernelModelBundle Ix.Kernel.VSet.{u} env ∧
      Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
      Ix.Kernel.Consistent env ∧
      IxCCAiur.IxVM.VerifySemantics.SeedStoredInEnv rt pV env (ofFeDigest targetAddr) ∧
      (∀ (tbl : List ByteArray),
        (∀ x ∈ frontendIxVMPreimageTbl pV liteEnv, x ∈ tbl) →
        Blake3BindingOn tbl →
        (∃ (rawV : IxCCAiur.IxVM.Wire.ByteList) (pc : IxCCAiur.IxVM.IxonWire.ParsedWConst),
          ((ofFeDigest targetAddr).lo, rawV) ∈ pV.consts ∧
          IxCCAiur.IxVM.b2m16PureAddr64 rawV = ofFeDigest targetAddr ∧
          IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs rawV = some pc ∧
          IxCCAiur.IxVM.Wire.byteArrayOfByteList rawV =
            IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)) ∧
        ∀ falseAddr : Addr64,
          ¬ IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt
            (IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)) falseAddr) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, srcIxvm, stx, pEnv', elabEnv, liteEnv, hSrcMem, hSrcHash, hUtf8, hParse, _,
    hElab, hComp, hKindDisj⟩ := verifyElabIxonLitePure_sound hvF
  rcases hKindDisj with ⟨h2, _⟩ | ⟨_, _, targetName, targetAddr, hRes, hOutF⟩
  · rw [hKindF] at h2
    cases h2
  have hInv := compileClosedEnvLite_hashInv hComp
  obtain ⟨nm', hMemNamed'⟩ := resolveSingleConstTarget_mem_named hRes
  obtain ⟨cBytes, hConstMem, hConstHash⟩ := hInv.2.2 nm' targetAddr hMemNamed'
  set dVw := addr64OfDigest16 dV
  have hNoAsm := @IxCCAiur.IxVM.VerifySemantics.claimStoreFrontier_eq_none_of_claimBytes pV
    dVw.lo.w0 dVw.lo.w1 dVw.lo.w2 dVw.lo.w3 dVw.lo.w4 dVw.lo.w5 dVw.lo.w6 dVw.lo.w7 dVw.hi.w0 dVw.hi.w1 dVw.hi.w2 dVw.hi.w3 dVw.hi.w4 dVw.hi.w5 dVw.hi.w6 dVw.hi.w7 hSCV
  obtain ⟨_, hdrV, pCtxV, pTargetV, _, rt, st, env, hHdrV, _, _, _, hpCtxV, _, hpTargetV, _,
    _, _, _, _, _, hRTV, _, _, _, hBundle, hMod, hCons, hSeed, _⟩ :=
    IxCCAiur.IxVM.VerifySemantics.verify_check_selfContained_semantic Ix.Kernel.VSet.{u}
      hvV hKindV hNoAsm
  rw [← hpCtxV, ← hHdrV] at hRTV
  have hSeedAddr : IxCCAiur.IxVM.VerifySemantics.SeedStoredInEnv rt pV env (ofFeDigest targetAddr) := by
    rw [hOutF, hLink, hHdrV, hpCtxV, hpTargetV]
    exact hSeed
  have hNeEnv := IxCCAiur.IxVM.VerifySemantics.seedStoredInEnv_env_nonempty hSeedAddr
  refine ⟨srcIxvm, stx, pEnv', elabEnv, liteEnv, targetName, targetAddr, cBytes, rt, env,
    hSrcMem, hSrcHash, hUtf8, hParse, hElab, hComp, hRes, hConstMem, hConstHash, hOutF,
    hRTV, hNeEnv, hBundle, hMod, hCons, hSeedAddr, fun tbl hSub hBind => ?_⟩
  refine ⟨byteArray_eq_of_seedStored_blake3Binding hSub hBind hConstMem hConstHash hSeedAddr,
    fun falseAddr hFalse => ?_⟩
  obtain ⟨rawRole, hRoleMem, hRoleHash, hRoleParse, _⟩ := hRTV
  obtain ⟨hRefEq, hByteClaim, hByteRole, hRefRole⟩ := ixvm_noFalse_ref_prep hOkV hvV hRoleMem hRoleHash
  set refClaim := IxCCAiur.IxVM.Wire.byteArrayOfByteList pV.claim
  set refRole := IxCCAiur.IxVM.Wire.byteArrayOfByteList rawRole
  set refConst := IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)
  have hCol := @IxCCAiur.IxVM.AxiomsTreeSemantics.verify_check_no_False_runHashed_anyAdvice.{u + 1}
    Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
    pV dVw.lo.w0 dVw.lo.w1 dVw.lo.w2 dVw.lo.w3 dVw.lo.w4 dVw.lo.w5 dVw.lo.w6 dVw.lo.w7 dVw.hi.w0 dVw.hi.w1 dVw.hi.w2 dVw.hi.w3 dVw.hi.w4 dVw.hi.w5 dVw.hi.w6 dVw.hi.w7
    refClaim refRole refConst rt falseAddr
    hvV hOkV hRefEq (hByteClaim.symm ▸ hKindV) (hByteClaim.symm ▸ hSCV)
    (by rw [hByteClaim]; exact hRefRole) (hByteRole.symm ▸ hRoleParse)
    (by
      rw [hByteClaim, ← IxCCAiur.IxVM.PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress,
        ← ofFeDigest_blake3FeDigest, hConstHash, hOutF, hLink])
    hFalse
  rw [hByteClaim] at hCol
  exact blake3BindingOn_not_threeWay hSub hBind hRoleMem hConstMem hCol

/-- **Deterministic Trace-Level Composition (`verifyElabIxonLitePure` `kind = 2` + Compiled `IxVM` `CheckEnv`):**
From an accepted `verifyElabIxonLitePure` run `(pF, dFw)` of kind `2` (`AssumptionTree` Merkle root)
and an accepted self-contained Compiled `IxVM` `CheckEnv` run `(pV, dVw)` whose committed `rootAddr`
equals `pF.claim.outputAddr`:
1. Constructs concrete `(srcIxvm, stx, pEnv', elabEnv, liteEnv)` with
   `canonicalMerkleRootWith blake3FeDigest liteEnv.claimable = some rootDig`.
2. Unconditionally yields `rt`, strictly non-empty `seeds` & `env : Ix.Kernel.Env .anon`,
   `Nonempty (Ix.Kernel.Model VSet.{u} env)`, `Ix.Kernel.Consistent env`, and `SeedStoredInEnv`
   for all `seeds`.
3. For any `tbl` covering `frontendIxVMPreimageTbl pV liteEnv` satisfying `Blake3BindingOn tbl`:
   - EVERY claimable constant `a ∈ liteEnv.claimable` lies in `seeds`, has exact compiled bytes
     `cBytes` stored in `pV.consts` (`ByteArray` equality), AND
   - **No proof of `False`:** `¬ IsRefFalseConst rt (byteArrayOfByteList (toIxvmByteList cBytes)) falseAddr`! -/
theorem compiled_frontend_ixon_lite_ixvm_checkEnv_composed_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {pF pV : IxCCAiur.IxVM.VerifyParams} {dF dV : Digest16}
    (_hOkF : ParamsByteListOk pF)
    (hvF : verifyElabIxonLitePure pF
      (addr64OfDigest16 dF).lo.w0 (addr64OfDigest16 dF).lo.w1
      (addr64OfDigest16 dF).lo.w2 (addr64OfDigest16 dF).lo.w3
      (addr64OfDigest16 dF).lo.w4 (addr64OfDigest16 dF).lo.w5
      (addr64OfDigest16 dF).lo.w6 (addr64OfDigest16 dF).lo.w7
      (addr64OfDigest16 dF).hi.w0 (addr64OfDigest16 dF).hi.w1
      (addr64OfDigest16 dF).hi.w2 (addr64OfDigest16 dF).hi.w3
      (addr64OfDigest16 dF).hi.w4 (addr64OfDigest16 dF).hi.w5
      (addr64OfDigest16 dF).hi.w6 (addr64OfDigest16 dF).hi.w7 = 1)
    (hKindF : (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).kind = 2)
    (hOkV : ParamsByteListOk pV)
    (hvV : IxCCAiur.IxVM.verify pV
      (addr64OfDigest16 dV).lo.w0 (addr64OfDigest16 dV).lo.w1
      (addr64OfDigest16 dV).lo.w2 (addr64OfDigest16 dV).lo.w3
      (addr64OfDigest16 dV).lo.w4 (addr64OfDigest16 dV).lo.w5
      (addr64OfDigest16 dV).lo.w6 (addr64OfDigest16 dV).lo.w7
      (addr64OfDigest16 dV).hi.w0 (addr64OfDigest16 dV).hi.w1
      (addr64OfDigest16 dV).hi.w2 (addr64OfDigest16 dV).hi.w3
      (addr64OfDigest16 dV).hi.w4 (addr64OfDigest16 dV).hi.w5
      (addr64OfDigest16 dV).hi.w6 (addr64OfDigest16 dV).hi.w7 = 1)
    (hKindV : (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).kind = .checkEnv)
    (hSCV : IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained pV.claim)
    (hLink : ofFeDigest (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).outputAddr =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).rest).rest).addr) :
    let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
    let claimF := Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)
    ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Ix.Frontend.Stx)
      (pEnv' : Ix.Frontend.Parser.IxParserEnv) (elabEnv : Ix.Frontend.Elab.IxElabEnv)
      (liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv)
      (rootDig : Ix.Frontend.Circuit.Wire.DigestWords)
      (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (seeds : List Addr64)
      (env : Ix.Kernel.Env .anon),
      ((ofFeDigest claimF.sourceAddr).lo, srcIxvm) ∈ pF.blobs ∧
      IxCCAiur.IxVM.b2m16PureAddr64 srcIxvm = ofFeDigest claimF.sourceAddr ∧
      Ix.Frontend.Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
      Ix.Frontend.Parser.parseModuleBytesRaw (ixvmWireToSym srcIxvm)
        Ix.Frontend.Parser.defaultParserEnv = some (stx, pEnv') ∧
      Ix.Frontend.Elab.elabModuleSyntaxCorePure stx Ix.Frontend.Elab.IxElabEnv.empty
        claimF.seedPrelude = .ok elabEnv ∧
      Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest elabEnv = .ok liteEnv ∧
      Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest liteEnv.claimable =
        some rootDig ∧
      ofFeDigest rootDig = ofFeDigest claimF.outputAddr ∧
      IxCCAiur.IxVM.VerifySemantics.AuthRoleTableIn pV
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).rest).bindingAddr rt ∧
      IxCCAiur.IxVM.VerifySemantics.AuthATreeIn pV (ofFeDigest rootDig) seeds ∧
      seeds ≠ [] ∧
      env.consts ≠ [] ∧
      IxCCAiur.IxVM.Soundness.KernelModelBundle Ix.Kernel.VSet.{u} env ∧
      Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
      Ix.Kernel.Consistent env ∧
      (∀ s ∈ seeds, IxCCAiur.IxVM.VerifySemantics.SeedStoredInEnv rt pV env s) ∧
      (∀ (tbl : List ByteArray),
        (∀ x ∈ frontendIxVMPreimageTbl pV liteEnv, x ∈ tbl) →
        Blake3BindingOn tbl →
        ∀ a ∈ liteEnv.claimable,
          ∃ cBytes : Ix.Frontend.Circuit.Wire.ByteList,
            (a, cBytes) ∈ liteEnv.consts ∧
            blake3FeDigest cBytes = a ∧
            ofFeDigest a ∈ seeds ∧
            IxCCAiur.IxVM.VerifySemantics.SeedStoredInEnv rt pV env (ofFeDigest a) ∧
            (∃ (rawV : IxCCAiur.IxVM.Wire.ByteList) (pc : IxCCAiur.IxVM.IxonWire.ParsedWConst),
              ((ofFeDigest a).lo, rawV) ∈ pV.consts ∧
              IxCCAiur.IxVM.b2m16PureAddr64 rawV = ofFeDigest a ∧
              IxCCAiur.IxVM.IxonWire.parseWConstantWithRefs rawV = some pc ∧
              IxCCAiur.IxVM.Wire.byteArrayOfByteList rawV =
                IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)) ∧
            ∀ falseAddr : Addr64,
              ¬ IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt
                (IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)) falseAddr) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨_, _, _, srcIxvm, stx, pEnv', elabEnv, liteEnv, hSrcMem, hSrcHash, hUtf8, hParse, _,
    hElab, hComp, hKindDisj⟩ := verifyElabIxonLitePure_sound hvF
  rcases hKindDisj with ⟨_, rootDig, hRoot, hOutF, _⟩ | ⟨h3, _⟩
  swap
  · rw [hKindF] at h3
    cases h3
  have hInv := compileClosedEnvLite_hashInv hComp
  set dVw := addr64OfDigest16 dV
  have hNoAsm := @IxCCAiur.IxVM.VerifySemantics.claimStoreFrontier_eq_none_of_claimBytes pV
    dVw.lo.w0 dVw.lo.w1 dVw.lo.w2 dVw.lo.w3 dVw.lo.w4 dVw.lo.w5 dVw.lo.w6 dVw.lo.w7 dVw.hi.w0 dVw.hi.w1 dVw.hi.w2 dVw.hi.w3 dVw.hi.w4 dVw.hi.w5 dVw.hi.w6 dVw.hi.w7 hSCV
  obtain ⟨_, hdrV, pCtxV, pRootV, _, rt, _, seeds, env, hHdrV, _, _, _, hpCtxV, _, hpRootV, _,
    _, _, _, _, _, hRTV, _, hAuthTree, hSeedsNe, _, hBundle, hMod, hCons, hSeedAll, _⟩ :=
    IxCCAiur.IxVM.VerifySemantics.verify_checkEnv_selfContained_semantic Ix.Kernel.VSet.{u}
      hvV hKindV hNoAsm
  rw [← hpCtxV, ← hHdrV] at hRTV
  have hAuthTree' : IxCCAiur.IxVM.VerifySemantics.AuthATreeIn pV (ofFeDigest rootDig) seeds := by
    rw [hOutF, hLink, hHdrV, hpCtxV, hpRootV]
    exact hAuthTree
  have hNeEnv : env.consts ≠ [] := by
    cases hsd : seeds with
    | nil => exact absurd hsd hSeedsNe
    | cons s0 _ =>
      exact IxCCAiur.IxVM.VerifySemantics.seedStoredInEnv_env_nonempty
        (hSeedAll s0 (hsd ▸ List.Mem.head _)).2
  refine ⟨srcIxvm, stx, pEnv', elabEnv, liteEnv, rootDig, rt, seeds, env,
    hSrcMem, hSrcHash, hUtf8, hParse, hElab, hComp, hRoot, hOutF,
    hRTV, hAuthTree', hSeedsNe, hNeEnv, hBundle, hMod, hCons,
    fun s hs => (hSeedAll s hs).2, fun tbl hSub hBind a ha => ?_⟩
  obtain ⟨cBytes, hConstMem, hConstHash⟩ := hInv.2.1 a ha
  obtain ⟨ct, hCtHash, hCtOk, hCtMem, hCtPre⟩ := canonRoot_mem_preimageTbl (pV := pV) hInv hRoot
  have hInAnySeeds : ∀ seeds',
      IxCCAiur.IxVM.VerifySemantics.AuthATreeIn pV (ofFeDigest rootDig) seeds' →
      ofFeDigest a ∈ seeds' := by
    intro seeds' hAuth'
    obtain ⟨pt', hPtHash', hPtOk', hPtLeaves', hPtPre'⟩ :=
      authTree_mem_preimageTbl (liteEnv := liteEnv) hOkV hAuth'
    have hEq' := CanonATree.leaves_eq_of_blake3Binding hBind ct pt' (hCtHash.trans hPtHash'.symm)
      hCtOk hPtOk' (fun ba hba => hSub ba (hCtPre ba hba)) (fun ba hba => hSub ba (hPtPre' ba hba))
    rw [← hPtLeaves', ← hEq']
    exact hCtMem a ha
  have haInSeeds := hInAnySeeds seeds hAuthTree'
  have hSeedA := (hSeedAll (ofFeDigest a) haInSeeds).2
  refine ⟨cBytes, hConstMem, hConstHash, haInSeeds, hSeedA,
    byteArray_eq_of_seedStored_blake3Binding hSub hBind hConstMem hConstHash hSeedA,
    fun falseAddr hFalse => ?_⟩
  obtain ⟨rawRole, hRoleMem, hRoleHash, hRoleParse, _⟩ := hRTV
  obtain ⟨hRefEq, hByteClaim, hByteRole, hRefRole⟩ := ixvm_noFalse_ref_prep hOkV hvV hRoleMem hRoleHash
  set refClaim := IxCCAiur.IxVM.Wire.byteArrayOfByteList pV.claim
  set refRole := IxCCAiur.IxVM.Wire.byteArrayOfByteList rawRole
  set refConst := IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)
  have hCol := @IxCCAiur.IxVM.AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice.{u + 1}
    Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
    pV dVw.lo.w0 dVw.lo.w1 dVw.lo.w2 dVw.lo.w3 dVw.lo.w4 dVw.lo.w5 dVw.lo.w6 dVw.lo.w7 dVw.hi.w0 dVw.hi.w1 dVw.hi.w2 dVw.hi.w3 dVw.hi.w4 dVw.hi.w5 dVw.hi.w6 dVw.hi.w7
    refClaim refRole refConst rt falseAddr
    hvV hOkV hRefEq (hByteClaim.symm ▸ hKindV) (hByteClaim.symm ▸ hSCV)
    (by rw [hByteClaim]; exact hRefRole) (hByteRole.symm ▸ hRoleParse)
    (fun seeds' hAuth' => by
      rw [hByteClaim, ← hLink, ← hOutF] at hAuth'
      rw [← IxCCAiur.IxVM.PartitionGlue.b2m16PureAddr64_eq_addr64OfAddress,
        ← ofFeDigest_blake3FeDigest, hConstHash]
      exact hInAnySeeds seeds' hAuth')
    hFalse
  rw [hByteClaim] at hCol
  exact blake3BindingOn_not_threeWay hSub hBind hRoleMem hConstMem hCol

/-- **Unified End-to-End Frontend → `IxonLite` → Compiled `IxVM` Conclusion (`FrontendIxVMComposedConclusion`):**
Combines `CompiledElabIxonLiteConclusion dF` and `IxVMCompiledConclusion VSet.{u} dV` together with:
1. Full `IxVMNoFalseRunCollision` / `IxVMNoFalseCheckEnvRunCollision` on any consumer `False`-typed
   `Check` / `CheckEnv` reference claim at `dV`;
2. Compositional `Check` (`kind = 3`) & `CheckEnv` (`kind = 2`) soundness for ANY accepted pair
   `(pF, pV)` linking `claimF.outputAddr` to `IxVM`'s self-contained `targetAddr` / `rootAddr`:
   yielding the concrete elaborated `IxonLiteEnv`, a verified non-empty `Ix.Kernel.Env .anon`,
   `Nonempty (Ix.Kernel.Model VSet.{u} env) ∧ Ix.Kernel.Consistent env`, and under `Blake3BindingOn tbl`,
   exact byte-for-byte agreement and `¬ IsRefFalseConst` (`no-False`) on `IxonLite`'s own compiled constants! -/
def FrontendIxVMComposedConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (dF dV : Digest16) : Prop :=
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  CompiledElabIxonLiteConclusion dF ∧
  IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
  (∀ (refClaim refRoleBytes refConstBytes : ByteArray)
      (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (falseAddr : Addr64),
    IsFalseCheckClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr →
    IxVMNoFalseRunCollision dV refClaim refRoleBytes refConstBytes) ∧
  (∀ (refClaim refRoleBytes refConstBytes : ByteArray)
      (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (falseAddr : Addr64),
    IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr →
    IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes) ∧
  (∀ (pF pV : IxCCAiur.IxVM.VerifyParams),
    let dFw := addr64OfDigest16 dF
    let dVw := addr64OfDigest16 dV
    ParamsByteListOk pF →
    ParamsByteListOk pV →
    verifyElabIxonLitePure pF dFw.lo.w0 dFw.lo.w1 dFw.lo.w2 dFw.lo.w3 dFw.lo.w4 dFw.lo.w5 dFw.lo.w6 dFw.lo.w7 dFw.hi.w0 dFw.hi.w1 dFw.hi.w2 dFw.hi.w3 dFw.hi.w4 dFw.hi.w5 dFw.hi.w6 dFw.hi.w7 = 1 →
    IxCCAiur.IxVM.verify pV dVw.lo.w0 dVw.lo.w1 dVw.lo.w2 dVw.lo.w3 dVw.lo.w4 dVw.lo.w5 dVw.lo.w6 dVw.lo.w7 dVw.hi.w0 dVw.hi.w1 dVw.hi.w2 dVw.hi.w3 dVw.hi.w4 dVw.hi.w5 dVw.hi.w6 dVw.hi.w7 = 1 →
    IxCCAiur.IxVM.VerifySemantics.ClaimBytesSelfContained pV.claim →
    ofFeDigest (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).outputAddr =
      (IxCCAiur.IxVM.Wire.parseAddr64
        (IxCCAiur.IxVM.ClaimVerify.parseClaimContext
          (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).rest).rest).addr →
    (((Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).kind = 3 →
      (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).kind = .check →
      ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Ix.Frontend.Stx)
        (pEnv' : Ix.Frontend.Parser.IxParserEnv) (elabEnv : Ix.Frontend.Elab.IxElabEnv)
        (liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv)
        (targetName : Ix.Name) (targetAddr : Ix.Frontend.Circuit.Wire.DigestWords)
        (cBytes : Ix.Frontend.Circuit.Wire.ByteList)
        (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (env : Ix.Kernel.Env .anon),
        ((ofFeDigest (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).sourceAddr).lo, srcIxvm) ∈ pF.blobs ∧
        IxCCAiur.IxVM.b2m16PureAddr64 srcIxvm =
          ofFeDigest (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).sourceAddr ∧
        Ix.Frontend.Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
        Ix.Frontend.Parser.parseModuleBytesRaw (ixvmWireToSym srcIxvm)
          Ix.Frontend.Parser.defaultParserEnv = some (stx, pEnv') ∧
        Ix.Frontend.Elab.elabModuleSyntaxCorePure stx Ix.Frontend.Elab.IxElabEnv.empty
          (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).seedPrelude = .ok elabEnv ∧
        Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest elabEnv = .ok liteEnv ∧
        Ix.Frontend.Circuit.IxonLite.resolveSingleConstTarget stx liteEnv = some (targetName, targetAddr) ∧
        (targetAddr, cBytes) ∈ liteEnv.consts ∧
        blake3FeDigest cBytes = targetAddr ∧
        Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
        Ix.Kernel.Consistent env ∧
        IxCCAiur.IxVM.VerifySemantics.SeedStoredInEnv rt pV env (ofFeDigest targetAddr) ∧
        (∀ (tbl : List ByteArray),
          (∀ x ∈ frontendIxVMPreimageTbl pV liteEnv, x ∈ tbl) →
          Blake3BindingOn tbl →
          ∀ falseAddr : Addr64,
            ¬ IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt
              (IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)) falseAddr)) ∧
     ((Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).kind = 2 →
      (IxCCAiur.IxVM.Wire.parseClaimHeader pV.claim).kind = .checkEnv →
      ∃ (srcIxvm : IxCCAiur.IxVM.Wire.ByteList) (stx : Ix.Frontend.Stx)
        (pEnv' : Ix.Frontend.Parser.IxParserEnv) (elabEnv : Ix.Frontend.Elab.IxElabEnv)
        (liteEnv : Ix.Frontend.Circuit.IxonLite.IxonLiteEnv)
        (rootDig : Ix.Frontend.Circuit.Wire.DigestWords)
        (rt : IxCCAiur.IxVM.IxonWire.WRoleTable) (seeds : List Addr64)
        (env : Ix.Kernel.Env .anon),
        ((ofFeDigest (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).sourceAddr).lo, srcIxvm) ∈ pF.blobs ∧
        IxCCAiur.IxVM.b2m16PureAddr64 srcIxvm =
          ofFeDigest (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).sourceAddr ∧
        Ix.Frontend.Sym.validateUtf8 (ixvmWireToSym srcIxvm) = true ∧
        Ix.Frontend.Parser.parseModuleBytesRaw (ixvmWireToSym srcIxvm)
          Ix.Frontend.Parser.defaultParserEnv = some (stx, pEnv') ∧
        Ix.Frontend.Elab.elabModuleSyntaxCorePure stx Ix.Frontend.Elab.IxElabEnv.empty
          (Ix.Frontend.Circuit.Wire.parseElabClaim (ofIxvmByteList pF.claim)).seedPrelude = .ok elabEnv ∧
        Ix.Frontend.Circuit.IxonLite.compileClosedEnvLiteWith blake3FeDigest elabEnv = .ok liteEnv ∧
        Ix.Frontend.Circuit.IxonLite.canonicalMerkleRootWith blake3FeDigest liteEnv.claimable =
          some rootDig ∧
        Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
        Ix.Kernel.Consistent env ∧
        (∀ (tbl : List ByteArray),
          (∀ x ∈ frontendIxVMPreimageTbl pV liteEnv, x ∈ tbl) →
          Blake3BindingOn tbl →
          ∀ a ∈ liteEnv.claimable,
            ∃ cBytes : Ix.Frontend.Circuit.Wire.ByteList,
              (a, cBytes) ∈ liteEnv.consts ∧
              ofFeDigest a ∈ seeds ∧
              IxCCAiur.IxVM.VerifySemantics.SeedStoredInEnv rt pV env (ofFeDigest a) ∧
              ∀ falseAddr : Addr64,
                ¬ IxCCAiur.IxVM.AxiomsTreeSemantics.IsRefFalseConst rt
                  (IxCCAiur.IxVM.Wire.byteArrayOfByteList (toIxvmByteList cBytes)) falseAddr))))

/-- Compose any accepted `CompiledElabIxonLiteConclusion dF` and `IxVMCompiledConclusion VSet.{u} dV`
directly into `FrontendIxVMComposedConclusion hΩ dF dV`. -/
theorem frontendIxVMComposedConclusion_of_conclusions
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {dF dV : Digest16}
    (hF : CompiledElabIxonLiteConclusion dF)
    (hV : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV) :
    FrontendIxVMComposedConclusion hΩ dF dV := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  refine ⟨hF, hV,
    fun refClaim refRoleBytes refConstBytes rt falseAddr hFl =>
      ixvmNoFalseRunCollision_of_compiledConclusion_VSet hΩ hV hFl,
    fun refClaim refRoleBytes refConstBytes rt falseAddr hFl =>
      ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hV hFl,
    fun pF pV hOkF hOkV hvF hvV hSCV hLink => ⟨?_, ?_⟩⟩
  · intro hKF hKV
    obtain ⟨srcIxvm, stx, pEnv', elabEnv, liteEnv, targetName, targetAddr, cBytes, rt, env,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, _, hMod, hCons, hSeed, hNoF⟩ :=
      compiled_frontend_ixon_lite_ixvm_check_composed_VSet hΩ hOkF hvF hKF hOkV hvV hKV hSCV hLink
    exact ⟨srcIxvm, stx, pEnv', elabEnv, liteEnv, targetName, targetAddr, cBytes, rt, env,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, hMod, hCons, hSeed,
      fun tbl hSub hBind => (hNoF tbl hSub hBind).2⟩
  · intro hKF hKV
    obtain ⟨srcIxvm, stx, pEnv', elabEnv, liteEnv, rootDig, rt, seeds, env,
      h1, h2, h3, h4, h5, h6, h7, _, _, _, _, _, _, hMod, hCons, _, hNoF⟩ :=
      compiled_frontend_ixon_lite_ixvm_checkEnv_composed_VSet hΩ hOkF hvF hKF hOkV hvV hKV hSCV hLink
    exact ⟨srcIxvm, stx, pEnv', elabEnv, liteEnv, rootDig, rt, seeds, env,
      h1, h2, h3, h4, h5, h6, h7, hMod, hCons, fun tbl hSub hBind a ha => by
        obtain ⟨cBytes, hm, _, hInSeeds, hSeedA, _, hNF⟩ := hNoF tbl hSub hBind a ha
        exact ⟨cBytes, hm, hInSeeds, hSeedA, hNF⟩⟩

/-! ## Section 8: Probabilistic 123-Bit Two-Key Shared Byte-ROM E2E Composition -/

section SharedByteROM

private theorem transcriptLoad_v6Batch_mono {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (x : DomainSep.KeyedInput) :
    transcriptLoad .v6Batch B₁ x ≤ transcriptLoad .v6Batch B₂ x := by
  unfold transcriptLoad
  split_ifs
  · exact min_le_min_left _ hB
  · exact le_rfl

private theorem acceptedBatchInWithCap_of_prefix {rowCap : ℕ} {key : Key}
    {l₁ l₂ : Cryptix.CertiFRI.Oracle.Log ByteAns} {d : Digest}
    {o : ByteArray × ByteArray × ByteArray}
    (hl : l₁ <+: l₂) (h : AcceptedBatchInWithCap rowCap key l₂ d o) :
    AcceptedBatchInWithCap rowCap key l₁ d o := by
  rcases h with ⟨⟨G, hG, hacc⟩, hpol⟩
  exact ⟨⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hl), hacc⟩, hpol⟩

private theorem genRoots_pairSetup_fst (sysF : System Goldilocks Digest)
    (TF : FixedTrace Goldilocks) (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) :
    Cryptix.CertiFRI.P3.SetupKeyed.GenRoots sysF TF Prod.fst
      (Cryptix.CertiFRI.P3.SetupKeyed.pairSetup (keygenRoot sysF TF) (keygenRoot sysV TV)) := by
  intro k l h
  obtain ⟨k₁, l₁, h₁, h₂⟩ := Cryptix.CertiFRI.Oracle.OracleComp.outcome_bind.mp h
  obtain ⟨k₂, l₂, _, h₃⟩ := Cryptix.CertiFRI.Oracle.OracleComp.outcome_bind.mp h₂
  obtain ⟨rfl, rfl⟩ := Cryptix.CertiFRI.Oracle.OracleComp.outcome_pure.mp h₃
  exact (Cryptix.CertiFRI.P3.SetupKeyed.rootIs_keygenRoot h₁).of_prefix h₂.prefix

private theorem setup_pinned_queries_le_pow48 {NT₁ NT₂ q S : ℕ}
    (h₁ : NT₁ ≤ 2 ^ 34) (h₂ : NT₂ ≤ 2 ^ 34) (hS : S ≤ 2 ^ 16) (hq : q < 2 ^ 16) :
    (NT₁ + NT₂) + (NT₁ + ByteQueries.pinnedBatchQueries q S) ≤ 2 ^ 48 := by
  rw [ByteQueries.pinnedBatchQueries_eq]
  have hmul : S * (50721 + 6985 * q) ≤ 2 ^ 16 * (50721 + 6985 * 2 ^ 16) :=
    Nat.mul_le_mul hS (by omega)
  omega

private abbrev SimBoundHolds (key : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks)
    (verifyM : Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → OracleComp ByteAns Bool) : Prop :=
  let prof := Pinned.aiurProfile key
  let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
  let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
  ∀ (A' : Type) (E : OracleComp ByteAns A') (Q' W' : ℕ),
    E.QueryBound Q' →
    E.QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W' →
    prob (fun _ l =>
        Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted prof key verifyM
          (fun l d pb =>
            Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
              key (sys.withFixedCommit default) T prof.bounds (569 / 1024) l d pb) l)
      E [] ≤ min 1 (simBound NT SQ Q' W')

private theorem sim_plain_field_base_tight_of_pinned_checks
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hkey : Pinned.keyOk key = true)
    (hbase : Pinned.keyedBaseOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hsys : key.toPinnedSystem = some sys)
    (hT : fixedTraceOk sys T = true)
    (hcommit : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hbl : key.params.logBlowup = 2) (hqn : 128 ≤ key.params.numQueries)
    (hqpow : key.params.queryPowBits = 20) (s₀ : Digest) :
    (∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d)) ∧
    (∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d)) ∧
    sys.FixedOk ∧
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      SimBoundHolds key sys T verifyM := by
  obtain ⟨-, hfloor, _, -, _, -, -, -, -⟩ := Pinned.keyOk_checks hkey
  obtain ⟨hsysT, hfam, hckT', hadm, hpinOk, hmainOk, hdecK, hfixedOk⟩ :=
    pinned_key_decode_and_fixedOk hkey hbase hfixed hsys hcommit
  have hpl : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sys.withFixedCommit default) = true := by
    simpa [Pinned.keyedPlainOk, hfam] using hplain
  have hcpow : (Pinned.aiurProfile key).fri.commitPowBits ≤ 64 := by
    have := (Pinned.keyFloorOk_spec hfloor).2
    show key.params.commitPowBits ≤ 64
    omega
  obtain ⟨verifyM, hv, hsim⟩ :=
    Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.verifyBytesPinned_knowledgeField_v6_569_sim_checked_unique_plain_field_base_tight
      (P := Pinned.aiurProfile key) (k₀ := key) (sys := sys.withFixedCommit default) (T := T)
      (fe_wireOk_of_pinnedKeyOk hkey) hckT' (hsysT default) hT (Pinned.aiurProfile_multiArity hfloor)
      hbl hqn hqpow hcpow hadm hpinOk hmainOk hpl s₀
  exact ⟨hdecK, hsysT, hfixedOk, verifyM, hv, fun A E Q W hQ hW =>
    le_min (prob_le_one _ _ _) (hsim A E Q W hQ hW)⟩

private theorem prob_afterSetup_byteExperiment_simBound
    {rowCap : ℕ} {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    (hsys : key.toPinnedSystem = some sys)
    (hcommit : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hdecK : ∀ d, decodeKey (encodeKey (keyWith key d)) = some (keyWith key d))
    (hsysT : ∀ d, (keyWith key d).toPinnedSystem = some (sys.withFixedCommit d))
    (hfixedOk : sys.FixedOk)
    {verifyM : Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf (Pinned.aiurProfile key) key sys T)
      (fixedRootQueries GoldilocksExt3.starkModel sys T +
        ByteQueries.pinnedBatchQueries sys.fri.numQueries (Pinned.aiurProfile key).bounds.shards)
      verifyM)
    (hsim : SimBoundHolds key sys T verifyM)
    {K A : Type} {setup : OracleComp ByteAns K} {NS : ℕ} (hSetup : setup.QueryBound NS)
    {keyOf : K → Digest} (hGen : Cryptix.CertiFRI.P3.SetupKeyed.GenRoots sys T keyOf setup)
    {advK : K → OracleComp ByteAns A} {Q W : ℕ}
    (hQ : ∀ k, (advK k).QueryBound Q)
    (hW : ∀ k, (advK k).QueryCost (transcriptLoad .v6Batch ((Pinned.aiurProfile key).bounds.shards + 1)) W)
    (out : A → ByteArray × ByteArray × ByteArray)
    {entryIdx : ℕ} {Concl : Digest16 → Prop}
    (hLift : ∀ (B : Cryptix.CertiFRI.Stark.BatchBounds) (pre : Cryptix.CertiFRI.Stark.BatchPreamble Goldilocks Digest)
      (d : Digest16),
      BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel sys T Goldilocks.toZMod B pre →
      AcceptedBatchFacts rowCap key sys pre →
      batchClaimsFp pre = [claimFp entryIdx d] →
      Concl d) :
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    let ND := NT + N
    prob (fun r l =>
        AcceptedBatchInWithCap rowCap key l (keyOf r.1.1) (out r.1.2) ∧
        ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧ ¬ Concl d)
      (byteExperiment verifyM (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup setup advK)
        fun p => (keyOf p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
      min 1 (simBound NT SQ ((NS + Q) + ND)
        (NS * (prof.bounds.shards + 1) + W + ND * (prof.bounds.shards + 1))) := by
  intro prof N NT SQ ND
  let Bexp := Cryptix.CertiFRI.P3.SetupKeyed.afterSetup setup advK
  have hB_roots : Cryptix.CertiFRI.P3.SetupKeyed.RootsTo (sys.withFixedCommit default) T keyOf Bexp :=
    Cryptix.CertiFRI.P3.SetupKeyed.rootsTo_afterSetup hGen advK
  have hExpQ := Cryptix.CertiFRI.P3.ByteLink.queryBound_byteExperiment hv.queryBound
    (Cryptix.CertiFRI.P3.SetupKeyed.queryBound_afterSetup hSetup hQ)
    (fun p => (keyOf p.1, pinnedBatchOf (out p.2).2.2))
  have hExpW := Cryptix.CertiFRI.P3.ByteLinkHybrid.queryCost_byteExperiment
    (fun a => (hv.queryBound a).queryCost (transcriptLoad_le .v6Batch (prof.bounds.shards + 1)))
    (Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.queryCost_afterSetup_load hSetup hW)
    (fun p => (keyOf p.1, pinnedBatchOf (out p.2).2.2))
  refine (prob_mono_of_outcome (E' := fun _ l =>
      Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.LogInvalidAccepted prof key verifyM
        (fun l d pb =>
          Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase.ExtractedFieldPlainBaseValidBytes
            key (sys.withFixedCommit default) T prof.bounds (569 / 1024) l d pb) l)
    (fun r l hr hBad => ?_)).trans (hsim _ _ _ _ hExpQ hExpW)
  obtain ⟨⟨⟨G, hG, hacc⟩, hpol⟩, d, hc, hnot⟩ := hBad
  refine Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim.logInvalidAccepted_of_byteExperiment
    (sys := sys.withFixedCommit default) hdecK hsysT hv hB_roots hr ⟨G, hG, hacc⟩ fun hValid => ?_
  obtain ⟨hFacts, hcl⟩ :=
    frontend_facts_of_accepted_batch_withCap hsys hcommit hdecK hfixedOk hacc hpol
  exact hnot (hLift prof.bounds _ d hValid.holds hFacts (hcl entryIdx d hc))

private theorem setup_query_and_sq_bounds
    {key : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {NS : ℕ}
    (hsys : key.toPinnedSystem = some sys) (hkey : Pinned.keyOk key = true)
    (hT : fixedTraceOk sys T = true)
    (hNS : NS ≤ fixedRootQueries GoldilocksExt3.starkModel sys T + 2 ^ 34)
    (hNTle : fixedRootQueries GoldilocksExt3.starkModel sys T ≤ NS) :
    let prof := Pinned.aiurProfile key
    let N := ByteQueries.pinnedBatchQueries sys.fri.numQueries prof.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel sys T
    let SQ := prof.bounds.shards * shardQueriesPinnedSponge sys prof.bounds.toBounds 32
    prof.bounds.shards ≤ 2 ^ 16 ∧
    NS + (NT + N) ≤ 2 ^ 48 ∧
    SQ ≤ 2 * (NS + (NT + N)) := by
  have hS := fe_aiurProfile_shards_le key
  have hNT := fixedRootQueries_le_of_fixedTraceOk hT
  have hq := numQueries_lt_of_toPinnedSystem (fe_wireOk_of_pinnedKeyOk hkey) hsys
  have h48 := setup_pinned_queries_le_pow48 hNT (le_refl (2 ^ 34)) hS hq
  have hSQ0 := pinnedSQ_le_two_mul_16 sys (Pinned.aiurProfile key).bounds
    (fixedRootQueries GoldilocksExt3.starkModel sys T) hS
  refine ⟨hS, by omega, by omega⟩

/-- **Shared-Byte-ROM Two-Key Experiment (Frontend `verifyElabIxonLitePure` + Compiled `IxVM`):**
Generates both fixed-trace Merkle commitments `(rF, rV)` via `pairSetup`, feeds the two pinned keys
`encodeKey (keyWith keyF rF)` and `encodeKey (keyWith keyV rV)` to a single stateful byte-ROM
adversary `adv`, then verifies both `outF a` (Frontend) and `outV a` (IxVM) against the shared
byte-ROM oracle log `l`. Outcome: `(((rF, rV), (a, bF)), bV)`. -/
noncomputable def twoKeyBatchExperiment {A : Type}
    (verifyMF verifyMV : Digest × Cryptix.CertiFRI.P3.Wire.PinnedBatch → OracleComp ByteAns Bool)
    (keyF keyV : Key) (sysF sysV : System Goldilocks Digest)
    (TF TV : FixedTrace Goldilocks)
    (adv : ByteArray × ByteArray → OracleComp ByteAns A)
    (outF outV : A → ByteArray × ByteArray × ByteArray) :
    OracleComp ByteAns (((Digest × Digest) × (A × Bool)) × Bool) :=
  byteExperiment verifyMV
    (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup
      (Cryptix.CertiFRI.P3.SetupKeyed.pairSetup (keygenRoot sysF TF) (keygenRoot sysV TV)) fun kd =>
      (adv (encodeKey (keyWith keyF kd.1), encodeKey (keyWith keyV kd.2))).bind fun a =>
        (verifyMF (kd.1, pinnedBatchOf (outF a).2.2)).bind fun bF => .pure (a, bF))
    fun p => (p.1.2, pinnedBatchOf (outV p.2.1).2.2)

/-- **End-to-End Frontend (`verifyElabIxonLitePure`) + Compiled `IxVM` 123-Bit Two-Key Soundness
(Parametric `rowCapF`, `rowCapV`, Zero `hDepth`, Unified 16-Field `--params-entry` ABI, Concrete `VSet.{u}`):**

In a single shared byte-ROM experiment (`twoKeyBatchExperiment`) over both pinned verifying keys:
- `cF` certifies `verifyElabIxonLitePure` (`rowCapF`),
- `cV` certifies `IxCCAiur.IxVM.verify` (`rowCapV`),
and for every adversary with query bound `Q` and transcript load `W` (at cap `max S_F S_V + 1`),
the probability that BOTH proofs are accepted under `AcceptedBatchInWithCap` while their claims
`(dF, dV)` fail `FrontendIxVMComposedConclusion hΩ dF dV` (which yields the elaborated `IxonLiteEnv`,
concrete `VSet.{u}` `Model` + `Consistent env`, `IxVMNoFalseRunCollision` /
`IxVMNoFalseCheckEnvRunCollision`, and under witness-local `Blake3BindingOn tbl`, exact `IxonLite`
constant byte agreement and `no-False`) is bounded by:
1. the exact simultaneous tight sum `min 1 (simBound_F ...) + min 1 (simBound_V ...)`,
2. `work2 / 2^123`,
3. `≤ 1 / 2^63` for `work2 ≤ 2^60`, and `≤ 1 / 2^43` for `work2 ≤ 2^80`. -/
theorem compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    {frontF : IxCC.AiurBackend.Driver.Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    {frontV : IxCC.AiurBackend.Driver.Front} {idxV : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxV (fun d => (List.ofFn d).map .field))
    {ptrSlopeV ptrSlackV : Nat}
    (hbudV : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlopeV ptrSlackV)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf cV.linked.prepared.environment.source cV.publicEntry groupsV = .ok ⟨idV, certV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hbaseV : Pinned.keyedBaseOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields16B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuelV :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV cV.minFuel
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlopeV ptrSlackV
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV rowCapV)
        0 = true)
    (hblV : keyV.params.logBlowup = 2) (hqnV : 128 ≤ keyV.params.numQueries)
    (hqpowV : keyV.params.queryPowBits = 20)
    (s₀ : Digest) :
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    let profF := Pinned.aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    let SQF := profF.bounds.shards * shardQueriesPinnedSponge sysF profF.bounds.toBounds 32
    let profV := Pinned.aiurProfile keyV
    let NV := ByteQueries.pinnedBatchQueries sysV.fri.numQueries profV.bounds.shards
    let NTV := fixedRootQueries GoldilocksExt3.starkModel sysV TV
    let SQV := profV.bounds.shards * shardQueriesPinnedSponge sysV profV.bounds.toBounds 32
    ∃ verifyMF verifyMV,
      ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF ∧
      ComputesByteVerifier (fixedCheckOf profV keyV sysV TV) (NTV + NV) verifyMV ∧
      ∀ (A : Type) (adv : ByteArray × ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vks, (adv vks).QueryBound Q) →
        (∀ vks, (adv vks).QueryCost
          (transcriptLoad .v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) W) →
        ∀ outF outV : A → ByteArray × ByteArray × ByteArray,
          let NS := NTF + NTV
          let work2 : ℝ := (((NS + (Q + (NTF + NF))) + (NTV + NV) +
            (W + (NTF + NF) * (profV.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
              AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
              ∃ dF dV : Digest16,
                ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
                ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
                ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV) []
          p ≤
            min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
              (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) +
            min 1 (simBound NTV SQV ((NS + (Q + (NTF + NF))) + (NTV + NV))
              (NS * (profV.bounds.shards + 1) + (W + (NTF + NF) * (profV.bounds.shards + 1)) +
                (NTV + NV) * (profV.bounds.shards + 1))) ∧
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  intro TF TV
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hfactsF, hclaimLenF, himpF⟩ := frontend_pin_facts_of_checks hsysF hdecF hfixedF hpinF
  obtain ⟨hfactsV, hclaimLenV, himpV⟩ := frontend_pin_facts_of_checks hsysV hdecV hfixedV hpinV
  rw [callableIndexFast_eq] at hrootF hrootV
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    frontend_programLink_of_cert_exact hbF hexF hkF hsysF (rootFactsFields16_of_checks hrootF)
  obtain ⟨hcommitV, LV, hLresV, hLcertV⟩ :=
    frontend_programLink_of_cert_exact hbV hexV hkV hsysV (rootFactsFields16_of_checks hrootV)
  have hProgF := compiledCert_sigma_cast
    (P := fun c => VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) c)
    hLcertF (verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF certF hbudF hDepthCapF hHfuelF)
  have hProgV := compiledCert_sigma_cast
    (P := fun c => VerifiedIxVMProgramBoundedArgsWithCap rowCapV
      cV.linked.prepared.environment.source cV.publicEntry (fun d => (List.ofFn d).map .field) c)
    hLcertV (IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      cV certV hbudV hDepthCapV hHfuelV)
  obtain ⟨hdecKF, hsysTF, hfixedOkF, verifyMF, hvF, hsimF⟩ :=
    sim_plain_field_base_tight_of_pinned_checks hkeyF hbaseF hplainF hfixedF hsysF
      hTF hcommitF hblF hqnF hqpowF s₀
  obtain ⟨hdecKV, hsysTV, hfixedOkV, verifyMV, hvV, hsimV⟩ :=
    sim_plain_field_base_tight_of_pinned_checks hkeyV hbaseV hplainV hfixedV hsysV
      hTV hcommitV hblV hqnV hqpowV s₀
  refine ⟨hfactsF, hclaimLenF, himpF, hfactsV, hclaimLenV, himpV, verifyMF, verifyMV, hvF, hvV, ?_⟩
  intro A adv Q W hQ hW outF outV
  set profF := Pinned.aiurProfile keyF
  set profV := Pinned.aiurProfile keyV
  set NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  set NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  set SQF := profF.bounds.shards * shardQueriesPinnedSponge sysF profF.bounds.toBounds 32
  set NV := ByteQueries.pinnedBatchQueries sysV.fri.numQueries profV.bounds.shards
  set NTV := fixedRootQueries GoldilocksExt3.starkModel sysV TV
  set SQV := profV.bounds.shards * shardQueriesPinnedSponge sysV profV.bounds.toBounds 32
  set NS := NTF + NTV
  let setup := Cryptix.CertiFRI.P3.SetupKeyed.pairSetup (keygenRoot sysF TF) (keygenRoot sysV TV)
  have hSetupQ : setup.QueryBound NS :=
    Cryptix.CertiFRI.P3.SetupKeyed.queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch sysF TF) (queryBound_keygenRootComp .v6Batch sysV TV)
  set exp := twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV
  let EF : (((Digest × Digest) × A × Bool) × Bool) → Cryptix.CertiFRI.Oracle.Log ByteAns → Prop :=
    fun out l => AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
      ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
        ¬ CompiledElabIxonLiteConclusion dF
  let EV : (((Digest × Digest) × A × Bool) × Bool) → Cryptix.CertiFRI.Oracle.Log ByteAns → Prop :=
    fun out l => AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
      ∃ dV : Digest16, ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
        ¬ @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV
  have hSplit :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
          AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
          ∃ dF dV : Digest16,
            ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
            ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
            ¬ FrontendIxVMComposedConclusion hΩ dF dV) exp [] ≤
        prob EF exp [] + prob EV exp [] := by
    refine prob_le_add_of_outcome fun out l _ ⟨hAccF, hAccV, dF, dV, hClmF, hClmV, hNot⟩ => ?_
    by_cases hConclF : CompiledElabIxonLiteConclusion dF
    · exact Or.inr ⟨hAccV, dV, hClmV, fun hConclV =>
        hNot (frontendIxVMComposedConclusion_of_conclusions hΩ hConclF hConclV)⟩
    · exact Or.inl ⟨hAccF, dF, hClmF, hConclF⟩
  have hPF_le : prob EF exp [] ≤
      min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
        (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) := by
    have hPre : prob EF exp [] ≤
        prob (fun r l =>
            AcceptedBatchInWithCap rowCapF keyF l r.1.1.1 (outF r.1.2) ∧
            ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF r.1.2).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF)
          (byteExperiment verifyMF
            (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup setup fun kd =>
              adv (encodeKey (keyWith keyF kd.1), encodeKey (keyWith keyV kd.2)))
            fun p => (p.1.1, pinnedBatchOf (outF p.2).2.2)) [] := by
      have hExpEq : exp =
          (byteExperiment verifyMF
            (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup setup fun kd =>
              adv (encodeKey (keyWith keyF kd.1), encodeKey (keyWith keyV kd.2)))
            fun p => (p.1.1, pinnedBatchOf (outF p.2).2.2)).bind fun r =>
            (verifyMV (r.1.1.2, pinnedBatchOf (outV r.1.2).2.2)).bind fun bV =>
              .pure ((r.1.1, (r.1.2, r.2)), bV) := by
        simp only [exp, twoKeyBatchExperiment, byteExperiment, Cryptix.CertiFRI.P3.SetupKeyed.afterSetup,
          setup, OracleComp.bind_assoc, OracleComp.pure_bind]
      rw [hExpEq]
      refine prob_bind_le_prob fun r lMid outFinal lFinal _ hTail ⟨hAccF, dF, hClmF, hNotF⟩ => ?_
      obtain ⟨bV, l1, hvTail, hpure⟩ := Cryptix.CertiFRI.Oracle.OracleComp.outcome_bind.mp hTail
      obtain ⟨rfl, rfl⟩ := hpure
      exact ⟨acceptedBatchInWithCap_of_prefix hvTail.prefix hAccF, dF, hClmF, hNotF⟩
    refine hPre.trans (prob_afterSetup_byteExperiment_simBound hsysF hcommitF hdecKF hsysTF
      hfixedOkF hvF hsimF hSetupQ (genRoots_pairSetup_fst sysF TF sysV TV) (fun _ => hQ _)
      (fun _ => (hW _).of_le (transcriptLoad_v6Batch_mono (Nat.succ_le_succ (Nat.le_max_left _ _))))
      outF fun _ _ _ hS ⟨hm, hrw, hh, ht, hl⟩ hcl =>
        frontendConcl_of_fieldPlainBase_bounded_withCap
          (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabIxonLitePure_sound hv⟩)
          LF hProgF (hLresF.trans (rootFactsFields16_of_checks_result hrootF))
          hS hm hrw hh ht hl hcl)
  have hPV_le : prob EV exp [] ≤
      min 1 (simBound NTV SQV ((NS + (Q + (NTF + NF))) + (NTV + NV))
        (NS * (profV.bounds.shards + 1) + (W + (NTF + NF) * (profV.bounds.shards + 1)) +
          (NTV + NV) * (profV.bounds.shards + 1))) := by
    let advV : Digest × Digest → OracleComp ByteAns (A × Bool) := fun kd =>
      (adv (encodeKey (keyWith keyF kd.1), encodeKey (keyWith keyV kd.2))).bind fun a =>
        (verifyMF (kd.1, pinnedBatchOf (outF a).2.2)).bind fun bF => .pure (a, bF)
    have hQV : ∀ kd, (advV kd).QueryBound (Q + (NTF + NF)) := fun kd =>
      (hQ _).bind fun _ =>
        ((hvF.queryBound _).bind fun _ => Cryptix.CertiFRI.Oracle.OracleComp.queryBound_pure _ 0).mono (by omega)
    have hWV : ∀ kd,
        (advV kd).QueryCost (transcriptLoad .v6Batch (profV.bounds.shards + 1))
          (W + (NTF + NF) * (profV.bounds.shards + 1)) := fun kd =>
      ((hW _).of_le (transcriptLoad_v6Batch_mono (Nat.succ_le_succ (Nat.le_max_right _ _)))).bind
        fun _ => (((hvF.queryBound _).queryCost (transcriptLoad_le .v6Batch (profV.bounds.shards + 1))).bind
          fun _ => Cryptix.CertiFRI.Oracle.OracleComp.queryCost_pure _ 0).mono (by omega)
    exact prob_afterSetup_byteExperiment_simBound hsysV hcommitV hdecKV hsysTV hfixedOkV
      hvV hsimV hSetupQ (Cryptix.CertiFRI.P3.SetupKeyed.genRoots_pairSetup (keygenRoot sysF TF))
      hQV hWV (fun p => outV p.1) fun _ _ _ hS ⟨hm, hrw, hh, ht, hl⟩ hcl =>
        @compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap.{u + 1}
          Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) rowCapV
          _ _ _ _ _ _ _ LV hProgV (hLresV.trans (rootFactsFields16_of_checks_result hrootV))
          _ _ _ hS hm hrw hh ht hl hcl
  have hSum := hSplit.trans (add_le_add hPF_le hPV_le)
  have hNTF : NTF ≤ 2 ^ 34 := fixedRootQueries_le_of_fixedTraceOk hTF
  have hNTV : NTV ≤ 2 ^ 34 := fixedRootQueries_le_of_fixedTraceOk hTV
  obtain ⟨hSF, hBF, hSQF⟩ :=
    setup_query_and_sq_bounds (T := TF) (NS := NS) hsysF hkeyF hTF (by omega) (by omega)
  obtain ⟨hSV, hBV, hSQV⟩ :=
    setup_query_and_sq_bounds (T := TV) (NS := NS) hsysV hkeyV hTV (by omega) (by omega)
  have hBitsF :
      min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
        (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) ≤
      (((NS + (Q + (NTF + NF))) + (NTV + NV) +
        (W + (NTF + NF) * (profV.bounds.shards + 1)) : ℕ) : ℝ) / 2 ^ 124 :=
    (simBound_setup_bits_124 profF.bounds.shards NTF SQF NS (NTF + NF) Q W
      hSF hBF (by omega) hSQF).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity))
  have hBitsV := simBound_setup_bits_124 profV.bounds.shards NTV SQV NS (NTV + NV)
    (Q + (NTF + NF)) (W + (NTF + NF) * (profV.bounds.shards + 1))
    hSV hBV (by omega) hSQV
  have hBits123 := hSum.trans (add_div_two_pow_124_le_123 hBitsF hBitsV)
  exact ⟨hSum, hBits123,
    fe_budget_of_bits (k := 60) (lam := 123) (by omega) hBits123,
    fe_budget_of_bits (k := 80) (lam := 123) (by omega) hBits123⟩

/-- **End-to-End Frontend (`verifyElabIxonLitePure`) + Compiled `IxVM` 123-Bit Two-Key Soundness
(`rowCapF = rowCapV = 2^39`, Canonical `AcceptedBatchIn`):**
Specialization of `compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap` at `MAX_BATCH_ROWS = 2^39`. -/
theorem compiled_frontend_ixon_lite_ixvm_e2e_bits_123
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {frontF : IxCC.AiurBackend.Driver.Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B certF
      (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF (2 ^ 39))
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    {frontV : IxCC.AiurBackend.Driver.Front} {idxV : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxV (fun d => (List.ofFn d).map .field))
    {ptrSlopeV ptrSlackV : Nat}
    (hbudV : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlopeV ptrSlackV)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOf cV.linked.prepared.environment.source cV.publicEntry groupsV = .ok ⟨idV, certV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hbaseV : Pinned.keyedBaseOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields16B certV
      (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)
    (hDepthCapV :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuelV :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cV.minFuel
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlopeV ptrSlackV
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums ptrSlopeV (2 ^ 39))
        0 = true)
    (hblV : keyV.params.logBlowup = 2) (hqnV : 128 ≤ keyV.params.numQueries)
    (hqpowV : keyV.params.queryPowBits = 20)
    (s₀ : Digest) :
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    let profF := Pinned.aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    let SQF := profF.bounds.shards * shardQueriesPinnedSponge sysF profF.bounds.toBounds 32
    let profV := Pinned.aiurProfile keyV
    let NV := ByteQueries.pinnedBatchQueries sysV.fri.numQueries profV.bounds.shards
    let NTV := fixedRootQueries GoldilocksExt3.starkModel sysV TV
    let SQV := profV.bounds.shards * shardQueriesPinnedSponge sysV profV.bounds.toBounds 32
    ∃ verifyMF verifyMV,
      ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF ∧
      ComputesByteVerifier (fixedCheckOf profV keyV sysV TV) (NTV + NV) verifyMV ∧
      ∀ (A : Type) (adv : ByteArray × ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vks, (adv vks).QueryBound Q) →
        (∀ vks, (adv vks).QueryCost
          (transcriptLoad .v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) W) →
        ∀ outF outV : A → ByteArray × ByteArray × ByteArray,
          let NS := NTF + NTV
          let work2 : ℝ := (((NS + (Q + (NTF + NF))) + (NTV + NV) +
            (W + (NTF + NF) * (profV.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchIn keyF l out.1.1.1 (outF out.1.2.1) ∧
              AcceptedBatchIn keyV l out.1.1.2 (outV out.1.2.1) ∧
              ∃ dF dV : Digest16,
                ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
                ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
                ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV) []
          p ≤
            min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
              (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) +
            min 1 (simBound NTV SQV ((NS + (Q + (NTF + NF))) + (NTV + NV))
              (NS * (profV.bounds.shards + 1) + (W + (NTF + NF) * (profV.bounds.shards + 1)) +
                (NTV + NV) * (profV.bounds.shards + 1))) ∧
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  have hmax : (2 ^ 39 : Nat) = Ix.Cert.MultiStark.MAX_BATCH_ROWS := by decide
  simpa only [hmax, acceptedBatchInWithCap_max] using
    compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap (rowCapF := 2 ^ 39) (rowCapV := 2 ^ 39)
      hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
      hDepthCapF hHfuelF hblF hqnF hqpowF
      cV hbudV hbV hexV hkV hsysV hdecV hkeyV hbaseV hplainV hfixedV hrootV hpinV hTV
      hDepthCapV hHfuelV hblV hqnV hqpowV s₀

/-- **Per-Chip End-to-End Frontend (`verifyElabIxonLitePure`) + Compiled `IxVM` 123-Bit Two-Key
Soundness (Parametric `rowCapF`, `rowCapV`, Zero `hDepth`, Unified 16-Field `--params-entry` ABI,
`buildExportedOfPerChip`, Concrete `VSet.{u}`):**
Per-chip degree-budget companion to `compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap`. -/
theorem compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    {frontF : IxCC.AiurBackend.Driver.Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)} {pCfgF : PerChipConfig}
    {idF : String → Except String Nat}
    {pcF : CompiledCertOfPerChip cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOfPerChip cF.linked.prepared.environment.source cF.publicEntry groupsF pCfgF =
      .ok ⟨idF, pcF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertPerChip pcF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B pcF.cert
      (callableIndexFast (certBytecodeOf pcF.cert exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPinPerChip pcF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf pcF.cert exF)).fixedTables) = true)
    (hDepthCapF :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF
        pcF.cert.compiled.inlined.program.functions.length
        pcF.cert.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel
        pcF.cert.compiled.inlined.program.functions.length
        pcF.cert.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound pcF.cert.compiled.system pcF.cert.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    {frontV : IxCC.AiurBackend.Driver.Front} {idxV : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxV (fun d => (List.ofFn d).map .field))
    {ptrSlopeV ptrSlackV : Nat}
    (hbudV : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlopeV ptrSlackV)
    {groupsV : List (String × List String)} {pCfgV : PerChipConfig}
    {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOfPerChip cV.linked.prepared.environment.source cV.publicEntry groupsV pCfgV =
      .ok ⟨idV, pcV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertPerChip pcV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hbaseV : Pinned.keyedBaseOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields16B pcV.cert
      (callableIndexFast (certBytecodeOf pcV.cert exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables) = true)
    (hDepthCapV :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuelV :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV cV.minFuel
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlopeV ptrSlackV
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums ptrSlopeV rowCapV)
        0 = true)
    (hblV : keyV.params.logBlowup = 2) (hqnV : 128 ≤ keyV.params.numQueries)
    (hqpowV : keyV.params.queryPowBits = 20)
    (s₀ : Digest) :
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf pcF.cert exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    let profF := Pinned.aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    let SQF := profF.bounds.shards * shardQueriesPinnedSponge sysF profF.bounds.toBounds 32
    let profV := Pinned.aiurProfile keyV
    let NV := ByteQueries.pinnedBatchQueries sysV.fri.numQueries profV.bounds.shards
    let NTV := fixedRootQueries GoldilocksExt3.starkModel sysV TV
    let SQV := profV.bounds.shards * shardQueriesPinnedSponge sysV profV.bounds.toBounds 32
    ∃ verifyMF verifyMV,
      ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF ∧
      ComputesByteVerifier (fixedCheckOf profV keyV sysV TV) (NTV + NV) verifyMV ∧
      ∀ (A : Type) (adv : ByteArray × ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vks, (adv vks).QueryBound Q) →
        (∀ vks, (adv vks).QueryCost
          (transcriptLoad .v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) W) →
        ∀ outF outV : A → ByteArray × ByteArray × ByteArray,
          let NS := NTF + NTV
          let work2 : ℝ := (((NS + (Q + (NTF + NF))) + (NTV + NV) +
            (W + (NTF + NF) * (profV.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
              AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
              ∃ dF dV : Digest16,
                ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
                ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
                ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV) []
          p ≤
            min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
              (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) +
            min 1 (simBound NTV SQV ((NS + (Q + (NTF + NF))) + (NTV + NV))
              (NS * (profV.bounds.shards + 1) + (W + (NTF + NF) * (profV.bounds.shards + 1)) +
                (NTV + NV) * (profV.bounds.shards + 1))) ∧
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  intro TF TV
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  rw [callableIndexFast_eq] at hrootF hrootV
  obtain ⟨hfactsF, hclaimLenF, himpF⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsysF hdecF hfixedF hpinF
  obtain ⟨hcommitF, LF, hLresF, hLcertF⟩ :=
    programLink_formalKey_exact_perChip hbF hexF hkF hsysF
      (rootFactsFields16_of_checks hrootF)
  obtain ⟨hfactsV, hclaimLenV, himpV⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsysV hdecV hfixedV hpinV
  obtain ⟨hcommitV, LV, hLresV, hLcertV⟩ :=
    programLink_formalKey_exact_perChip hbV hexV hkV hsysV
      (rootFactsFields16_of_checks hrootV)
  have hProgF := compiledCert_sigma_cast
    (P := fun c => VerifiedFrontendProgramBoundedArgsWithCap rowCapF verifyElabIxonLitePure
      cF.linked.prepared.environment.source cF.publicEntry (fun d => (List.ofFn d).map .field) c)
    hLcertF (verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow cF pcF.cert hbudF hDepthCapF hHfuelF)
  have hProgV := compiledCert_sigma_cast
    (P := fun c => VerifiedIxVMProgramBoundedArgsWithCap rowCapV
      cV.linked.prepared.environment.source cV.publicEntry (fun d => (List.ofFn d).map .field) c)
    hLcertV (IxCCAiur.IxVM.CompiledEndToEnd.verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelow
      cV pcV.cert hbudV hDepthCapV hHfuelV)
  obtain ⟨hdecKF, hsysTF, hfixedOkF, verifyMF, hvF, hsimF⟩ :=
    sim_plain_field_base_tight_of_pinned_checks hkeyF hbaseF hplainF hfixedF hsysF
      hTF hcommitF hblF hqnF hqpowF s₀
  obtain ⟨hdecKV, hsysTV, hfixedOkV, verifyMV, hvV, hsimV⟩ :=
    sim_plain_field_base_tight_of_pinned_checks hkeyV hbaseV hplainV hfixedV hsysV
      hTV hcommitV hblV hqnV hqpowV s₀
  refine ⟨hfactsF, hclaimLenF, himpF, hfactsV, hclaimLenV, himpV, verifyMF, verifyMV, hvF, hvV, ?_⟩
  intro A adv Q W hQ hW outF outV
  set profF := Pinned.aiurProfile keyF
  set profV := Pinned.aiurProfile keyV
  set NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  set NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  set SQF := profF.bounds.shards * shardQueriesPinnedSponge sysF profF.bounds.toBounds 32
  set NV := ByteQueries.pinnedBatchQueries sysV.fri.numQueries profV.bounds.shards
  set NTV := fixedRootQueries GoldilocksExt3.starkModel sysV TV
  set SQV := profV.bounds.shards * shardQueriesPinnedSponge sysV profV.bounds.toBounds 32
  set NS := NTF + NTV
  let setup := Cryptix.CertiFRI.P3.SetupKeyed.pairSetup (keygenRoot sysF TF) (keygenRoot sysV TV)
  have hSetupQ : setup.QueryBound NS :=
    Cryptix.CertiFRI.P3.SetupKeyed.queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch sysF TF) (queryBound_keygenRootComp .v6Batch sysV TV)
  set exp := twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV
  let EF : (((Digest × Digest) × A × Bool) × Bool) → Cryptix.CertiFRI.Oracle.Log ByteAns → Prop :=
    fun out l => AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
      ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
        ¬ CompiledElabIxonLiteConclusion dF
  let EV : (((Digest × Digest) × A × Bool) × Bool) → Cryptix.CertiFRI.Oracle.Log ByteAns → Prop :=
    fun out l => AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
      ∃ dV : Digest16, ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
        ¬ @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV
  have hSplit :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
          AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
          ∃ dF dV : Digest16,
            ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
            ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
            ¬ FrontendIxVMComposedConclusion hΩ dF dV) exp [] ≤
        prob EF exp [] + prob EV exp [] := by
    refine prob_le_add_of_outcome fun out l _ ⟨hAccF, hAccV, dF, dV, hClmF, hClmV, hNot⟩ => ?_
    by_cases hConclF : CompiledElabIxonLiteConclusion dF
    · exact Or.inr ⟨hAccV, dV, hClmV, fun hConclV =>
        hNot (frontendIxVMComposedConclusion_of_conclusions hΩ hConclF hConclV)⟩
    · exact Or.inl ⟨hAccF, dF, hClmF, hConclF⟩
  have hPF_le : prob EF exp [] ≤
      min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
        (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) := by
    have hPre : prob EF exp [] ≤
        prob (fun r l =>
            AcceptedBatchInWithCap rowCapF keyF l r.1.1.1 (outF r.1.2) ∧
            ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF r.1.2).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF)
          (byteExperiment verifyMF
            (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup setup fun kd =>
              adv (encodeKey (keyWith keyF kd.1), encodeKey (keyWith keyV kd.2)))
            fun p => (p.1.1, pinnedBatchOf (outF p.2).2.2)) [] := by
      have hExpEq : exp =
          (byteExperiment verifyMF
            (Cryptix.CertiFRI.P3.SetupKeyed.afterSetup setup fun kd =>
              adv (encodeKey (keyWith keyF kd.1), encodeKey (keyWith keyV kd.2)))
            fun p => (p.1.1, pinnedBatchOf (outF p.2).2.2)).bind fun r =>
            (verifyMV (r.1.1.2, pinnedBatchOf (outV r.1.2).2.2)).bind fun bV =>
              .pure ((r.1.1, (r.1.2, r.2)), bV) := by
        simp only [exp, twoKeyBatchExperiment, byteExperiment, Cryptix.CertiFRI.P3.SetupKeyed.afterSetup,
          setup, OracleComp.bind_assoc, OracleComp.pure_bind]
      rw [hExpEq]
      refine prob_bind_le_prob fun r lMid outFinal lFinal _ hTail ⟨hAccF, dF, hClmF, hNotF⟩ => ?_
      obtain ⟨bV, l1, hvTail, hpure⟩ := Cryptix.CertiFRI.Oracle.OracleComp.outcome_bind.mp hTail
      obtain ⟨rfl, rfl⟩ := hpure
      exact ⟨acceptedBatchInWithCap_of_prefix hvTail.prefix hAccF, dF, hClmF, hNotF⟩
    refine hPre.trans (prob_afterSetup_byteExperiment_simBound hsysF hcommitF hdecKF hsysTF
      hfixedOkF hvF hsimF hSetupQ (genRoots_pairSetup_fst sysF TF sysV TV) (fun _ => hQ _)
      (fun _ => (hW _).of_le (transcriptLoad_v6Batch_mono (Nat.succ_le_succ (Nat.le_max_left _ _))))
      outF fun _ _ _ hS ⟨hm, hrw, hh, ht, hl⟩ hcl =>
        frontendConcl_of_fieldPlainBase_bounded_withCap
          (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabIxonLitePure_sound hv⟩)
          LF hProgF (hLresF.trans (rootFactsFields16_of_checks_result hrootF))
          hS hm hrw hh ht hl hcl)
  have hPV_le : prob EV exp [] ≤
      min 1 (simBound NTV SQV ((NS + (Q + (NTF + NF))) + (NTV + NV))
        (NS * (profV.bounds.shards + 1) + (W + (NTF + NF) * (profV.bounds.shards + 1)) +
          (NTV + NV) * (profV.bounds.shards + 1))) := by
    let advV : Digest × Digest → OracleComp ByteAns (A × Bool) := fun kd =>
      (adv (encodeKey (keyWith keyF kd.1), encodeKey (keyWith keyV kd.2))).bind fun a =>
        (verifyMF (kd.1, pinnedBatchOf (outF a).2.2)).bind fun bF => .pure (a, bF)
    have hQV : ∀ kd, (advV kd).QueryBound (Q + (NTF + NF)) := fun kd =>
      (hQ _).bind fun _ =>
        ((hvF.queryBound _).bind fun _ => Cryptix.CertiFRI.Oracle.OracleComp.queryBound_pure _ 0).mono (by omega)
    have hWV : ∀ kd,
        (advV kd).QueryCost (transcriptLoad .v6Batch (profV.bounds.shards + 1))
          (W + (NTF + NF) * (profV.bounds.shards + 1)) := fun kd =>
      ((hW _).of_le (transcriptLoad_v6Batch_mono (Nat.succ_le_succ (Nat.le_max_right _ _)))).bind
        fun _ => (((hvF.queryBound _).queryCost (transcriptLoad_le .v6Batch (profV.bounds.shards + 1))).bind
          fun _ => Cryptix.CertiFRI.Oracle.OracleComp.queryCost_pure _ 0).mono (by omega)
    exact prob_afterSetup_byteExperiment_simBound hsysV hcommitV hdecKV hsysTV hfixedOkV
      hvV hsimV hSetupQ (Cryptix.CertiFRI.P3.SetupKeyed.genRoots_pairSetup (keygenRoot sysF TF))
      hQV hWV (fun p => outV p.1) fun _ _ _ hS ⟨hm, hrw, hh, ht, hl⟩ hcl =>
        @compiledIxVMConclusion_of_fieldPlainBase_bounded_withCap.{u + 1}
          Ix.Kernel.VSet.{u} (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) rowCapV
          _ _ _ _ _ _ _ LV hProgV (hLresV.trans (rootFactsFields16_of_checks_result hrootV))
          _ _ _ hS hm hrw hh ht hl hcl
  have hSum := hSplit.trans (add_le_add hPF_le hPV_le)
  have hNTF : NTF ≤ 2 ^ 34 := fixedRootQueries_le_of_fixedTraceOk hTF
  have hNTV : NTV ≤ 2 ^ 34 := fixedRootQueries_le_of_fixedTraceOk hTV
  obtain ⟨hSF, hBF, hSQF⟩ :=
    setup_query_and_sq_bounds (T := TF) (NS := NS) hsysF hkeyF hTF (by omega) (by omega)
  obtain ⟨hSV, hBV, hSQV⟩ :=
    setup_query_and_sq_bounds (T := TV) (NS := NS) hsysV hkeyV hTV (by omega) (by omega)
  have hBitsF :
      min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
        (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) ≤
      (((NS + (Q + (NTF + NF))) + (NTV + NV) +
        (W + (NTF + NF) * (profV.bounds.shards + 1)) : ℕ) : ℝ) / 2 ^ 124 :=
    (simBound_setup_bits_124 profF.bounds.shards NTF SQF NS (NTF + NF) Q W
      hSF hBF (by omega) hSQF).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast (by omega)) (by positivity))
  have hBitsV := simBound_setup_bits_124 profV.bounds.shards NTV SQV NS (NTV + NV)
    (Q + (NTF + NF)) (W + (NTF + NF) * (profV.bounds.shards + 1))
    hSV hBV (by omega) hSQV
  have hBits123 := hSum.trans (add_div_two_pow_124_le_123 hBitsF hBitsV)
  exact ⟨hSum, hBits123,
    fe_budget_of_bits (k := 60) (lam := 123) (by omega) hBits123,
    fe_budget_of_bits (k := 80) (lam := 123) (by omega) hBits123⟩

/-- **Per-Chip End-to-End Frontend (`verifyElabIxonLitePure`) + Compiled `IxVM` 123-Bit Two-Key
Soundness (`rowCapF = rowCapV = 2^39`, Canonical `AcceptedBatchIn`, `buildExportedOfPerChip`):**
Specialization of `compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap_perChip` at
`MAX_BATCH_ROWS = 2^39`. -/
theorem compiled_frontend_ixon_lite_ixvm_e2e_bits_123_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {frontF : IxCC.AiurBackend.Driver.Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)} {pCfgF : PerChipConfig}
    {idF : String → Except String Nat}
    {pcF : CompiledCertOfPerChip cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOfPerChip cF.linked.prepared.environment.source cF.publicEntry groupsF pCfgF =
      .ok ⟨idF, pcF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertPerChip pcF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B pcF.cert
      (callableIndexFast (certBytecodeOf pcF.cert exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPinPerChip pcF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf pcF.cert exF)).fixedTables) = true)
    (hDepthCapF :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        pcF.cert.compiled.inlined.program.functions.length
        pcF.cert.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cF.minFuel
        pcF.cert.compiled.inlined.program.functions.length
        pcF.cert.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound pcF.cert.compiled.system pcF.cert.specialized.program.enums ptrSlopeF (2 ^ 39))
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    {frontV : IxCC.AiurBackend.Driver.Front} {idxV : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxV (fun d => (List.ofFn d).map .field))
    {ptrSlopeV ptrSlackV : Nat}
    (hbudV : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlopeV ptrSlackV)
    {groupsV : List (String × List String)} {pCfgV : PerChipConfig}
    {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOfPerChip cV.linked.prepared.environment.source cV.publicEntry groupsV pCfgV =
      .ok ⟨idV, pcV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertPerChip pcV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hbaseV : Pinned.keyedBaseOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields16B pcV.cert
      (callableIndexFast (certBytecodeOf pcV.cert exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables) = true)
    (hDepthCapV :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth (2 ^ 39)
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuelV :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false (2 ^ 39) cV.minFuel
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlopeV ptrSlackV
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums ptrSlopeV (2 ^ 39))
        0 = true)
    (hblV : keyV.params.logBlowup = 2) (hqnV : 128 ≤ keyV.params.numQueries)
    (hqpowV : keyV.params.queryPowBits = 20)
    (s₀ : Digest) :
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf pcF.cert exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    let profF := Pinned.aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    let SQF := profF.bounds.shards * shardQueriesPinnedSponge sysF profF.bounds.toBounds 32
    let profV := Pinned.aiurProfile keyV
    let NV := ByteQueries.pinnedBatchQueries sysV.fri.numQueries profV.bounds.shards
    let NTV := fixedRootQueries GoldilocksExt3.starkModel sysV TV
    let SQV := profV.bounds.shards * shardQueriesPinnedSponge sysV profV.bounds.toBounds 32
    ∃ verifyMF verifyMV,
      ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF ∧
      ComputesByteVerifier (fixedCheckOf profV keyV sysV TV) (NTV + NV) verifyMV ∧
      ∀ (A : Type) (adv : ByteArray × ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vks, (adv vks).QueryBound Q) →
        (∀ vks, (adv vks).QueryCost
          (transcriptLoad .v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) W) →
        ∀ outF outV : A → ByteArray × ByteArray × ByteArray,
          let NS := NTF + NTV
          let work2 : ℝ := (((NS + (Q + (NTF + NF))) + (NTV + NV) +
            (W + (NTF + NF) * (profV.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchIn keyF l out.1.1.1 (outF out.1.2.1) ∧
              AcceptedBatchIn keyV l out.1.1.2 (outV out.1.2.1) ∧
              ∃ dF dV : Digest16,
                ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
                ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
                ¬ FrontendIxVMComposedConclusion hΩ dF dV)
            (twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV) []
          p ≤
            min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
              (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) +
            min 1 (simBound NTV SQV ((NS + (Q + (NTF + NF))) + (NTV + NV))
              (NS * (profV.bounds.shards + 1) + (W + (NTF + NF) * (profV.bounds.shards + 1)) +
                (NTV + NV) * (profV.bounds.shards + 1))) ∧
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  have hmax : (2 ^ 39 : Nat) = Ix.Cert.MultiStark.MAX_BATCH_ROWS := by decide
  simpa only [hmax, acceptedBatchInWithCap_max] using
    compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap_perChip (rowCapF := 2 ^ 39) (rowCapV := 2 ^ 39)
      hΩ cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
      hDepthCapF hHfuelF hblF hqnF hqpowF
      cV hbudV hbV hexV hkV hsysV hdecV hkeyV hbaseV hplainV hfixedV hrootV hpinV hTV
      hDepthCapV hHfuelV hblV hqnV hqpowV s₀

/-- **Fused Depth-Capped Whole-Entry Certified Frontend Certificate (`CertifiedFrontendLinkedBelowFused`):**
extends `CertifiedFrontendLinkedBelow` to certified `InlineFuse` (`entryDepthSlope = 8`,
`entryDepthSlack = 15 * u32D + 22`), `DeadJpStep`, and optional `--const-fold` (`constFoldFlag`),
discharging `hfuel` directly via `CertifiedBuild.checkStaticHfuelParametric true ... u32D constFoldFlag = true`
with ZERO open `hDepth` hypothesis. -/
structure CertifiedFrontendLinkedBelowFused (verFn : PureFrontendFn)
    (front : IxCC.AiurBackend.Driver.Front) (idx : Nat)
    (argsOf : Fields16 → List (SourceValue Fp))
    (u32D : Nat) (constFoldFlag : Bool) where
  linked : IxCC.AiurBackend.Driver.TypedLinked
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
  isDead : CtorKey → Nat → Bool
  origOf : Array FunId
  firChain : FirChain levels.fir P1 P2 P3 PSplit fplan firMinFuel isDead origOf
  deadJpStep : IxCC.AiurBackend.FirPassCompose.DeadJpStep PSplit PBase
  hRetained : fplan.get? root = none
  shape : ShapeCert
  constFoldStep : IxCC.AiurBackend.ConstFoldProof.ConstFoldStep PBase P4 shape constFoldFlag
  hFuelSlack : minFuel + IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFoldFlag ≤ firMinFuel
  sched : CircuitSchedule
  lp : LoweredProgram
  boundFids : List FunId
  wBig : World Fp
  bindSlope : Nat
  bindSlack : Nat
  maxDepth : Nat
  hBigCore : bigCoreProgram (functionsOnly P4) shape linked.bigNatPlan = true
  hLow : BigLoweredWorld (functionsOnly P4) shape sched lp linked.bigNatPlan
    wBig boundFids
  hBound : linked.bigNatPlan.isEmpty = false →
    IxCC.AiurBackend.CodecBytesBoundSound.BigBoundHookBelow (functionsOnly P4) shape
      linked.bigNatPlan wBig boundFids (some (bindSlope, bindSlack)) maxDepth
  hEmpty : linked.bigNatPlan.isEmpty = true → boundFids = []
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
  hEntryTransferN : ∀ (depth : Nat) (d : Fields16) (h' : Heap Fp),
    EvalFnN linked.prepared.environment.source.world depth publicEntry
      (argsOf d) [] (.tuple []) h' →
    ∃ (dBig : Nat) (hBig' : Heap Fp),
      dBig ≤ 8 * depth + (15 * u32D + 22) ∧
      Heap.Extends hBig' h' ∧
      EvalFnN wBig dBig paramsEntry ((List.ofFn d).map .field) [] (.tuple []) hBig'
  hFrontAgree : FrontFrontendAgreement verFn front.cfg front.input.program front.cert
    levels idx srcRoot desc (functionsOnly P4)

/-- **Fused Static `checkStaticHfuelParametric true` Discharge for `CertifiedFrontendLinkedBelowFused`:**
discharges `VerifiedFrontendProgramBoundedArgsWithCap rowCap` directly from
`inlineFuseDepthBound u32D (groupedCallDepth rowCap ...) ≤ c.maxDepth` and
`checkStaticHfuelParametric true rowCap c.firMinFuel ... u32D constFoldFlag = true` with ZERO `hDepth`. -/
theorem verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_fused
    {rowCap u32D : Nat} {constFoldFlag : Bool}
    {verFn : PureFrontendFn} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    {argsOf : Fields16 → List (SourceValue Fp)}
    (c : CertifiedFrontendLinkedBelowFused verFn front idx argsOf u32D constFoldFlag)
    {id : String → Except String Nat}
    (cert : CompiledCertOf c.linked.prepared.environment.source c.publicEntry id)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
          cert.compiled.inlined.program.functions.length
          cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel
        cert.compiled.inlined.program.functions.length
        cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound cert.compiled.system cert.specialized.program.enums ptrSlope rowCap)
        u32D constFoldFlag = true) :
    VerifiedFrontendProgramBoundedArgsWithCap rowCap verFn
      c.linked.prepared.environment.source c.publicEntry argsOf cert := by
  intro d16 rom rows heap _ hromLen hrowsLen hcells hromValid evB
  have evN := EvalFnN.ofEvalFnBounded evB
  obtain ⟨dBig, hBig', hdBig, hExt, evBig⟩ := c.hEntryTransferN _ d16 heap evN
  have hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : SourceValue Fp),
      (bigFast (functionsOnly c.P4) c.shape).isPtrData dId = true →
      BTVR (functionsOnly c.P4) c.shape c.linked.bigNatPlan
        (bigFast (functionsOnly c.P4) c.shape) heap (.base (.data dId)) v w →
      firValCtorDepth v ≤
        IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) :=
    fun _ _ _ hptr hbtvr =>
      IxCC.AiurBackend.BigNatChainBridge.btvr_firValCtorDepth_le_romValDepthBound
        hromValid hcells hptr hbtvr
  have hDepthLe : 8 * Ix.Cert.ProgramBridge.depthCallBound cert rows.length + (15 * u32D + 22) ≤
      c.maxDepth := by
    have hgr := depthCallBound_le_groupedCallDepth cert hrowsLen
    unfold IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound at hDepthCap
    omega
  have hdBigCap : dBig ≤ c.maxDepth := hdBig.trans hDepthLe
  have hFuelFull :=
    inlineFuseClockBoundVal_le_of_checkStaticHfuelParametric_constFold_traceROM cert hHfuel hromLen hrowsLen
  have hFuelBig :
      (c.bindSlope + 1) * dBig +
        Nat.max c.bindSlack
          (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound (cert.compiled.traceROM rom) +
            ptrSlack) ≤
        c.firMinFuel - IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFoldFlag := by
    have hmul : (c.bindSlope + 1) * dBig ≤
        (c.bindSlope + 1) *
          (8 * Ix.Cert.ProgramBridge.depthCallBound cert rows.length + (15 * u32D + 22)) :=
      Nat.mul_le_mul_left (c.bindSlope + 1) hdBig
    omega
  have hSlackSub :
      (c.firMinFuel - IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFoldFlag) +
        IxCC.AiurBackend.ConstFoldProof.constFoldFuelSlack constFoldFlag ≤ c.firMinFuel := by
    omega
  have hexp0 : c.root ∈ c.levels.fir.exports := List.mem_of_getElem? c.hFirExport
  obtain ⟨p, d, _, _, hds, hdLt, hKeys, hHints, hrun0⟩ :=
    paramsEntry_backward_big_bound_constFold_firChain_below c.firChain c.deadJpStep
      c.constFoldStep hSlackSub fieldCompatible64_goldilocks c.hLow c.hBigCore c.hIxIO
      c.hFun c.hSz c.hRetained hexp0 c.desc c.hDesc c.hClean c.hParamsEntry c.hReaders
      hExt hbud c.hBound c.hEmpty hdBigCap hcap evBig hFuelBig
  have hdEq : d = addr64OfFields16 d16 := addr64_eq_of_addr64ToFields hds hdLt
  subst hdEq
  have hv := frontend_eq_one_of_fir_run_one c.hRunFir c.hSrcRoot c.hFirExport c.hFrontAgree
    hKeys hHints hdLt hrun0
  exact ⟨toPureVerifyParams p, byteListOk_toPureVerifyParams_all p, hv⟩

/-- **Zero-`hDepth` `CertifiedFrontendLinkedBelow`-Discharged Single-Run Soundness for ALL 4
Frontend Circuits (`parse`, `elab`, `elab_stx`, `elab_ixon_lite`):**
eliminates open `hDepth` from Sections 1–4 across all four `VerifyParams`-ABI frontend verifiers
using `CertifiedFrontendLinkedBelow` + static `groupedCallDepth` / `checkStaticHfuelParametric`. -/
theorem compiled_frontend_parse_certified_soundness_below_withCap
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelow verifyParsePure front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip c.linked.prepared.environment.source c.publicEntry groups pCfg =
      .ok ⟨id, pc⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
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
        pc.cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        0 = true)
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
                ¬ CompiledParseConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyParsePure_sound hv⟩)
    (verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow c pc.cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- Zero-`hDepth` `CertifiedFrontendLinkedBelow`-discharged single-run soundness for `verifyElabPure`. -/
theorem compiled_frontend_elab_certified_soundness_below_withCap
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelow verifyElabPure front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip c.linked.prepared.environment.source c.publicEntry groups pCfg =
      .ok ⟨id, pc⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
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
        pc.cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        0 = true)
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
                ¬ CompiledElabConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabPure_sound hv⟩)
    (verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow c pc.cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- Zero-`hDepth` `CertifiedFrontendLinkedBelow`-discharged single-run soundness for `verifyElabStxPure`. -/
theorem compiled_frontend_elab_stx_certified_soundness_below_withCap
    {rowCap : Nat} {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelow verifyElabStxPure front idx (fun d => (List.ofFn d).map .field))
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip c.linked.prepared.environment.source c.publicEntry groups pCfg =
      .ok ⟨id, pc⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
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
        pc.cert.compiled.inlined.maxExpandDepth ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCap c.minFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        0 = true)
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
                ¬ CompiledElabStxConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) [] ≤
            min 1 (tightBound prof.bounds.shards NT N SQ Q W) :=
  compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip
    (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabStxPure_sound hv⟩)
    (verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow c pc.cert hbud hDepthCap hHfuel)
    hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀

/-- **Fused Per-Chip 124-Bit `verifyElabIxonLitePure` Soundness (`checkStaticHfuelParametric true`):**
discharges `VerifiedFrontendProgramBoundedArgsWithCap rowCap` under certified `InlineFuse` +
`DeadJpStep` + `--const-fold` via `verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_fused`. -/
theorem compiled_frontend_elab_ixon_lite_certified_bits_124_withCap_fused_perChip
    {rowCap u32D : Nat} {constFoldFlag : Bool}
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelowFused verifyElabIxonLitePure front idx
      (fun d => (List.ofFn d).map .field) u32D constFoldFlag)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {groups : List (String × List String)} {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip c.linked.prepared.environment.source c.publicEntry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip c.linked.prepared.environment.source c.publicEntry groups pCfg =
      .ok ⟨id, pc⟩)
    (hex : c.linked.prepared.environment.source.exportExecution [c.publicEntry] = .ok ex)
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
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap)
        u32D constFoldFlag = true)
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
    ∃ verifyM,
      ComputesByteVerifier (fixedCheckOf prof key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (prof.bounds.shards + 1)) W) →
        ∀ out : A → ByteArray × ByteArray × ByteArray,
          let work : ℝ := (((NT + Q) + (NT + N) + W : ℕ) : ℝ)
          let p := prob (fun r l =>
              AcceptedBatchInWithCap rowCap key l r.1.1 (out r.1.2) ∧
              ∃ d : Digest16, ClaimsFor entryIdx d (out r.1.2).1 ∧
                ¬ CompiledElabIxonLiteConclusion d)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
          p ≤ work / 2 ^ 124 ∧
          (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
          (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44) := by
  obtain ⟨hpinF, hcl, himp, verifyM, hv, hbound⟩ :=
    compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip
      (Concl := CompiledElabIxonLiteConclusion)
      (fun p _ hOk hv => ⟨p, hOk, hv, verifyElabIxonLitePure_sound hv⟩)
      (verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_fused c pc.cert hbud hDepthCap hHfuel)
      hb hex hk hsys hdec hkey hbase hplain hfixed hroot hpin hT hbl hqn hqpow s₀
  refine ⟨hpinF, hcl, himp, verifyM, hv, fun A adv Q W hQ hW out => ?_⟩
  have h124 := (hbound A adv Q W hQ hW out).trans (fe_single_run_tight_le_bits_124 hsys hkey hT Q W)
  exact ⟨h124,
    fe_budget_of_bits (k := 60) (lam := 124) (by omega) h124,
    fe_budget_of_bits (k := 80) (lam := 124) (by omega) h124⟩

/-- **Pure Protocol `v7` + Fused `checkStaticHfuelParametric true` Vectorized Frontend Soundness
(`compiled_frontend_v7_vectorized_fused_soundness`):**
combines the executed Pure Protocol `v7` dual-digest verifying-key gate
(`FrontendLinkGate.checkV7KeyPin vkV7Bytes vkB2m16Hex vk64B2m16Hex = true`, unpacked via
`FrontendLinkGate.checkV7KeyDecodedPin_sound` to discharge `decodeV7Key`, `CDHZ25` FRI bounds
`lb=3, mla=4, lfp=8, 187 ≤ k.sys.fri.numQueries, qpow=28, cpow=0`, `pinningOkV7`,
`admissibleHeightOkV7`, `maxLogDegree = 25`, `!hasForbiddenMemseg`, and BOTH 64-byte `B2M16`
digests `vkB2m16Hex` = `b2m16Pure vkV7Bytes` and `vk64B2m16Hex` = `k.vkDigest64.toBytes`),
`CertifiedFrontendLinkedBelowFused` (`checkStaticHfuelParametric true`), and
`Aiur.MultiStarkBridgeV7` horizontally vectorized Stage-2 soundness (with FRI queries bound
directly to `FrontendLinkGate.v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries`) directly into
any frontend semantic conclusion `Concl d16` (instantiable for `parse`, `elab`, `elab_stx`, and
`elab_ixon_lite`). -/
theorem compiled_frontend_v7_vectorized_fused_soundness
    {rowCap u32D : Nat} {constFoldFlag : Bool}
    {verFn : PureFrontendFn} {Concl : Digest16 → Prop}
    (hSem : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d16 : Digest16),
      let d := addr64OfDigest16 d16
      ParamsByteListOk p → verFn p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7 d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 → Concl d16)
    {front : IxCC.AiurBackend.Driver.Front} {idx : Nat}
    (c : CertifiedFrontendLinkedBelowFused verFn front idx
      (fun d => (List.ofFn d).map .field) u32D constFoldFlag)
    {ptrSlope ptrSlack : Nat}
    (hbud : BigPtrEqClockBudgetRelative (functionsOnly c.P4)
      c.shape c.sched c.linked.bigNatPlan ptrSlope ptrSlack)
    {id : String → Except String Nat}
    (vcert : CompiledVectorizedCertOf c.linked.prepared.environment.source c.publicEntry id)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound u32D
        (IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCap
          vcert.base.compiled.inlined.program.functions.length
          vcert.base.compiled.inlined.maxExpandDepth) ≤ c.maxDepth)
    (hHfuel :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric true rowCap c.firMinFuel
        vcert.base.compiled.inlined.program.functions.length
        vcert.base.compiled.inlined.maxExpandDepth
        c.bindSlope c.bindSlack ptrSlope ptrSlack
        (effectiveRomDepthBound vcert.base.compiled.system vcert.base.specialized.program.enums ptrSlope rowCap)
        u32D constFoldFlag = true)
    {vkV7Bytes : ByteArray} {vkB2m16Hex vk64B2m16Hex : String}
    (hV7KeyPin : IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin vkV7Bytes vkB2m16Hex vk64B2m16Hex = true)
    (hrowCap : rowCap ≤ 2 ^ 39)
    {d16 : Digest16}
    {wires : List (Aiur.WireValue Fp)} {output : Aiur.WireValue Fp}
    (signed : Aiur.Circuit.Erasure.Signed vcert.base.compiled.system ⟨c.publicEntry, wires, output⟩)
    {root : Aiur.Circuit.Message Fp}
    (rooted : Aiur.Optimized.Depth.erase vcert.base.cfg root =
      Aiur.Circuit.Erasure.message vcert.base.compiled.system ⟨c.publicEntry, wires, output⟩)
    (outside : root.channel ∉ vcert.base.cfg.names)
    (arguments : Aiur.DecodesValues vcert.base.specialized.program.enums wires
      (Aiur.entryValues ((List.ofFn d16).map .field)))
    (decoded : output.decode vcert.base.specialized.program.enums = some (.tuple []))
    (callableId : String → Nat) (idOk : ∀ x n, id x = .ok n → n = callableId x)
    (names : (Aiur.Tiling.Grouped.circuitNames vcert.vplan.base).Nodup)
    (fixedMaps : List Aiur.MultiStarkSpec.FixedMapMeta)
    (romWidths : List Nat) (hndRom : romWidths.Nodup)
    (romLayout : Aiur.MultiStarkSpec.RomLayout) (isZk : Bool)
    (ivlsOf : Nat → List (Nat × Nat))
    (hdisj : ∀ w ∈ romWidths, Aiur.MultiStarkBridge.DisjointIntervalsP Aiur.Library.U32.Goldilocks.modulus (ivlsOf w))
    (traces : List (Aiur.MultiStarkBridge.CircuitTrace Fp))
    (hsat : Aiur.MultiStarkBridgeV7.LoweredVectorizedSystemSatisfiedWithPolicy callableId vcert.vplan
      fixedMaps romWidths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout
      isZk (IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries vkV7Bytes) .friAware root
      (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces)
    (hrowsBound : Aiur.MultiStarkBridge.totalWeightedRows callableId vcert.vplan traces ≤ rowCap)
    (hromLen : (Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).entries.length ≤ rowCap)
    (hbudget : Aiur.MultiStarkBridge.systemLookupBudget
      (Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy callableId vcert.vplan fixedMaps
        romWidths 3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk
        (IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries vkV7Bytes) .friAware)
      traces < Aiur.Library.U32.Goldilocks.modulus)
    (hromCnt : List.Forall₂ (fun w tr =>
      (Aiur.MultiStarkBridge.extractRomEntries w romLayout tr).length + 1 < Aiur.Library.U32.Goldilocks.modulus)
      romWidths (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces))
    (hromWidths : ∀ w ∈ romWidths, w < Aiur.Library.U32.Goldilocks.modulus)
    (hmemWidth : ∀ ch ∈ Aiur.Tiling.Grouped.allChips vcert.vplan.base,
      ∀ m ∈ ch.memory, m.value.words.length < Aiur.Library.U32.Goldilocks.modulus)
    (hshaped : Aiur.Tiling.Bridge.Shaped.check (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system)
      (Aiur.Tiling.Grouped.allChips vcert.vplan.base) callableId root Aiur.Library.U32.Goldilocks.modulus = true)
    (hctxEmpty : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
      (Aiur.Circuit.Erasure.rawROM ⟨[]⟩) root = .ok ()) :
    (∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes = some k ∧
      IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries ∧
      IxCC.AiurBackend.FrontendLinkGate.checkV7FriParams k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (IxCC.AiurBackend.FrontendLinkGate.friToV7Params k.sys.fri) = true ∧
      MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      k.sys.fri.logBlowup = 3 ∧
      k.sys.fri.maxLogArity = 4 ∧
      k.sys.fri.logFinalPolyLen = 8 ∧
      187 ≤ k.sys.fri.numQueries ∧
      k.sys.fri.queryPowBits = 28 ∧
      k.sys.fri.commitPowBits = 0 ∧
      k.sys.maxLogDegree = 25 ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some vkB2m16Hex) =
        some (_root_.Address.b2m16Pure vkV7Bytes).hash ∧
      IxCC.AiurBackend.FrontendLinkGate.digest64Of? (some vk64B2m16Hex) =
        some k.vkDigest64.toBytes) ∧
    (Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)).Valid ∧
    Concl d16 := by
  unfold IxCC.AiurBackend.FrontendLinkGate.checkV7KeyPin at hV7KeyPin
  cases hdk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes with
  | none => rw [hdk] at hV7KeyPin; exact nomatch hV7KeyPin
  | some k =>
    rw [hdk] at hV7KeyPin
    obtain ⟨hFri, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
      hPinV7, hAdmH, hNoMemseg, _hMaxDegEq, hMaxDeg25, hFullDig, hVk64Dig⟩ :=
      IxCC.AiurBackend.FrontendLinkGate.checkV7KeyDecodedPin_sound hV7KeyPin
    have hNumQ : IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries vkV7Bytes =
        k.sys.fri.numQueries := by
      simp [IxCC.AiurBackend.FrontendLinkGate.v7KeyNumQueries, hdk]
    rw [hNumQ] at hsat hbudget
    have hProg := verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_fused
      c vcert.base hbud hDepthCap hHfuel
    set rom := Aiur.MultiStarkBridge.extractWidthROM romWidths romLayout
      (Aiur.MultiStarkBridge.vecRomTracesOf callableId vcert.vplan fixedMaps 3 traces)
    have hromValid : rom.Valid :=
      Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_extractWidthROM_valid_segmented_zmod
        Aiur.MultiStarkBridge.goldilocks_sixteen_lt_modulus callableId idOk vcert.vplan vcert.valid
        vcert.base.wellFormedActivation names fixedMaps romWidths hndRom hromWidths
        3 Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk k.sys.fri.numQueries .friAware
        root ivlsOf hdisj traces hsat hromCnt
    have hctx : (Aiur.Optimized.Depth.system vcert.base.cfg vcert.base.prepared.system).checkContext
        (Aiur.Circuit.Erasure.rawROM rom) root = .ok () := by
      obtain ⟨hformed, hpub, _, hwf⟩ := Aiur.Circuit.System.checkContext_iff.mp hctxEmpty
      exact Aiur.Circuit.System.checkContext_iff.mpr
        ⟨hformed, hpub, Aiur.Circuit.Erasure.rawROM_valid hromValid, hwf⟩
    obtain ⟨vrows, hwtLe, hchecked⟩ :=
      Aiur.MultiStarkBridgeV7.lowerVectorizedFullSystemWithPolicy_satisfied_implies_checkMemo
        callableId idOk vcert.vplan vcert.valid vcert.base.wellFormedActivation names fixedMaps romWidths
        3 true Aiur.MultiStarkSpec.goldilocksV7ExtDegree romLayout isZk k.sys.fri.numQueries .friAware
        root (Aiur.MultiStarkBridge.memsegPreambleLedger romWidths ivlsOf) traces hsat
        Aiur.MultiStarkBridge.goldilocks_smallCast_modulus
        Aiur.MultiStarkBridge.goldilocks_sixteen_lt_modulus hbudget hromWidths hmemWidth hshaped hctx
    obtain ⟨rows, value, heap, hrowsLen, _, hevalB, hrep, hcells, hromDecValid⟩ :=
      evalFnBoundedCells_of_vectorizedCheckMemo vcert hromValid signed rooted outside
        (hwtLe.trans hrowsBound) hrowCap hchecked arguments decoded
    cases hrep
    rename_i hnil
    cases hnil
    obtain ⟨p, hOkP, hv⟩ := hProg d16 rom rows heap hromValid hromLen hrowsLen hcells hromDecValid hevalB
    exact ⟨⟨k, rfl, hNumQ, hFri, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
        hMaxDeg25, hPinV7, hAdmH, hNoMemseg, hFullDig, hVk64Dig⟩,
      hromValid, hSem p d16 hOkP hv⟩

/-- **IX-19 Content-Fidelity Composed Frontend + `IxVM` Conclusion (`FrontendIxVMComposedFidelityConclusion`):**
extends `FrontendIxVMComposedConclusion hΩ dF dV` with `IxVMCompiledSelfContainedFidelityVSet hΩ dV`
(establishing `OwnedPublicFidelity` and all-declaration `no-False` across mutual defs & uniform
inductive blocks on the kernel proof `dV`). -/
def FrontendIxVMComposedFidelityConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (dF dV : Digest16) : Prop :=
  FrontendIxVMComposedConclusion hΩ dF dV ∧
  IxVMCompiledSelfContainedFidelityVSet hΩ dV

theorem frontendIxVMComposedFidelityConclusion_of_conclusions
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {dF dV : Digest16}
    (hF : CompiledElabIxonLiteConclusion dF)
    (hV : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dV) :
    FrontendIxVMComposedFidelityConclusion hΩ dF dV :=
  ⟨frontendIxVMComposedConclusion_of_conclusions hΩ hF hV,
   ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion hΩ hV⟩

/-- **Per-Chip End-to-End Frontend (`verifyElabIxonLitePure`) + Compiled `IxVM` 123-Bit Two-Key
Soundness with IX-19 Content Fidelity (`FrontendIxVMComposedFidelityConclusion`):**
upgrades `compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap_perChip` to include
`IxVMCompiledSelfContainedFidelityVSet hΩ dV` (`OwnedPublicFidelity`, mutual defs & inductive
blocks fidelity, and all-declaration `no-False`). -/
theorem compiled_frontend_ixon_lite_ixvm_e2e_fidelity_VSet_bits_123_withCap_perChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat}
    {frontF : IxCC.AiurBackend.Driver.Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)} {pCfgF : PerChipConfig}
    {idF : String → Except String Nat}
    {pcF : CompiledCertOfPerChip cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
    (hbF : buildExportedOfPerChip cF.linked.prepared.environment.source cF.publicEntry groupsF pCfgF =
      .ok ⟨idF, pcF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertPerChip pcF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields16B pcF.cert
      (callableIndexFast (certBytecodeOf pcF.cert exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPinPerChip pcF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf pcF.cert exF)).fixedTables) = true)
    (hDepthCapF :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapF
        pcF.cert.compiled.inlined.program.functions.length
        pcF.cert.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapF cF.minFuel
        pcF.cert.compiled.inlined.program.functions.length
        pcF.cert.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound pcF.cert.compiled.system pcF.cert.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    {frontV : IxCC.AiurBackend.Driver.Front} {idxV : Nat}
    (cV : CertifiedIxVMLinkedBelow frontV idxV (fun d => (List.ofFn d).map .field))
    {ptrSlopeV ptrSlackV : Nat}
    (hbudV : BigPtrEqClockBudgetRelative (functionsOnly cV.P4)
      cV.shape cV.sched cV.linked.bigNatPlan ptrSlopeV ptrSlackV)
    {groupsV : List (String × List String)} {pCfgV : PerChipConfig}
    {idV : String → Except String Nat}
    {pcV : CompiledCertOfPerChip cV.linked.prepared.environment.source cV.publicEntry idV}
    {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
    {keyV : Key} {sysV : System Goldilocks Digest}
    {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
    (hbV : buildExportedOfPerChip cV.linked.prepared.environment.source cV.publicEntry groupsV pCfgV =
      .ok ⟨idV, pcV⟩)
    (hexV : cV.linked.prepared.environment.source.exportExecution [cV.publicEntry] = .ok exV)
    (hkV : formalKeyOfCertPerChip pcV exV entryIdxV = .ok keyV)
    (hsysV : keyV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkBytesV = some keyV)
    (hkeyV : Pinned.keyOk keyV = true)
    (hbaseV : Pinned.keyedBaseOk keyV = true)
    (hplainV : Pinned.keyedPlainOk keyV = true)
    (hfixedV : Pinned.noFixedOk keyV = false)
    (hrootV : rootChecksFields16B pcV.cert
      (callableIndexFast (certBytecodeOf pcV.cert exV)) entryIdxV = true)
    (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV = true)
    (hTV : fixedTraceOk sysV
      (FixedTables.fixedTrace sysV
        (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables) = true)
    (hDepthCapV :
      IxCC.AiurBackend.BoundHookBelow.groupedCallDepth rowCapV
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth ≤ cV.maxDepth)
    (hHfuelV :
      IxCC.AiurBackend.CertifiedBuild.checkStaticHfuelParametric false rowCapV cV.minFuel
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth
        cV.bindSlope cV.bindSlack ptrSlopeV ptrSlackV
        (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums ptrSlopeV rowCapV)
        0 = true)
    (hblV : keyV.params.logBlowup = 2) (hqnV : 128 ≤ keyV.params.numQueries)
    (hqpowV : keyV.params.queryPowBits = 20)
    (s₀ : Digest) :
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf pcF.cert exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    IxVMKeyPinFactsPerChip pcF exF packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    let profF := Pinned.aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    let SQF := profF.bounds.shards * shardQueriesPinnedSponge sysF profF.bounds.toBounds 32
    let profV := Pinned.aiurProfile keyV
    let NV := ByteQueries.pinnedBatchQueries sysV.fri.numQueries profV.bounds.shards
    let NTV := fixedRootQueries GoldilocksExt3.starkModel sysV TV
    let SQV := profV.bounds.shards * shardQueriesPinnedSponge sysV profV.bounds.toBounds 32
    ∃ verifyMF verifyMV,
      ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF ∧
      ComputesByteVerifier (fixedCheckOf profV keyV sysV TV) (NTV + NV) verifyMV ∧
      ∀ (A : Type) (adv : ByteArray × ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vks, (adv vks).QueryBound Q) →
        (∀ vks, (adv vks).QueryCost
          (transcriptLoad .v6Batch (max profF.bounds.shards profV.bounds.shards + 1)) W) →
        ∀ outF outV : A → ByteArray × ByteArray × ByteArray,
          let NS := NTF + NTV
          let work2 : ℝ := (((NS + (Q + (NTF + NF))) + (NTV + NV) +
            (W + (NTF + NF) * (profV.bounds.shards + 1)) : ℕ) : ℝ)
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
              AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
              ∃ dF dV : Digest16,
                ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
                ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
                ¬ FrontendIxVMComposedFidelityConclusion hΩ dF dV)
            (twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV) []
          p ≤
            min 1 (simBound NTF SQF ((NS + Q) + (NTF + NF))
              (NS * (profF.bounds.shards + 1) + W + (NTF + NF) * (profF.bounds.shards + 1))) +
            min 1 (simBound NTV SQV ((NS + (Q + (NTF + NF))) + (NTV + NV))
              (NS * (profV.bounds.shards + 1) + (W + (NTF + NF) * (profV.bounds.shards + 1)) +
                (NTV + NV) * (profV.bounds.shards + 1))) ∧
          p ≤ work2 / 2 ^ 123 ∧
          (work2 ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 63) ∧
          (work2 ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 43) := by
  intro TF TV
  obtain ⟨hF1, hF2, hF3, hV1, hV2, hV3, verifyMF, verifyMV, hvF, hvV, hBound⟩ :=
    compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap_perChip hΩ
      cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
      hDepthCapF hHfuelF hblF hqnF hqpowF
      cV hbudV hbV hexV hkV hsysV hdecV hkeyV hbaseV hplainV hfixedV hrootV hpinV hTV
      hDepthCapV hHfuelV hblV hqnV hqpowV s₀
  refine ⟨hF1, hF2, hF3, hV1, hV2, hV3, verifyMF, verifyMV, hvF, hvV,
    fun A adv Q W hQ hW outF outV => ?_⟩
  obtain ⟨hSim, h123, h60, h80⟩ := hBound A adv Q W hQ hW outF outV
  have hmono :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
          AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
          ∃ dF dV : Digest16,
            ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
            ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
            ¬ FrontendIxVMComposedFidelityConclusion hΩ dF dV)
        (twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.1.1 (outF out.1.2.1) ∧
          AcceptedBatchInWithCap rowCapV keyV l out.1.1.2 (outV out.1.2.1) ∧
          ∃ dF dV : Digest16,
            ClaimsFor entryIdxF dF (outF out.1.2.1).1 ∧
            ClaimsFor entryIdxV dV (outV out.1.2.1).1 ∧
            ¬ FrontendIxVMComposedConclusion hΩ dF dV)
        (twoKeyBatchExperiment verifyMF verifyMV keyF keyV sysF sysV TF TV adv outF outV) [] :=
    prob_mono (fun _ _ ⟨hAccF, hAccV, dF, dV, hClF, hClV, hNot⟩ =>
      ⟨hAccF, hAccV, dF, dV, hClF, hClV, fun hComp =>
        hNot ⟨hComp, ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion hΩ hComp.2.1⟩⟩) _ _
  exact ⟨hmono.trans hSim, hmono.trans h123, fun hw => hmono.trans (h60 hw),
    fun hw => hmono.trans (h80 hw)⟩

end SharedByteROM

/-! ## Section 9: Axiom Locks for Sections 5–8 Theorems -/

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_fused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_fused

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_parse_certified_soundness_below_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_parse_certified_soundness_below_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_certified_soundness_below_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_certified_soundness_below_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_stx_certified_soundness_below_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_stx_certified_soundness_below_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap_fused_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_certified_bits_124_withCap_fused_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_v7_vectorized_fused_soundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_v7_vectorized_fused_soundness

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.frontendIxVMComposedFidelityConclusion_of_conclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontendIxVMComposedFidelityConclusion_of_conclusions

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_fidelity_VSet_bits_123_withCap_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_e2e_fidelity_VSet_bits_123_withCap_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinked.toBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedFrontendLinked.toBelow

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow.verify_eq_one_of_evalFnBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedFrontendLinkedBelow.verify_eq_one_of_evalFnBounded

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedFrontendLinkedBelow.verify_eq_one_of_checkStaticHfuelParametric

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.CertifiedFrontendLinkedBelow.verify_eq_one_of_checkStaticHfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CertifiedFrontendLinkedBelow.verify_eq_one_of_checkStaticHfuel55

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.VerifiedFrontendProgram.toBounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifiedFrontendProgram.toBounded

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow_checkActivePtrEq

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.verifiedFrontendProgramBoundedArgs_of_certifiedBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFrontendProgramBoundedArgs_of_certifiedBelow

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.verifiedFrontendProgramBoundedArgs_of_certifiedBelow_hfuel55' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifiedFrontendProgramBoundedArgs_of_certifiedBelow_hfuel55

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.frontendConcl_of_fieldPlainBase_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontendConcl_of_fieldPlainBase_bounded_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_package_args_single_run_soundness_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_package_args_single_run_soundness_bounded_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_package_fields16_single_run_soundness_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_package_fields16_single_run_soundness_bounded_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_certified_bits_124_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_certified_bits_124

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compileClosedEnvLite_hashInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compileClosedEnvLite_hashInv

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.CanonATree.hashOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CanonATree.hashOk

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.CanonATree.ofCanonicalList_of_canonicalMerkleRootWith' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CanonATree.ofCanonicalList_of_canonicalMerkleRootWith

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_check_composed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_check_composed_VSet

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_checkEnv_composed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_checkEnv_composed_VSet

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.frontendIxVMComposedConclusion_of_conclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frontendIxVMComposedConclusion_of_conclusions

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_e2e_bits_123

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_package_args_single_run_soundness_bounded_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_package_args_single_run_soundness_bounded_withCap_fromExport_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_fromExport_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_package_fields16_single_run_soundness_bounded_withCap_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_certified_fields16_soundness_bounded_withCap_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_certified_bits_124_withCap_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_elab_ixon_lite_certified_bits_124_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_e2e_bits_123_withCap_perChip

/-- info: 'IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_ixon_lite_ixvm_e2e_bits_123_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixon_lite_ixvm_e2e_bits_123_perChip

end IxCCAiur.Frontend.CompiledEndToEnd
