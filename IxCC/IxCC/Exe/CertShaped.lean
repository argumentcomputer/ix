import IxCC.Exe.Cert.Proof
import IxCC.Shape.Src.Hook
import IxCC.Shape.Src.Tree
import IxCC.Shape.Src.Produce
import IxCC.Shape.Src.ProduceT
import IxCC.Shape.Src.ByteCheckT
import IxCC.Ground.Pipeline
import IxCC.Ground.ExtRead

/-! # HOOK (a) Shape & HOOK (b) Grounding Enforcement for `.ix.cert` Executables (`IxCC.Exe.CertShaped`)

Strengthens `IxCC.Exe.Cert.verifyExeBytes` with production HOOK (a) shape verification
(`checkArtifactShape`, `checkAllRootsShape`, `verifyExeBytesShaped`) and production
HOOK (b) kernel-meaning grounding verification (`checkArtifactGrounded`,
`verifyExeBytesGrounded`, `verifyExeBytesCertified`) without modifying `verifyExeBytes` or
introducing an import cycle with `IxCC.Shape.Progress`:

- `checkArtifactShape` / `checkAllRootsShape`: verifies the untrusted shape producer's
  certificate on the replayed `Recheck.Artifact` via `SrcShape.certOk` and `SrcShape.rootOk`
  (zero-RC / immortal) or `SrcShape.artDataRootOk` (plain-RC: a `Nat` root, an enumeration
  root or a first-order data root read by the reference-counted tree view).
- `checkArtifactGrounded`: runs production `IxCC.Correct.groundShapeCheck` (zero-RC /
  immortal) or `IxCC.Correct.groundShapeCheckRc` (plain-RC) on the exact replayed artifact
  and shape certificate, failing closed on `--bignat`, `--opt`, and `--machine`.
- `verifyExeBytesShaped` / `verifyExeBytesGrounded` / `verifyExeBytesCertified`: single-pass
  `.ix.cert` Mode `0x01` / `0x02` verifiers with anti-downgrade `CertLevel` enforcement
  (used by `ixcc verify-exe`), failing closed on BigNat and any check refusal.
- `verifyExeBytesShaped_sound_at` / `verifyExeBytesGrounded_sound`: end-to-end soundness
  parametric in arbitrary kernel `limits`. -/

set_option autoImplicit false

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert

/-! ## Definitions -/

/-- **HOOK (a): production shape decision on a replayed `Recheck.Artifact`** at the
executable's parameter count (`arity` for `.plain`, `2` for `.machine`). Checks the
untrusted producer's shape certificate with `SrcShape.certOk` and `SrcShape.rootOk`
(zero-RC / immortal) or `SrcShape.artDataRootOk` (plain-RC), eliminating the
"source goes wrong" escape (`checkArtifactShape_immortal_notWrong`,
`checkArtifactShape_plainRc_notWrong`). -/
def checkArtifactShape (policy : CompilePolicy) (kind : ExeKind) (arity : Nat)
    (a : Recheck.Artifact) : Except Err SrcShape.Cert :=
  match kind with
  | .bytes =>
    .error { stage := .cert, code := "shape.kind",
             message := "stdin executables use the byte-root shape verifier" }
  | .plain | .machine =>
  let n := match kind with | .plain => arity | .machine => 2 | .bytes => 1
  let sc := SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))
  if 4000 < sc.insts.length then
    .error { stage := .cert, code := "shape.large",
             message := s!"the shape producer proposed {sc.insts.length} instances (at most 4000)" }
  else if SrcShape.certOk a.src sc then
    match policy with
    | .plainRc =>
      if SrcShape.artDataRootOk a sc 0 n then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or first-order data root of the plain-RC shape certificate at {n} parameters" }
    | .immortal | .zeroRc =>
      if SrcShape.rootOk a.front sc 0 n then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or enumeration root of the shape certificate at {n} parameters" }
  else
    .error { stage := .cert, code := "shape.cert",
             message := "the shape certificate does not check" }

/-- **HOOK (a), trap-allowing discipline, on a replayed `Recheck.Artifact`** of a plain
executable. Checks the untrusted producer's `produceAllT` certificate with `SrcShape.certOkT` and
the same root-0 check as `checkArtifactShape` (`SrcShape.rootOk` for immortal / zero-RC,
`SrcShape.natRootOk` for plain-RC). `certOkT` admits array programs: acceptance gives
`NeverStuck` rather than `NeverWrong` (the source may trap on an out-of-range index, an erased
bound), so its executables are covered by the trap-allowing outcome (`PlainExeOutcomeT`). -/
def checkArtifactShapeT (policy : CompilePolicy) (kind : ExeKind) (arity : Nat)
    (a : Recheck.Artifact) : Except Err SrcShape.Cert :=
  match kind with
  | .bytes | .machine =>
    .error { stage := .cert, code := "shape.kind",
             message := "the trap-allowing shape check covers plain executables only" }
  | .plain =>
  let sc := SrcShape.Produce.produceAllT a.src (a.src.roots.map (·.2))
  if 4000 < sc.insts.length then
    .error { stage := .cert, code := "shape.large",
             message := s!"the shape producer proposed {sc.insts.length} instances (at most 4000)" }
  else if SrcShape.certOkT a.src sc then
    match policy with
    | .plainRc =>
      if SrcShape.artDataRootOk a sc 0 arity then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or first-order data root of the plain-RC trap-allowing shape certificate at {arity} parameters" }
    | .immortal | .zeroRc =>
      if SrcShape.rootOk a.front sc 0 arity then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or enumeration root of the trap-allowing shape certificate at {arity} parameters" }
  else
    .error { stage := .cert, code := "shape.cert",
             message := "the trap-allowing shape certificate does not check" }

/-- **HOOK (a) across EVERY exported root** of a replayed `Recheck.Artifact` (for multi-root
`-o` objects under `--shape-only` / `--strict-shape`). -/
def checkAllRootsShape (policy : CompilePolicy) (a : Recheck.Artifact) : Except Err SrcShape.Cert := do
  if a.roots.isEmpty then
    throw { stage := .cert, code := "shape.root", message := "artifact has no roots" }
  let sc := SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))
  if 4000 < sc.insts.length then
    throw { stage := .cert, code := "shape.large",
            message := s!"the shape producer proposed {sc.insts.length} instances (at most 4000)" }
  unless SrcShape.certOk a.src sc do
    throw { stage := .cert, code := "shape.cert", message := "the shape certificate does not check" }
  for i in [:a.roots.length] do
    let n := (a.roots[i]?.map (·.params)).getD 0
    match policy with
    | .plainRc =>
      unless SrcShape.artDataRootOk a sc i n do
        throw { stage := .cert, code := "shape.root",
                message := s!"root {i} is not a Nat or first-order data root of the plain-RC shape certificate at {n} parameters" }
    | .immortal | .zeroRc =>
      unless SrcShape.rootOk a.front sc i n do
        throw { stage := .cert, code := "shape.root",
                message := s!"root {i} is not a Nat or enumeration root of the shape certificate at {n} parameters" }
  pure sc

/-- **HOOK (b): production kernel-meaning grounding decision on a replayed artifact.**
Runs the grounding decision `gZ` (zero-RC / immortal, with or without `--opt`; on the scalar
route `IxCC.Correct.groundShapeCheck`), `gRc` (plain-RC without `--opt`; `groundShapeCheckRc`) or
`gRcF` (plain-RC `--opt`; `groundShapeCheckRcFront`) against the exact shape certificate `sc` already verified by HOOK (a). Grounding reads only the
source side of the artifact (`src`, `checked`, the relevance annotation and the root's view),
which an `--opt` replay keeps from its front end: an immortal / zero-RC `--opt` certificate is
grounded on its base certificate and the replayed artifact (`OptArtifact.toRecheckArtifact`), a
plain-RC `--opt` certificate on its RC part and the RC front `RcReplay.runFrontUnified` replays
from it (the front `runOptRc` keeps). Fails closed on machine executables, `--bignat`, and a
certificate whose format does not match the policy. -/
def checkArtifactGroundedWith
    (gZ : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String IxCC.Correct.Abi)
    (gRc : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi)
    (gRcF : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi)
    (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (target : Ixon.Address) (kind : ExeKind)
    (certText : String) (a : Recheck.Artifact) (sc : SrcShape.Cert) :
    Except Err IxCC.Correct.Abi := do
  match kind with
  | .machine =>
    throw { stage := .cert, code := "ground.kind",
            message := "HOOK (b) grounding covers plain executables only (use --shape-only for machines)" }
  | .bytes =>
    throw { stage := .cert, code := "ground.kind",
            message := "stdin executables use the byte-root grounding verifier" }
  | .plain =>
    if BigNatReplay.isBigNatCertText certText then
      throw (Exe.err "exe.cert.bignat"
        "HOOK (b) grounding refuses BigNat certificates (use --uncertified / --replay-only)")
    match policy with
    | .immortal | .zeroRc =>
      if OptReplay.isRcOptCertText certText then
        throw { stage := .cert, code := "ground.opt",
                message := "HOOK (b) grounding does not cover a plain-RC --opt certificate under the immortal / zero-RC policy" }
      if OptReplay.isOptCertText certText then
        let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
          Exe.err "exe.cert.ground" e
        match gZ inp cert.base a sc target with
        | .ok abi => pure abi
        | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }
      else
        let cert ← (Recheck.Cert.ofText certText).mapError fun e =>
          Exe.err "exe.cert.ground" e.render
        match gZ inp cert a sc target with
        | .ok abi => pure abi
        | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }
    | .plainRc =>
      if OptReplay.isRcOptCertText certText then
        let cert ← (OptReplay.RcOptReplayCert.ofText certText).mapError fun e =>
          Exe.err "exe.cert.ground" e
        let front ← Recheck.RcReplay.runFrontUnified cfg inp.program cert.rc
        match gRcF inp cert.rc front sc target with
        | .ok abi => pure abi
        | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }
      else
        if OptReplay.isOptCertText certText then
          throw { stage := .cert, code := "ground.opt",
                  message := "HOOK (b) grounding does not cover an immortal / zero-RC --opt certificate under the plain-RC policy" }
        let cert ← (Recheck.RcReplay.Cert.ofText certText).mapError fun e =>
          Exe.err "exe.cert.ground" e
        let rcArt ← Recheck.RcReplay.runUnified cfg inp.program cert
        match gRc inp cert rcArt sc target with
        | .ok abi => pure abi
        | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }

/-- **HOOK (b) on the scalar route**: `checkArtifactGroundedWith` at `groundShapeCheck`,
`groundShapeCheckRc` and `groundShapeCheckRcFront`. -/
def checkArtifactGrounded (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (target : Ixon.Address) (kind : ExeKind)
    (certText : String) (a : Recheck.Artifact) (sc : SrcShape.Cert) :
    Except Err IxCC.Correct.Abi :=
  checkArtifactGroundedWith IxCC.Correct.groundShapeCheck IxCC.Correct.groundShapeCheckRc
    IxCC.Correct.groundShapeCheckRcFront cfg inp policy target kind certText a sc

/-- **HOOK (b) on the array route** (Nat-root programs whose source uses `Array`, under the
trap-allowing shape check `checkArtifactShapeT`): `checkArtifactGroundedWith` at
`groundShapeCheckA` (immortal / zero-RC, with or without `--opt`) and
`groundShapeCheckRcFrontA` (plain-RC, on the replayed RC front, with or without `--opt`). -/
def checkArtifactGroundedT (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (target : Ixon.Address) (kind : ExeKind)
    (certText : String) (a : Recheck.Artifact) (sc : SrcShape.Cert) :
    Except Err IxCC.Correct.Abi :=
  checkArtifactGroundedWith IxCC.Correct.groundShapeCheckA
    (fun inp c rc => IxCC.Correct.groundShapeCheckRcFrontA inp c rc.front)
    IxCC.Correct.groundShapeCheckRcFrontA cfg inp policy target kind certText a sc

/-- Summary of a certified executable that passed both full `.ix.cert` verification and
HOOK (a) (`checkArtifactShape`), eliminating the "source goes wrong" escape. -/
structure VerifiedExeShaped where
  verified : VerifiedExe
  shapeCert : SrcShape.Cert

/-- Summary of a grounded certified executable that passed full `.ix.cert` verification,
HOOK (a) (`checkArtifactShape`), AND HOOK (b) (`checkArtifactGrounded`), establishing
kernel-meaning `Admits ∧ LayoutIs ∧ Tier1 ∧ Tier2`. -/
structure VerifiedExeGrounded where
  verified : VerifiedExe
  shapeCert : SrcShape.Cert
  abi : IxCC.Correct.Abi

/-- Unified verification result returned by `verifyExeBytesCertified`, carrying the
enforced certification level (`≥ minLevel` and `= embedded certLevel`). -/
structure VerifiedExeCertified where
  verified : VerifiedExe
  enforcedLevel : CertLevel
  shapeCert? : Option SrcShape.Cert := none
  abi? : Option IxCC.Correct.Abi := none
  /-- The shape check accepted under the trap-allowing discipline (`checkArtifactShapeT`):
  the source may trap, and the executable reports it. -/
  trapAllowed : Bool := false

/-- **Single-pass `.ix.cert` verifier with a HOOK (a) shape decision `shape`**: runs the exact
same Mode `0x01` / `0x02` checks as `verifyExeBytes` (with empty `BigNatTrust := {}` so unproved
`--bignat` executables fail closed), then `shape` on the replayed `Recheck.Artifact` before
accepting. Instantiated by `verifyExeBytesShaped` (`checkArtifactShape`) and
`verifyExeBytesShapedT` (`checkArtifactShapeT`). -/
def verifyExeBytesShapedWith
    (shape : CompilePolicy → ExeKind → Nat → Recheck.Artifact → Except Err SrcShape.Cert)
    (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeShaped := do
  let (coreSz, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
    Exe.err "exe.cert.trailer" e.render
  let mode ← (payloadModeOf payloadBytes).mapError fun e =>
    Exe.err "exe.cert.payload" e.render
  if mode == modeRecheck then do
    let payload ← (Payload.decode payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let rep ← verifyCertSinglePassTyped cfg inp claim certText limits {}
    let a := rep.toRecheckArtifact
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let expectedCore ← rebuildExpectedCore a payload.exeKind layout
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let sc ← shape claim.policy payload.exeKind claim.abiArity a
    let isBn := (claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText
    let bnDig? :=
      if isBn then
        match BigNatReplay.BigNatReplayCert.ofText certText with
        | .ok c => some c.bigNatLibDigest
        | .error _ => none
      else none
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeRecheck
        certLevel := payload.certLevel
        isBigNat := isBn
        bigNatLibDigest? := bnDig?
      }
      shapeCert := sc
    }
  else if mode == modeSuccinct then do
    let m02 ← (decodeMode02Payload payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let () ← requireBool (m02.certKind == .soundness)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 production certKind is not yet supported (fail closed)")
    let () ← requireBool m02.proofBytes.isEmpty
      (Exe.err "exe.cert.mode02"
        "mode 0x02 non-empty proofBytes rejected until cryptographic proof verification is wired in")
    let payload ← (Payload.decode m02.bundleBytes).mapError fun e =>
      Exe.err "exe.cert.payload" s!"mode 0x02 bundle: {e.render}"
    let () ← requireBool (m02.certLevel == payload.certLevel)
      (Exe.err "exe.cert.level"
        "mode 0x02 header certLevel disagrees with inner bundle certLevel")
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert mode 0x02 bundle")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let roleTableAddr ← optionToExcept
      (Exe.err "exe.cert.env" "mode 0x02 claim must carry a roleTable address")
      claim.roleTable
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let rep ← verifyCertSinglePassTyped cfg inp claim certText limits {}
    let a := rep.toRecheckArtifact
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let expectedCore ← rebuildExpectedCore a payload.exeKind layout
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let metrics := IxCC.computeQualityMetrics a expectedCore (policyTierOf claim.policy)
    let () ← requireBool
      (IxCC.checkMode02Header m02 expectedCore claim.env roleTableAddr claim.target layout metrics)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 header (coreHash/claim/layout/metrics) does not match verified executable")
    let sc ← shape claim.policy payload.exeKind claim.abiArity a
    let isBn := (claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText
    let bnDig? :=
      if isBn then
        match BigNatReplay.BigNatReplayCert.ofText certText with
        | .ok c => some c.bigNatLibDigest
        | .error _ => none
      else none
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeSuccinct
        certLevel := payload.certLevel
        coreHash? := some m02.coreHash
        metrics? := some metrics
        mode02? := some m02
        isBigNat := isBn
        bigNatLibDigest? := bnDig?
      }
      shapeCert := sc
    }
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape enforcement**
(`ixcc verify-exe --shape-only`): `verifyExeBytesShapedWith checkArtifactShape`. -/
def verifyExeBytesShaped (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeShaped :=
  verifyExeBytesShapedWith checkArtifactShape exeBytes extEnv? extEq? limits

/-- **Single-pass `.ix.cert` verifier with the trap-allowing HOOK (a)** (array programs at
`--shape-only`): `verifyExeBytesShapedWith checkArtifactShapeT`. -/
def verifyExeBytesShapedT (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeShaped :=
  verifyExeBytesShapedWith checkArtifactShapeT exeBytes extEnv? extEq? limits

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape AND HOOK (b) grounding
enforcement, over the shape decision `shape` and the grounding decisions `gZ`, `gRc`, `gRcF`**.
Runs the exact same Mode `0x01` / `0x02` checks as `verifyExeBytesShaped` (with
`BigNatTrust := {}`), then `shape` and `checkArtifactGroundedWith gZ gRc gRcF` on the exact
replayed artifact and shape certificate. -/
def verifyExeBytesGroundedWith
    (shape : CompilePolicy → ExeKind → Nat → Recheck.Artifact → Except Err SrcShape.Cert)
    (gZ : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String IxCC.Correct.Abi)
    (gRc : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi)
    (gRcF : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi)
    (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded := do
  let (coreSz, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
    Exe.err "exe.cert.trailer" e.render
  let mode ← (payloadModeOf payloadBytes).mapError fun e =>
    Exe.err "exe.cert.payload" e.render
  if mode == modeRecheck then do
    let payload ← (Payload.decode payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let rep ← verifyCertSinglePassTyped cfg inp claim certText limits {}
    let a := rep.toRecheckArtifact
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let expectedCore ← rebuildExpectedCore a payload.exeKind layout
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let sc ← shape claim.policy payload.exeKind claim.abiArity a
    let abi ← checkArtifactGroundedWith gZ gRc gRcF cfg inp claim.policy claim.target payload.exeKind certText a sc
    let isBn := (claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText
    let bnDig? :=
      if isBn then
        match BigNatReplay.BigNatReplayCert.ofText certText with
        | .ok c => some c.bigNatLibDigest
        | .error _ => none
      else none
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeRecheck
        certLevel := payload.certLevel
        isBigNat := isBn
        bigNatLibDigest? := bnDig?
      }
      shapeCert := sc
      abi
    }
  else if mode == modeSuccinct then do
    let m02 ← (decodeMode02Payload payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let () ← requireBool (m02.certKind == .soundness)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 production certKind is not yet supported (fail closed)")
    let () ← requireBool m02.proofBytes.isEmpty
      (Exe.err "exe.cert.mode02"
        "mode 0x02 non-empty proofBytes rejected until cryptographic proof verification is wired in")
    let payload ← (Payload.decode m02.bundleBytes).mapError fun e =>
      Exe.err "exe.cert.payload" s!"mode 0x02 bundle: {e.render}"
    let () ← requireBool (m02.certLevel == payload.certLevel)
      (Exe.err "exe.cert.level"
        "mode 0x02 header certLevel disagrees with inner bundle certLevel")
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert mode 0x02 bundle")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let roleTableAddr ← optionToExcept
      (Exe.err "exe.cert.env" "mode 0x02 claim must carry a roleTable address")
      claim.roleTable
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let rep ← verifyCertSinglePassTyped cfg inp claim certText limits {}
    let a := rep.toRecheckArtifact
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let expectedCore ← rebuildExpectedCore a payload.exeKind layout
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let metrics := IxCC.computeQualityMetrics a expectedCore (policyTierOf claim.policy)
    let () ← requireBool
      (IxCC.checkMode02Header m02 expectedCore claim.env roleTableAddr claim.target layout metrics)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 header (coreHash/claim/layout/metrics) does not match verified executable")
    let sc ← shape claim.policy payload.exeKind claim.abiArity a
    let abi ← checkArtifactGroundedWith gZ gRc gRcF cfg inp claim.policy claim.target payload.exeKind certText a sc
    let isBn := (claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText
    let bnDig? :=
      if isBn then
        match BigNatReplay.BigNatReplayCert.ofText certText with
        | .ok c => some c.bigNatLibDigest
        | .error _ => none
      else none
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeSuccinct
        certLevel := payload.certLevel
        coreHash? := some m02.coreHash
        metrics? := some metrics
        mode02? := some m02
        isBigNat := isBn
        bigNatLibDigest? := bnDig?
      }
      shapeCert := sc
      abi
    }
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape AND HOOK (b) grounding
enforcement** (default `ixcc verify-exe` / `--certified`): `verifyExeBytesGroundedWith` at
`checkArtifactShape` and the scalar grounding decisions (`checkArtifactGrounded`). -/
def verifyExeBytesGrounded (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded :=
  verifyExeBytesGroundedWith checkArtifactShape IxCC.Correct.groundShapeCheck
    IxCC.Correct.groundShapeCheckRc IxCC.Correct.groundShapeCheckRcFront exeBytes extEnv? extEq?
    limits

/-- **The array route's grounded verifier**: `verifyExeBytesGroundedWith` at the trap-allowing
shape check `checkArtifactShapeT` and the array grounding decisions (`checkArtifactGroundedT`).
An accepted executable may trap; the trap is reported, never printed as an answer. -/
def verifyExeBytesGroundedT (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded :=
  verifyExeBytesGroundedWith checkArtifactShapeT IxCC.Correct.groundShapeCheckA
    (fun inp c rc => IxCC.Correct.groundShapeCheckRcFrontA inp c rc.front)
    IxCC.Correct.groundShapeCheckRcFrontA exeBytes extEnv? extEq? limits

/-- **HOOK (a) for standard-input `ByteArray` executables (`checkArtifactShapeBytes`)**:
runs the untrusted trap-allowing array shape producer `Produce.produceAllT` (falling back to
`Produce.produceAll` for un-arrayified towers) and verifies `SrcShape.certOkT` +
`SrcShape.byteRootOkT`, eliminating the stuck-source escape (`checkArtifactShapeBytes_notStuck`). -/
def checkArtifactShapeBytes (a : Recheck.Artifact) : Except Err SrcShape.Cert := do
  let r0 ← optionToExcept
    (Exe.err "shape.root" "stdin artifact has no exported root")
    a.roots.head?
  let ids ← optionToExcept
    (Exe.err "shape.root" "stdin artifact root 0 does not have a ByteArray parameter")
    (Exe.rootByteArrayIds? a.src r0)
  let scT := SrcShape.Produce.produceAllT a.src (a.src.roots.map (·.2))
  if scT.insts.length ≤ 4000 && SrcShape.certOkT a.src scT && SrcShape.byteRootOkT a.front scT ids then
    pure scT
  else
    let sc := SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))
    if sc.insts.length ≤ 4000 && SrcShape.certOkT a.src sc && SrcShape.byteRootOkT a.front sc ids then
      pure sc
    else if 4000 < scT.insts.length then
      throw { stage := .cert, code := "shape.large",
              message := s!"the shape producer proposed {scT.insts.length} instances (at most 4000)" }
    else if !SrcShape.certOkT a.src scT then
      throw { stage := .cert, code := "shape.cert",
              message := "the trap-allowing stdin shape certificate does not check" }
    else
      throw { stage := .cert, code := "shape.root",
              message := "root 0 is not a ByteArray -> Nat | Enum root of the stdin shape certificate" }

/-- Extract the relevance annotation from any non-BigNat certificate text (`ixcc/cert/1`,
`ixcc/opt-cert/1`, `ixcc/rc-cert/2`, `ixcc/rc-opt-cert/1`). -/
def relevanceOfCertText (policy : CompilePolicy) (certText : String) :
    Except Err Src.Relevance.Ann :=
  match policy with
  | .immortal | .zeroRc =>
    if OptReplay.isOptCertText certText then
      (OptReplay.OptReplayCert.ofText certText).mapError (Exe.err "exe.cert.ground") |>.map
        (·.base.relevance)
    else
      (Recheck.Cert.ofText certText).mapError (fun e => Exe.err "exe.cert.ground" e.render) |>.map
        (·.relevance)
  | .plainRc =>
    if OptReplay.isRcOptCertText certText then
      (OptReplay.RcOptReplayCert.ofText certText).mapError (Exe.err "exe.cert.ground") |>.map
        (·.rc.base.relevance)
    else
      (Recheck.RcReplay.Cert.ofText certText).mapError (Exe.err "exe.cert.ground") |>.map
        (·.base.relevance)

/-- **HOOK (b) for a data result** (plain-RC objects, with or without `--opt`): the data-result
grounding gate `IxCC.Correct.groundCheckExtResR` on the replayed artifact's source at `n` `Nat`
parameters, under the certificate's relevance annotation. Executables are refused: they render
a `Nat` or a field-less constructor only. -/
def checkArtifactGroundedExt (inp : Recheck.Input) (policy : CompilePolicy)
    (target : Ixon.Address) (kind : ExeKind) (n : Nat) (certText : String)
    (a : Recheck.Artifact) : Except Err (List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP) := do
  unless policy == .plainRc && kind == .plain do
    throw { stage := .cert, code := "ground.ext",
            message := "data-result grounding covers plain-RC objects only" }
  if BigNatReplay.isBigNatCertText certText then
    throw (Exe.err "exe.cert.bignat" "HOOK (b) grounding refuses BigNat certificates")
  let ann ← relevanceOfCertText policy certText
  (IxCC.Correct.groundCheckExtResR inp.kernel a.src ann n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (SrcShape.artTys a 0)).mapError
    fun msg => { stage := .cert, code := "ground.ext", message := msg }

/-- **HOOK (b) for a data result on the array route** (plain-RC objects under the trap-allowing
shape check, with or without `--opt`): the array grounding gate
`IxCC.Correct.groundCheckAExtResR` on the replayed artifact's source at `n` `Nat` parameters,
under the certificate's relevance annotation. Executables are refused, as for
`checkArtifactGroundedExt`. -/
def checkArtifactGroundedAExt (inp : Recheck.Input) (policy : CompilePolicy)
    (target : Ixon.Address) (kind : ExeKind) (n : Nat) (certText : String)
    (a : Recheck.Artifact) : Except Err IxCC.Correct.FoTyExtP := do
  unless policy == .plainRc && kind == .plain do
    throw { stage := .cert, code := "ground.ext",
            message := "data-result grounding covers plain-RC objects only" }
  if BigNatReplay.isBigNatCertText certText then
    throw (Exe.err "exe.cert.bignat" "HOOK (b) grounding refuses BigNat certificates")
  let ann ← relevanceOfCertText policy certText
  (IxCC.Correct.groundCheckAExtResR inp.kernel a.src ann n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (SrcShape.artTys a 0)).mapError
    fun msg => { stage := .cert, code := "ground.ext", message := msg }

/-- **HOOK (b) for standard-input `ByteArray` executables (`checkArtifactGroundedBytes`)**:
runs production `IxCC.Correct.groundShapeCheckStdinA` (Route M `LetTyped` + F6a `Array`) across
all four certified stdin paths (zero-RC / immortal, plain-RC, zero-RC `--opt`, plain-RC `--opt`),
failing closed on BigNat and any grounding refusal. -/
def checkArtifactGroundedBytes (inp : Recheck.Input) (policy : CompilePolicy)
    (target : Ixon.Address) (certText : String) (a : Recheck.Artifact) (sc : SrcShape.Cert) :
    Except Err IxCC.Correct.Abi := do
  if BigNatReplay.isBigNatCertText certText then
    throw (Exe.err "exe.cert.bignat"
      "HOOK (b) stdin grounding refuses BigNat certificates")
  let r0 ← optionToExcept
    (Exe.err "ground.root" "stdin artifact has no exported root")
    a.roots.head?
  let ids ← optionToExcept
    (Exe.err "ground.root" "stdin artifact root 0 does not have a ByteArray parameter")
    (Exe.rootByteArrayIds? a.src r0)
  let ann ← relevanceOfCertText policy certText
  match IxCC.Correct.groundShapeCheckStdinA inp.kernel a.src a.checked ann (a.front.view 0) ids sc target with
  | .ok abi => pure abi
  | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape enforcement for standard-input
`ByteArray` executables** (Mode `0x01` and Mode `0x02`). -/
def verifyExeBytesShapedBytes (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeShaped := do
  let (coreSz, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
    Exe.err "exe.cert.trailer" e.render
  let mode ← (payloadModeOf payloadBytes).mapError fun e =>
    Exe.err "exe.cert.payload" e.render
  if mode == modeRecheck then do
    let payload ← (Payload.decode payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let () ← requireBool (payload.exeKind == .bytes)
      (Exe.err "exe.cert.kind" "not a standard-input executable")
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let a ← verifyCertSinglePassBytes cfg inp claim certText limits
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let ⟨_, certExe⟩ ← Exe.buildBytesFor a layout (allowArr := claim.policy == .plainRc)
    let expectedCore := certExe.checked.bytes
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let sc ← checkArtifactShapeBytes a
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeRecheck
        certLevel := payload.certLevel
      }
      shapeCert := sc
    }
  else if mode == modeSuccinct then do
    let m02 ← (decodeMode02Payload payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let () ← requireBool (m02.certKind == .soundness)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 production certKind is not yet supported (fail closed)")
    let () ← requireBool m02.proofBytes.isEmpty
      (Exe.err "exe.cert.mode02"
        "mode 0x02 non-empty proofBytes rejected until cryptographic proof verification is wired in")
    let payload ← (Payload.decode m02.bundleBytes).mapError fun e =>
      Exe.err "exe.cert.payload" s!"mode 0x02 bundle: {e.render}"
    let () ← requireBool (payload.exeKind == .bytes)
      (Exe.err "exe.cert.kind" "not a standard-input executable")
    let () ← requireBool (m02.certLevel == payload.certLevel)
      (Exe.err "exe.cert.level"
        "mode 0x02 header certLevel disagrees with inner bundle certLevel")
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert mode 0x02 bundle")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let roleTableAddr ← optionToExcept
      (Exe.err "exe.cert.env" "mode 0x02 claim must carry a roleTable address")
      claim.roleTable
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let a ← verifyCertSinglePassBytes cfg inp claim certText limits
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let ⟨_, certExe⟩ ← Exe.buildBytesFor a layout (allowArr := claim.policy == .plainRc)
    let expectedCore := certExe.checked.bytes
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let metrics := IxCC.computeQualityMetrics a expectedCore (policyTierOf claim.policy)
    let () ← requireBool
      (IxCC.checkMode02Header m02 expectedCore claim.env roleTableAddr claim.target layout metrics)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 header (coreHash/claim/layout/metrics) does not match verified executable")
    let sc ← checkArtifactShapeBytes a
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeSuccinct
        certLevel := payload.certLevel
        coreHash? := some m02.coreHash
        metrics? := some metrics
        mode02? := some m02
      }
      shapeCert := sc
    }
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape AND HOOK (b) Route M + Array
grounding enforcement for standard-input `ByteArray` executables** (Mode `0x01` and Mode `0x02`). -/
def verifyExeBytesGroundedBytes (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded := do
  let (coreSz, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
    Exe.err "exe.cert.trailer" e.render
  let mode ← (payloadModeOf payloadBytes).mapError fun e =>
    Exe.err "exe.cert.payload" e.render
  if mode == modeRecheck then do
    let payload ← (Payload.decode payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let () ← requireBool (payload.exeKind == .bytes)
      (Exe.err "exe.cert.kind" "not a standard-input executable")
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let a ← verifyCertSinglePassBytes cfg inp claim certText limits
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let ⟨_, certExe⟩ ← Exe.buildBytesFor a layout (allowArr := claim.policy == .plainRc)
    let expectedCore := certExe.checked.bytes
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let sc ← checkArtifactShapeBytes a
    let abi ← checkArtifactGroundedBytes inp claim.policy claim.target certText a sc
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeRecheck
        certLevel := payload.certLevel
      }
      shapeCert := sc
      abi
    }
  else if mode == modeSuccinct then do
    let m02 ← (decodeMode02Payload payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let () ← requireBool (m02.certKind == .soundness)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 production certKind is not yet supported (fail closed)")
    let () ← requireBool m02.proofBytes.isEmpty
      (Exe.err "exe.cert.mode02"
        "mode 0x02 non-empty proofBytes rejected until cryptographic proof verification is wired in")
    let payload ← (Payload.decode m02.bundleBytes).mapError fun e =>
      Exe.err "exe.cert.payload" s!"mode 0x02 bundle: {e.render}"
    let () ← requireBool (payload.exeKind == .bytes)
      (Exe.err "exe.cert.kind" "not a standard-input executable")
    let () ← requireBool (m02.certLevel == payload.certLevel)
      (Exe.err "exe.cert.level"
        "mode 0x02 header certLevel disagrees with inner bundle certLevel")
    let claim ← optionToExcept
      (Exe.err "exe.cert.claim" "malformed CompileClaim bytes in .ix.cert mode 0x02 bundle")
      (CompileClaim.ofClaimBytes payload.claimBytes)
    let roleTableAddr ← optionToExcept
      (Exe.err "exe.cert.env" "mode 0x02 claim must carry a roleTable address")
      claim.roleTable
    let envBytes ← resolveEnvBytes payload extEnv?
    let eqRaw ← resolveEqBytes payload extEq?
    let certText ← optionToExcept
      (Exe.err "exe.cert.utf8" "invalid UTF-8 in embedded certificate text")
      (String.fromUTF8? payload.certBytes)
    let equations ← parseEquationsJson eqRaw
    let selCfg : Recheck.Config := { names := payload.rootNames }
    let roots := CompileClaim.selectTargetRoots selCfg equations claim.target
    let inp ← Recheck.ingress envBytes equations roots limits
    let cfg := Recheck.Config.forInput selCfg inp
    let () ← requireBool (inp.env.root == claim.env && inp.env.bindingAddress == claim.roleTable)
      (Exe.err "exe.cert.env" "environment root or roleTable does not match CompileClaim")
    let a ← verifyCertSinglePassBytes cfg inp claim certText limits
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let ⟨_, certExe⟩ ← Exe.buildBytesFor a layout (allowArr := claim.policy == .plainRc)
    let expectedCore := certExe.checked.bytes
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let metrics := IxCC.computeQualityMetrics a expectedCore (policyTierOf claim.policy)
    let () ← requireBool
      (IxCC.checkMode02Header m02 expectedCore claim.env roleTableAddr claim.target layout metrics)
      (Exe.err "exe.cert.mode02"
        "mode 0x02 header (coreHash/claim/layout/metrics) does not match verified executable")
    let sc ← checkArtifactShapeBytes a
    let abi ← checkArtifactGroundedBytes inp claim.policy claim.target certText a sc
    pure {
      verified := {
        claim
        exeKind := payload.exeKind
        layout
        rootNames := payload.rootNames
        coreSize := expectedCore.size
        payloadSize := payloadBytes.size
        objectSize := a.object.size
        certMode := modeSuccinct
        certLevel := payload.certLevel
        coreHash? := some m02.coreHash
        metrics? := some metrics
        mode02? := some m02
      }
      shapeCert := sc
      abi
    }
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-- **Anti-downgrade certification-level verifier used by `ixcc verify-exe`**:
reads the embedded `certLevel` from the `.ix.cert` trailer, refuses fail-closed if
`embeddedLevel < minLevel`, and verifies at `embeddedLevel` (never downgrading a
`.grounded` or `.shaped` executable to a weaker check). Dispatches standard-input
(`ExeKind.bytes`) executables to `verifyExeBytesGroundedBytes` / `verifyExeBytesShapedBytes`. -/
def verifyExeBytesCertified (minLevel : CertLevel) (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) : Except Err VerifiedExeCertified := do
  let embedded ← trailerCertLevel exeBytes
  if embedded.rank < minLevel.rank then
    throw (Exe.err "exe.cert.level"
      s!"executable carries certification level {embedded.render}, below required {minLevel.render} \
        (pass --shape-only or --uncertified to accept a weaker level)")
  let isBytes := isBytesExePayload exeBytes
  match embedded with
  | .grounded =>
    if isBytes then
      let vg ← verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits
      pure { verified := vg.verified, enforcedLevel := .grounded,
             shapeCert? := some vg.shapeCert, abi? := some vg.abi, trapAllowed := true }
    else
      match verifyExeBytesGrounded exeBytes extEnv? extEq? limits with
      | .ok vg =>
        pure { verified := vg.verified, enforcedLevel := .grounded,
               shapeCert? := some vg.shapeCert, abi? := some vg.abi }
      | .error e =>
        unless e.code.startsWith "shape." do throw e
        match verifyExeBytesGroundedT exeBytes extEnv? extEq? limits with
        | .ok vg =>
          pure { verified := vg.verified, enforcedLevel := .grounded,
                 shapeCert? := some vg.shapeCert, abi? := some vg.abi, trapAllowed := true }
        | .error eT =>
          throw { e with message := s!"{e.message}; trap-allowing route: {eT.message}" }
  | .shaped =>
    if isBytes then
      let vs ← verifyExeBytesShapedBytes exeBytes extEnv? extEq? limits
      pure { verified := vs.verified, enforcedLevel := .shaped,
             shapeCert? := some vs.shapeCert, abi? := none, trapAllowed := true }
    else
      match verifyExeBytesShaped exeBytes extEnv? extEq? limits with
      | .ok vs =>
        pure { verified := vs.verified, enforcedLevel := .shaped,
               shapeCert? := some vs.shapeCert, abi? := none }
      | .error e =>
        unless e.code.startsWith "shape." do throw e
        match verifyExeBytesShapedT exeBytes extEnv? extEq? limits with
        | .ok vs =>
          pure { verified := vs.verified, enforcedLevel := .shaped,
                 shapeCert? := some vs.shapeCert, abi? := none, trapAllowed := true }
        | .error eT =>
          throw { e with message := s!"{e.message}; trap-allowing shape check: {eT.message}" }
  | .replayOnly =>
    let v ← verifyExeBytesAny exeBytes extEnv? extEq? limits bigNatTrust
    pure { verified := v, enforcedLevel := .replayOnly,
           shapeCert? := none, abi? := none }

/-! ## Proofs -/

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem except_mapError_ok {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {x : Except ε₁ α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error e => cases h
  | ok a' => cases h; rfl

private theorem optionToExcept_ok {α : Type} {e : Err} {o : Option α} {a : α}
    (h : optionToExcept e o = .ok a) : o = some a := by
  cases o with
  | none => cases h
  | some a' => cases h; rfl

private theorem requireBool_ok {c : Bool} {e : Err}
    (h : requireBool c e = .ok ()) : c = true := by
  cases c with
  | false => cases h
  | true => rfl

private theorem except_bind_eq {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {a : α}
    (hx : x = .ok a) : (x >>= f) = f a := by
  rw [hx]; rfl

/-- What `checkArtifactShape` checked for `.immortal` / `.zeroRc`: `SrcShape.certOk` and
`SrcShape.rootOk` at the executable's parameter count. -/
theorem checkArtifactShape_immortal_checks {policy : CompilePolicy} {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (hpol : policy = .immortal ∨ policy = .zeroRc)
    (h : checkArtifactShape policy kind arity a = .ok sc) :
    SrcShape.certOk a.src sc = true ∧
    SrcShape.rootOk a.front sc 0 (match kind with | .plain => arity | .machine => 2 | .bytes => 1) = true := by
  cases kind with
  | bytes => simp [checkArtifactShape] at h
  | plain =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    by_cases hlen : 4000 < (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        rcases hpol with rfl | rfl <;>
        · dsimp only at h
          cases hr : SrcShape.rootOk a.front (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) 0 arity with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨hc, hr⟩
  | machine =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    by_cases hlen : 4000 < (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        rcases hpol with rfl | rfl <;>
        · dsimp only at h
          cases hr : SrcShape.rootOk a.front (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) 0 2 with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨hc, hr⟩

/-- What `checkArtifactShape` checked for `.plainRc`: `SrcShape.certOk` and
`SrcShape.artDataRootOk` at the executable's parameter count. -/
theorem checkArtifactShape_plainRc_checks {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (h : checkArtifactShape .plainRc kind arity a = .ok sc) :
    SrcShape.certOk a.src sc = true ∧
    SrcShape.artDataRootOk a sc 0 (match kind with | .plain => arity | .machine => 2 | .bytes => 1) = true := by
  cases kind with
  | bytes => simp [checkArtifactShape] at h
  | plain =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    by_cases hlen : 4000 < (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases hr : SrcShape.artDataRootOk a (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) 0 arity with
        | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hr, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨hc, hr⟩
  | machine =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    by_cases hlen : 4000 < (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases hr : SrcShape.artDataRootOk a (SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))) 0 2 with
        | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hr, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨hc, hr⟩

/-- The projection of a plain-RC artifact keeps its front's source, annotation, Anf program and
base Cfg program. -/
theorem rcToRecheck_fields {rc : Recheck.RcReplay.Artifact} {c : Recheck.RcReplay.Cert}
    {a : Recheck.Artifact} (hto : rc.toRecheckArtifact c = .ok a) :
    rc.front.src = a.src ∧ rc.front.checked = a.checked ∧ rc.front.anf = a.anf ∧
      rc.front.cfg.base = a.cfg := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at hto
  cases hsel : Xv.Select.select rc.front.lowered.program with
  | error e => simp [hsel] at hto
  | ok xv' =>
    simp only [hsel] at hto
    cases happ : Xv.Alloc.applyProgram xv' c.base.alloc with
    | error e => simp [happ] at hto
    | ok xl' =>
      simp only [happ, Except.ok.injEq] at hto
      subst hto
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- **No input of the executable's arity goes wrong** (plain-RC): acceptance by
`checkArtifactShape` empties `f.GoesWrong` at root 0 of every reference-counted front that
`a` is the projection of (`rcToRecheck_fields`; `RcOptArtifact.toRecheckArtifact` by
definition). The root's result is a `Nat` or a first-order data value its tree view reads. -/
theorem checkArtifactShape_plainRc_notWrong {kind : ExeKind} {arity : Nat}
    {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (h : checkArtifactShape .plainRc kind arity a = .ok sc) {f : Recheck.RcReplay.Front}
    (hs : f.src = a.src) (hc : f.checked = a.checked) (ha : f.anf = a.anf)
    (hcfg : f.cfg.base = a.cfg) (ns : List Nat)
    (hns : ns.length = match kind with | .plain => arity | .machine => 2 | .bytes => 1) :
    ¬ f.GoesWrong (0, ns) := by
  obtain ⟨hcert, hr⟩ := checkArtifactShape_plainRc_checks h
  rw [← hns] at hr
  rw [← hs] at hcert
  exact IxCC.Progress.rc_not_goesWrong_iff.2
    (SrcShape.rc_neverWrong_of_dataRoot hcert ns (SrcShape.rcDataRootOk_of_art hs hc ha hcfg hr))

/-- **No input of the executable's arity goes wrong** (immortal / zero-RC): acceptance by
`checkArtifactShape` empties `a.front.GoesWrong` at root 0. -/
theorem checkArtifactShape_immortal_notWrong {policy : CompilePolicy} {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (hpol : policy = .immortal ∨ policy = .zeroRc)
    (h : checkArtifactShape policy kind arity a = .ok sc)
    (ns : List Nat) (hns : ns.length = match kind with | .plain => arity | .machine => 2 | .bytes => 1) :
    ¬ a.front.GoesWrong (0, ns) := by
  obtain ⟨hc, hr⟩ := checkArtifactShape_immortal_checks hpol h
  rw [← hns] at hr
  apply IxCC.Progress.not_goesWrong_iff.2
  unfold SrcShape.rootOk at hr
  simp only [Bool.or_eq_true] at hr
  rcases hr with hn | hn
  · exact SrcShape.neverWrong_of_check (f := a.front) hc ns hn
  · exact SrcShape.neverWrong_of_enumRoot (f := a.front) hc ns hn

/-- What `checkArtifactShapeT` checked: a plain executable, `SrcShape.certOkT`, and the root-0
check of the policy at `arity`. -/
theorem checkArtifactShapeT_checks {policy : CompilePolicy} {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (h : checkArtifactShapeT policy kind arity a = .ok sc) :
    kind = .plain ∧ SrcShape.certOkT a.src sc = true ∧
    ((policy = .immortal ∨ policy = .zeroRc) → SrcShape.rootOk a.front sc 0 arity = true) ∧
    (policy = .plainRc → SrcShape.artDataRootOk a sc 0 arity = true) := by
  cases kind with
  | bytes => simp [checkArtifactShapeT] at h
  | machine => simp [checkArtifactShapeT] at h
  | plain =>
    unfold checkArtifactShapeT at h
    dsimp only at h
    by_cases hlen : 4000 < (SrcShape.Produce.produceAllT a.src (a.src.roots.map (·.2))).insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOkT a.src (SrcShape.Produce.produceAllT a.src (a.src.roots.map (·.2))) with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases policy with
        | plainRc =>
          dsimp only at h
          cases hr : SrcShape.artDataRootOk a (SrcShape.Produce.produceAllT a.src (a.src.roots.map (·.2))) 0 arity with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            refine ⟨rfl, hc, ?_, fun _ => hr⟩
            intro hp
            rcases hp with hp | hp <;> cases hp
        | immortal | zeroRc =>
          dsimp only at h
          cases hr : SrcShape.rootOk a.front (SrcShape.Produce.produceAllT a.src (a.src.roots.map (·.2))) 0 arity with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            refine ⟨rfl, hc, fun _ => hr, ?_⟩
            intro hp
            cases hp

/-- **No input of the executable's arity is stuck** (plain RC): acceptance by `checkArtifactShapeT`
gives `NeverStuck` at root 0 of any reference-counted front `a` is the projection of
(`rcToRecheck_fields`; `RcOptArtifact.toRecheckArtifact` by `rfl`). The source may still trap. -/
theorem checkArtifactShapeT_plainRc_notStuck {kind : ExeKind} {arity : Nat}
    {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (h : checkArtifactShapeT .plainRc kind arity a = .ok sc) {f : Recheck.RcReplay.Front}
    (hs : f.src = a.src) (hc : f.checked = a.checked) (ha : f.anf = a.anf)
    (hcfg : f.cfg.base = a.cfg) (ns : List Nat) (hns : ns.length = arity) :
    IxCC.Progress.NeverStuck f.source (0, ns) := by
  obtain ⟨-, hcert, -, hr⟩ := checkArtifactShapeT_checks h
  have hr := hr rfl
  rw [← hns] at hr
  rw [← hs] at hcert
  exact SrcShape.rc_neverStuck_of_dataRootT hcert ns (SrcShape.rcDataRootOk_of_art hs hc ha hcfg hr)

/-- **No input of the executable's arity is stuck** (immortal / zero-RC): acceptance by
`checkArtifactShapeT` gives `NeverStuck` at root 0 of the replayed front. The source may still
trap. -/
theorem checkArtifactShapeT_immortal_notStuck {policy : CompilePolicy} {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (hpol : policy = .immortal ∨ policy = .zeroRc)
    (h : checkArtifactShapeT policy kind arity a = .ok sc)
    (ns : List Nat) (hns : ns.length = arity) :
    IxCC.Progress.NeverStuck a.front.source (0, ns) := by
  obtain ⟨-, hc, hr, -⟩ := checkArtifactShapeT_checks h
  have hr := hr hpol
  rw [← hns] at hr
  unfold SrcShape.rootOk at hr
  simp only [Bool.or_eq_true] at hr
  rcases hr with hn | hn
  · exact SrcShape.neverStuck_of_checkT_nat (f := a.front) hc ns hn
  · exact SrcShape.neverStuck_of_checkT_enum (f := a.front) hc ns hn

private theorem checkImmortalClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : Recheck.Artifact} (h : checkImmortalClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkImmortalClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem checkOptImmortalClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : OptReplay.OptArtifact} (h : checkOptImmortalClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkOptImmortalClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem checkPlainRcClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : Recheck.RcReplay.Artifact} (h : checkPlainRcClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkPlainRcClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem checkRcOptClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : OptReplay.RcOptArtifact} (h : checkRcOptClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkRcOptClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem checkBigNatClaimFields_arity {prog : Src.Program} {claim : CompileClaim}
    {a : BigNatReplay.BigNatArtifact} (h : checkBigNatClaimFields prog claim a = true) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold checkBigNatClaimFields at h
  rw [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  cases hp : prog.roots.head? with
  | none => simp [hp] at h
  | some pr =>
    simp only [hp] at h
    split at h
    · cases hr : a.roots.head? with
      | none => simp [hr] at h
      | some r =>
        simp only [hr, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨r, rfl, h.1.2⟩
    · cases h

private theorem rcToRecheck_roots {rc : Recheck.RcReplay.Artifact}
    {c : Recheck.RcReplay.Cert} {a : Recheck.Artifact}
    (hto : rc.toRecheckArtifact c = .ok a) : a.roots = rc.roots := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at hto
  cases hsel : Xv.Select.select rc.front.lowered.program with
  | error e => simp [hsel] at hto
  | ok xv' =>
    simp only [hsel] at hto
    cases happ : Xv.Alloc.applyProgram xv' c.base.alloc with
    | error e => simp [happ] at hto
    | ok xl' =>
      simp only [happ, Except.ok.injEq] at hto
      subst hto
      rfl

/-- Every artifact accepted by `verifyCertSinglePass` has root 0's parameter count
equal to `claim.abiArity`. -/
theorem verifyCertSinglePass_arity {cfg : Recheck.Config} {inp : Recheck.Input}
    {claim : CompileClaim} {certText : String} {limits : Ix.Kernel.Admission.Limits}
    {bigNatTrust : BigNatTrust} {a : Recheck.Artifact}
    (h : verifyCertSinglePass cfg inp claim certText limits bigNatTrust = .ok a) :
    ∃ r, a.roots.head? = some r ∧ r.params = claim.abiArity := by
  unfold verifyCertSinglePass at h
  cases hpol : claim.policy with
  | immortal =>
    simp only [hpol] at h
    split at h
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨bnArt, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      exact checkBigNatClaimFields_arity (requireBool_ok hcl)
    · split at h
      · obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨optArt, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, hcl, h⟩ := except_bind_ok h
        cases h
        exact checkOptImmortalClaimFields_arity (requireBool_ok hcl)
      · obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨a', -, h⟩ := except_bind_ok h
        obtain ⟨_, -, h⟩ := except_bind_ok h
        obtain ⟨_, hcl, h⟩ := except_bind_ok h
        cases h
        exact checkImmortalClaimFields_arity (requireBool_ok hcl)
  | zeroRc =>
    simp only [hpol] at h
    split at h
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨optArt, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      exact checkOptImmortalClaimFields_arity (requireBool_ok hcl)
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨a', -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      exact checkImmortalClaimFields_arity (requireBool_ok hcl)
  | plainRc =>
    simp only [hpol] at h
    split at h
    · obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨rcOptArt, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      exact checkRcOptClaimFields_arity (requireBool_ok hcl)
    · obtain ⟨cert, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨rcArt, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨a', hto, h⟩ := except_bind_ok h
      obtain ⟨_, hcl, h⟩ := except_bind_ok h
      cases h
      rw [rcToRecheck_roots hto]
      exact checkPlainRcClaimFields_arity (requireBool_ok hcl)

/-- `verifyExeBytesShaped_refines` for `verifyExeBytesShapedWith shape`, at any shape decision `shape`. -/
theorem verifyExeBytesShapedWith_refines {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {shape : CompilePolicy → ExeKind → Nat → Recheck.Artifact → Except Err SrcShape.Cert}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShapedWith shape exeBytes extEnv? extEq? limits = .ok vs) :
    verifyExeBytes exeBytes extEnv? extEq? limits {} = .ok vs.verified := by
  unfold verifyExeBytesShapedWith at h
  suffices hT : ∃ rep, verifyExeBytesTyped exeBytes extEnv? extEq? limits {} = .ok (vs.verified, rep) by
    obtain ⟨rep, hT⟩ := hT
    unfold verifyExeBytes verifyExeBytesCore
    rw [hT]
    rfl
  unfold verifyExeBytesTyped
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  rw [except_bind_eq hextM]
  dsimp only at h ⊢
  obtain ⟨mode, hmodeM, h⟩ := except_bind_ok h
  rw [except_bind_eq hmodeM]
  cases hm1 : (mode == modeRecheck) with
  | true =>
    simp only [hm1, ↓reduceIte] at h ⊢
    obtain ⟨payload, h1, h⟩ := except_bind_ok h
    obtain ⟨claim, h2, h⟩ := except_bind_ok h
    obtain ⟨envBytes, h3, h⟩ := except_bind_ok h
    obtain ⟨eqRaw, h4, h⟩ := except_bind_ok h
    obtain ⟨certText, h5, h⟩ := except_bind_ok h
    obtain ⟨equations, h6, h⟩ := except_bind_ok h
    obtain ⟨inp, h7, h⟩ := except_bind_ok h
    obtain ⟨_, h8, h⟩ := except_bind_ok h
    obtain ⟨rep, h9, h⟩ := except_bind_ok h
    obtain ⟨expectedCore, h10, h⟩ := except_bind_ok h
    obtain ⟨_, h11, h⟩ := except_bind_ok h
    obtain ⟨sc, -, h⟩ := except_bind_ok h
    cases h
    refine ⟨rep, ?_⟩
    simp only [bind, Except.bind, pure, Except.pure,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
    rfl
  | false =>
    simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hm2 : (mode == modeSuccinct) with
    | true =>
      simp only [hm2, ↓reduceIte] at h ⊢
      obtain ⟨m02, h1, h⟩ := except_bind_ok h
      obtain ⟨_, h2, h⟩ := except_bind_ok h
      obtain ⟨_, h3, h⟩ := except_bind_ok h
      obtain ⟨payload, h4, h⟩ := except_bind_ok h
      obtain ⟨_, h4b, h⟩ := except_bind_ok h
      obtain ⟨claim, h5, h⟩ := except_bind_ok h
      obtain ⟨roleTableAddr, h6, h⟩ := except_bind_ok h
      obtain ⟨envBytes, h7, h⟩ := except_bind_ok h
      obtain ⟨eqRaw, h8, h⟩ := except_bind_ok h
      obtain ⟨certText, h9, h⟩ := except_bind_ok h
      obtain ⟨equations, h10, h⟩ := except_bind_ok h
      obtain ⟨inp, h11, h⟩ := except_bind_ok h
      obtain ⟨_, h12, h⟩ := except_bind_ok h
      obtain ⟨rep, h13, h⟩ := except_bind_ok h
      obtain ⟨expectedCore, h14, h⟩ := except_bind_ok h
      obtain ⟨_, h15, h⟩ := except_bind_ok h
      obtain ⟨_, h16, h⟩ := except_bind_ok h
      obtain ⟨sc, -, h⟩ := except_bind_ok h
      cases h
      refine ⟨rep, ?_⟩
      simp only [bind, Except.bind, pure, Except.pure,
        h1, h2, h3, h4, h4b, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
      rfl
    | false =>
      simp only [hm2, Bool.false_eq_true, ↓reduceIte] at h
      cases h


/-- **`verifyExeBytesShaped` refines `verifyExeBytes`**: it only refuses more (adding
HOOK (a) shape enforcement and failing closed on `--bignat`). -/
theorem verifyExeBytesShaped_refines {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) :
    verifyExeBytes exeBytes extEnv? extEq? limits {} = .ok vs.verified :=
  verifyExeBytesShapedWith_refines h

/-- `verifyExeBytesShaped` fails closed on every `--bignat` executable. -/
theorem verifyExeBytesShaped_noBigNat {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok vs) :
    vs.verified.isBigNat = false :=
  verifyExeBytes_default_noBigNat (verifyExeBytesShaped_refines h)

/-- `verifyExeBytesShaped_sound_at` for `verifyExeBytesShapedWith shape`, at any shape decision `shape`. -/
theorem verifyExeBytesShapedWith_sound_at {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {shape : CompilePolicy → ExeKind → Nat → Recheck.Artifact → Except Err SrcShape.Cert}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShapedWith shape exeBytes extEnv? extEq? limits = .ok vs) :
    vs.verified.isBigNat = false ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      ((v.certMode = modeRecheck ∧ Payload.decode payloadBytes = .ok payload) ∨
       (v.certMode = modeSuccinct ∧ ∃ m02,
          decodeMode02Payload payloadBytes = .ok m02 ∧
          m02.certKind = .soundness ∧
          m02.proofBytes.isEmpty = true ∧
          Payload.decode m02.bundleBytes = .ok payload ∧
          m02.certLevel = payload.certLevel ∧
          v.mode02? = some m02 ∧
          v.coreHash? = some m02.coreHash ∧
          v.metrics? = some m02.metrics ∧
          v.claim.roleTable = some m02.roleTableAddr ∧
          IxCC.checkMode02Header m02 expectedCore v.claim.env m02.roleTableAddr v.claim.target v.layout
            (IxCC.computeQualityMetrics a expectedCore (policyTierOf v.claim.policy)) = true)) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkCertSeedClosure inp v.claim.target v.claim.policy certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy certText {} = true ∧
      verifyProgramAny cfg inp.program v.claim certText {} = true ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      shape v.claim.policy v.exeKind v.claim.abiArity a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) := by
  unfold verifyExeBytesShapedWith at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  have hext := except_mapError_ok hextM
  obtain ⟨mode, hmodeM, h⟩ := except_bind_ok h
  split at h
  · -- Mode 0x01 (`modeRecheck`)
    obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
    have hdec := except_mapError_ok hdecM
    obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
    have hclm := optionToExcept_ok hclmE
    obtain ⟨envBytes, -, h⟩ := except_bind_ok h
    obtain ⟨eqRaw, -, h⟩ := except_bind_ok h
    obtain ⟨certText, -, h⟩ := except_bind_ok h
    obtain ⟨equations, -, h⟩ := except_bind_ok h
    obtain ⟨inp, hing, h⟩ := except_bind_ok h
    obtain ⟨_, hIdU, h⟩ := except_bind_ok h
    have hIdCheck := requireBool_ok hIdU
    simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
    obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
    obtain ⟨rep, hsingleT, h⟩ := except_bind_ok h
    have hsingle := (verifyCertSinglePassTyped_sound hsingleT).1
    generalize rep.toRecheckArtifact = a at h hsingle
    obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
    obtain ⟨_, htrU, h⟩ := except_bind_ok h
    have htr := requireBool_ok htrU
    simp only [Bool.and_eq_true, beq_iff_eq] at htr
    obtain ⟨hcoreEq, hchk⟩ := htr
    obtain ⟨sc, hshape, h⟩ := except_bind_ok h
    cases h
    have har := verifyCertSinglePass_arity hsingle
    obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, hass, hvp, hImmRun, hBigNatRun, hRcRun, hPlain, hMachine⟩ :=
      verifyExePayload_body_sound_at hsingle hcore
    have hnoBn : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = false := by
      cases hb : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) with
      | false => rfl
      | true =>
        obtain ⟨-, cert, lib, _, -, hres, -⟩ := hBigNatRun hb
        obtain ⟨e, herr⟩ := resolveBigNatLib_empty_error cert
        rw [herr] at hres; cases hres
    rw [hcoreEq] at hext
    exact ⟨hnoBn, payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
      hext, .inl ⟨rfl, hdec⟩, hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
      hrel, hass, hvp, hchk, hshape, har, hImmRun hnoBn, hRcRun, hPlain, hMachine⟩
  · split at h
    · -- Mode 0x02 (`modeSuccinct`)
      obtain ⟨m02, hm02M, h⟩ := except_bind_ok h
      have hm02 := except_mapError_ok hm02M
      obtain ⟨_, hkindU, h⟩ := except_bind_ok h
      have hkindEq : m02.certKind = .soundness := by
        have hk := requireBool_ok hkindU
        cases hm : m02.certKind with
        | soundness => rfl
        | production => rw [hm] at hk; cases hk
      obtain ⟨_, hproofU, h⟩ := except_bind_ok h
      have hproofEmpty : m02.proofBytes.isEmpty = true := requireBool_ok hproofU
      obtain ⟨payload, hdecM, h⟩ := except_bind_ok h
      have hdec := except_mapError_ok hdecM
      obtain ⟨_, hlvU, h⟩ := except_bind_ok h
      have hlvEq : m02.certLevel = payload.certLevel := by
        have hlv := requireBool_ok hlvU
        cases h1 : m02.certLevel <;> cases h2 : payload.certLevel <;>
          rw [h1, h2] at hlv <;> first | rfl | cases hlv
      obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
      have hclm := optionToExcept_ok hclmE
      obtain ⟨roleTableAddr, hroleE, h⟩ := except_bind_ok h
      have hroleSome := optionToExcept_ok hroleE
      obtain ⟨envBytes, -, h⟩ := except_bind_ok h
      obtain ⟨eqRaw, -, h⟩ := except_bind_ok h
      obtain ⟨certText, -, h⟩ := except_bind_ok h
      obtain ⟨equations, -, h⟩ := except_bind_ok h
      obtain ⟨inp, hing, h⟩ := except_bind_ok h
      obtain ⟨_, hIdU, h⟩ := except_bind_ok h
      have hIdCheck := requireBool_ok hIdU
      simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
      obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
      obtain ⟨rep, hsingleT, h⟩ := except_bind_ok h
      have hsingle := (verifyCertSinglePassTyped_sound hsingleT).1
      generalize rep.toRecheckArtifact = a at h hsingle
      obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
      obtain ⟨_, htrU, h⟩ := except_bind_ok h
      have htr := requireBool_ok htrU
      simp only [Bool.and_eq_true, beq_iff_eq] at htr
      obtain ⟨hcoreEq, hchk⟩ := htr
      obtain ⟨_, hm02HdrU, h⟩ := except_bind_ok h
      have hm02Hdr := requireBool_ok hm02HdrU
      have hm02Parts := IxCC.checkMode02Header_ok hm02Hdr
      obtain ⟨sc, hshape, h⟩ := except_bind_ok h
      cases h
      have har := verifyCertSinglePass_arity hsingle
      obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, hass, hvp, hImmRun, hBigNatRun, hRcRun, hPlain, hMachine⟩ :=
        verifyExePayload_body_sound_at hsingle hcore
      have hnoBn : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = false := by
        cases hb : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) with
        | false => rfl
        | true =>
          obtain ⟨-, cert, lib, _, -, hres, -⟩ := hBigNatRun hb
          obtain ⟨e, herr⟩ := resolveBigNatLib_empty_error cert
          rw [herr] at hres; cases hres
      rw [hcoreEq] at hext
      have hmetEq : m02.metrics =
          IxCC.computeQualityMetrics a expectedCore (policyTierOf claim.policy) := hm02Parts.2.2.2.2.2
      have hroleEq : roleTableAddr = m02.roleTableAddr := hm02Parts.2.2.1.symm
      rw [hroleEq] at hroleSome hm02Hdr
      exact ⟨hnoBn, payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
        hext,
        .inr ⟨rfl, m02, hm02, hkindEq, hproofEmpty, hdec, hlvEq, rfl, rfl, congrArg some hmetEq.symm, hroleSome, hm02Hdr⟩,
        hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
        hrel, hass, hvp, hchk, hshape, har, hImmRun hnoBn, hRcRun, hPlain, hMachine⟩
    · cases h


/-- **End-to-end soundness of `verifyExeBytesShaped` at arbitrary kernel `limits`**:
gives every guarantee of `verifyExeBytes_sound` at `limits`, PLUS `vs.verified.isBigNat = false`,
exact root-0 arity equality, and `checkArtifactShape` acceptance on the exact replayed artifact `a`. -/
theorem verifyExeBytesShaped_sound_at {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) :
    vs.verified.isBigNat = false ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      ((v.certMode = modeRecheck ∧ Payload.decode payloadBytes = .ok payload) ∨
       (v.certMode = modeSuccinct ∧ ∃ m02,
          decodeMode02Payload payloadBytes = .ok m02 ∧
          m02.certKind = .soundness ∧
          m02.proofBytes.isEmpty = true ∧
          Payload.decode m02.bundleBytes = .ok payload ∧
          m02.certLevel = payload.certLevel ∧
          v.mode02? = some m02 ∧
          v.coreHash? = some m02.coreHash ∧
          v.metrics? = some m02.metrics ∧
          v.claim.roleTable = some m02.roleTableAddr ∧
          IxCC.checkMode02Header m02 expectedCore v.claim.env m02.roleTableAddr v.claim.target v.layout
            (IxCC.computeQualityMetrics a expectedCore (policyTierOf v.claim.policy)) = true)) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkCertSeedClosure inp v.claim.target v.claim.policy certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy certText {} = true ∧
      verifyProgramAny cfg inp.program v.claim certText {} = true ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShape v.claim.policy v.exeKind v.claim.abiArity a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) :=
  verifyExeBytesShapedWith_sound_at h

/-- Specialization of `verifyExeBytesShaped_sound_at` at `defaultLimits`. -/
theorem verifyExeBytesShaped_sound {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? Src.KernelFront.defaultLimits = .ok vs) :
    vs.verified.isBigNat = false ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      ((v.certMode = modeRecheck ∧ Payload.decode payloadBytes = .ok payload) ∨
       (v.certMode = modeSuccinct ∧ ∃ m02,
          decodeMode02Payload payloadBytes = .ok m02 ∧
          m02.certKind = .soundness ∧
          m02.proofBytes.isEmpty = true ∧
          Payload.decode m02.bundleBytes = .ok payload ∧
          m02.certLevel = payload.certLevel ∧
          v.mode02? = some m02 ∧
          v.coreHash? = some m02.coreHash ∧
          v.metrics? = some m02.metrics ∧
          v.claim.roleTable = some m02.roleTableAddr ∧
          IxCC.checkMode02Header m02 expectedCore v.claim.env m02.roleTableAddr v.claim.target v.layout
            (IxCC.computeQualityMetrics a expectedCore (policyTierOf v.claim.policy)) = true)) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkCertSeedClosure inp v.claim.target v.claim.policy certText
        Src.KernelFront.defaultLimits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy certText {} = true ∧
      verifyProgramAny cfg inp.program v.claim certText {} = true ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShape v.claim.policy v.exeKind v.claim.abiArity a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) :=
  verifyExeBytesShaped_sound_at h

/-- **End-to-end soundness of `verifyExeBytesShapedT` at arbitrary kernel `limits`**: every
guarantee of `verifyExeBytesShaped_sound_at`, with the trap-allowing `checkArtifactShapeT`
acceptance on the exact replayed artifact in place of `checkArtifactShape`. -/
theorem verifyExeBytesShapedT_sound_at {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShapedT exeBytes extEnv? extEq? limits = .ok vs) :
    vs.verified.isBigNat = false ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      ((v.certMode = modeRecheck ∧ Payload.decode payloadBytes = .ok payload) ∨
       (v.certMode = modeSuccinct ∧ ∃ m02,
          decodeMode02Payload payloadBytes = .ok m02 ∧
          m02.certKind = .soundness ∧
          m02.proofBytes.isEmpty = true ∧
          Payload.decode m02.bundleBytes = .ok payload ∧
          m02.certLevel = payload.certLevel ∧
          v.mode02? = some m02 ∧
          v.coreHash? = some m02.coreHash ∧
          v.metrics? = some m02.metrics ∧
          v.claim.roleTable = some m02.roleTableAddr ∧
          IxCC.checkMode02Header m02 expectedCore v.claim.env m02.roleTableAddr v.claim.target v.layout
            (IxCC.computeQualityMetrics a expectedCore (policyTierOf v.claim.policy)) = true)) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkCertSeedClosure inp v.claim.target v.claim.policy certText
        limits = .ok ⟨tc, cl⟩ ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs = .ok () ∧
      checkCertCanonicalRelevance cfg inp v.claim.policy certText = true ∧
      checkCertDefAsserts cfg inp v.claim.policy certText {} = true ∧
      verifyProgramAny cfg inp.program v.claim certText {} = true ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShapeT v.claim.policy v.exeKind v.claim.abiArity a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
          OptReplay.runOptRc cfg inp.program cert = .ok rcOptArt ∧
          rcOptArt.toRecheckArtifact = a)) ∧
      (v.exeKind = .plain →
        ∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
          Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (v.exeKind = .machine →
        let L : X86.Exe.Machine.Layout := { stack := v.layout.stack, region := v.layout.region }
        ∃ (root : Recheck.Root) (ce : X86.Exe.Machine.Certified L root.symbol a.object),
          Exe.buildMachine a L = .ok ⟨root, ce⟩ ∧ ce.checked.bytes = expectedCore) :=
  verifyExeBytesShapedWith_sound_at h

theorem checkArtifactGroundedWith_spec
    {gZ : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String IxCC.Correct.Abi}
    {gRc : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi}
    {gRcF : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi}
    {cfg : Recheck.Config} {inp : Recheck.Input}
    {policy : CompilePolicy} {target : Ixon.Address} {kind : ExeKind}
    {certText : String} {a : Recheck.Artifact} {sc : SrcShape.Cert} {abi : IxCC.Correct.Abi}
    (hg : checkArtifactGroundedWith gZ gRc gRcF cfg inp policy target kind certText a sc = .ok abi) :
    kind = .plain ∧
    BigNatReplay.isBigNatCertText certText = false ∧
    ((policy = .immortal ∨ policy = .zeroRc) →
      OptReplay.isRcOptCertText certText = false ∧
      ((OptReplay.isOptCertText certText = false ∧
        ∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
          gZ inp cert a sc target = .ok abi) ∨
      (OptReplay.isOptCertText certText = true ∧
        ∃ cert, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
          gZ inp cert.base a sc target = .ok abi))) ∧
    (policy = .plainRc →
      (OptReplay.isRcOptCertText certText = false ∧
        OptReplay.isOptCertText certText = false ∧
        ∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          gRc inp cert rcArt sc target = .ok abi) ∨
      (OptReplay.isRcOptCertText certText = true ∧
        ∃ cert front, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
          Recheck.RcReplay.runFrontUnified cfg inp.program cert.rc = .ok front ∧
          gRcF inp cert.rc front sc target = .ok abi)) := by
  unfold checkArtifactGroundedWith at hg
  cases kind with
  | machine => cases hg
  | bytes => cases hg
  | plain =>
    dsimp only at hg
    cases hbn : BigNatReplay.isBigNatCertText certText with
    | true => simp [hbn, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
    | false =>
      simp only [hbn, Bool.false_eq_true, ↓reduceIte] at hg
      refine ⟨rfl, rfl, ?_, ?_⟩
      · intro hpol
        cases policy with
        | plainRc => rcases hpol with h | h <;> cases h
        | immortal | zeroRc =>
          dsimp only at hg
          cases hopt2 : OptReplay.isRcOptCertText certText with
          | true => simp [hopt2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
          | false =>
            simp only [hopt2, Bool.false_eq_true, ↓reduceIte] at hg
            refine ⟨rfl, ?_⟩
            cases hopt1 : OptReplay.isOptCertText certText with
            | true =>
              simp only [hopt1, ↓reduceIte] at hg
              obtain ⟨cert, hcertM, hg⟩ := except_bind_ok hg
              have hcert := except_mapError_ok hcertM
              cases hgs : gZ inp cert.base a sc target with
              | error e => rw [hgs] at hg; cases hg
              | ok abi' =>
                rw [hgs] at hg
                cases hg
                exact .inr ⟨rfl, cert, hcert, hgs⟩
            | false =>
              simp only [hopt1, Bool.false_eq_true, ↓reduceIte] at hg
              obtain ⟨cert, hcertM, hg⟩ := except_bind_ok hg
              have hcert := except_mapError_ok hcertM
              cases hgs : gZ inp cert a sc target with
              | error e => rw [hgs] at hg; cases hg
              | ok abi' =>
                rw [hgs] at hg
                cases hg
                exact .inl ⟨rfl, cert, hcert, hgs⟩
      · intro hpol
        subst hpol
        dsimp only at hg
        cases hopt2 : OptReplay.isRcOptCertText certText with
        | true =>
          simp only [hopt2, ↓reduceIte] at hg
          obtain ⟨cert, hcertM, hg⟩ := except_bind_ok hg
          have hcert := except_mapError_ok hcertM
          obtain ⟨front, hfront, hg⟩ := except_bind_ok hg
          cases hgs : gRcF inp cert.rc front sc target with
          | error e => rw [hgs] at hg; cases hg
          | ok abi' =>
            rw [hgs] at hg
            cases hg
            exact .inr ⟨rfl, cert, front, hcert, hfront, hgs⟩
        | false =>
          simp only [hopt2, Bool.false_eq_true, ↓reduceIte] at hg
          cases hopt1 : OptReplay.isOptCertText certText with
          | true => simp [hopt1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hg
          | false =>
            simp only [hopt1, Bool.false_eq_true, ↓reduceIte] at hg
            obtain ⟨cert, hcertM, hg⟩ := except_bind_ok hg
            have hcert := except_mapError_ok hcertM
            obtain ⟨rcArt, hrun, hg⟩ := except_bind_ok hg
            cases hgs : gRc inp cert rcArt sc target with
            | error e => rw [hgs] at hg; cases hg
            | ok abi' =>
              rw [hgs] at hg
              cases hg
              exact .inl ⟨rfl, rfl, cert, rcArt, hcert, hrun, hgs⟩

private theorem verifyCertSinglePass_nonOpt_immortal
    {cfg : Recheck.Config} {inp : Recheck.Input} {claim : CompileClaim}
    {certText : String} {limits : Ix.Kernel.Admission.Limits} {a : Recheck.Artifact}
    (hsingle : verifyCertSinglePass cfg inp claim certText limits {} = .ok a)
    (hpol : claim.policy = .immortal ∨ claim.policy = .zeroRc)
    (hnoBn : BigNatReplay.isBigNatCertText certText = false)
    (hnoOpt : OptReplay.isOptCertText certText = false) :
    ∃ cert, Recheck.Cert.ofText certText = .ok cert ∧ Recheck.run cfg inp.program cert = .ok a := by
  unfold verifyCertSinglePass at hsingle
  rcases hpol with hp | hp
  · rw [hp] at hsingle
    simp only [hnoBn, hnoOpt, Bool.false_eq_true, ↓reduceIte] at hsingle
    obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨a', hrun, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    cases hsingle
    exact ⟨cert, except_mapError_ok hcertM, hrun⟩
  · rw [hp] at hsingle
    simp only [hnoOpt, Bool.false_eq_true, ↓reduceIte] at hsingle
    obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨a', hrunW, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    cases hsingle
    exact ⟨cert, except_mapError_ok hcertM, (Recheck.runWithContracts_parts hrunW).1⟩

private theorem verifyCertSinglePass_nonOpt_plainRc
    {cfg : Recheck.Config} {inp : Recheck.Input} {claim : CompileClaim}
    {certText : String} {limits : Ix.Kernel.Admission.Limits} {a : Recheck.Artifact}
    (hsingle : verifyCertSinglePass cfg inp claim certText limits {} = .ok a)
    (hpol : claim.policy = .plainRc)
    (hnoOpt : OptReplay.isRcOptCertText certText = false) :
    ∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
      Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
      rcArt.toRecheckArtifact cert = .ok a := by
  unfold verifyCertSinglePass at hsingle
  rw [hpol] at hsingle
  simp only [hnoOpt, Bool.false_eq_true, ↓reduceIte] at hsingle
  obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨rcArt, hrun, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨a', hto, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
  cases hsingle
  exact ⟨cert, rcArt, except_mapError_ok hcertM, hrun, hto⟩

/-- A plain-RC `--opt` certificate accepted by `verifyCertSinglePass` was replayed by
`runOptRc`, and the returned artifact is that replay's `toRecheckArtifact`. -/
private theorem verifyCertSinglePass_opt_plainRc
    {cfg : Recheck.Config} {inp : Recheck.Input} {claim : CompileClaim}
    {certText : String} {limits : Ix.Kernel.Admission.Limits} {a : Recheck.Artifact}
    (hsingle : verifyCertSinglePass cfg inp claim certText limits {} = .ok a)
    (hpol : claim.policy = .plainRc)
    (hopt : OptReplay.isRcOptCertText certText = true) :
    ∃ cert optArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
      OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
      optArt.toRecheckArtifact = a := by
  unfold verifyCertSinglePass at hsingle
  rw [hpol] at hsingle
  simp only [hopt, ↓reduceIte] at hsingle
  obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨optArt, hrun, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
  obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
  cases hsingle
  exact ⟨cert, optArt, except_mapError_ok hcertM, hrun, rfl⟩

/-- An immortal / zero-RC `--opt` certificate accepted by `verifyCertSinglePass` was replayed by
`runOpt` (through `runOptWithContracts` under zero-RC), and the returned artifact is that
replay's `toRecheckArtifact`. -/
private theorem verifyCertSinglePass_opt_immortal
    {cfg : Recheck.Config} {inp : Recheck.Input} {claim : CompileClaim}
    {certText : String} {limits : Ix.Kernel.Admission.Limits} {a : Recheck.Artifact}
    (hsingle : verifyCertSinglePass cfg inp claim certText limits {} = .ok a)
    (hpol : claim.policy = .immortal ∨ claim.policy = .zeroRc)
    (hnoBn : BigNatReplay.isBigNatCertText certText = false)
    (hopt : OptReplay.isOptCertText certText = true) :
    ∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
      OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
      optArt.toRecheckArtifact = a := by
  unfold verifyCertSinglePass at hsingle
  rcases hpol with hp | hp
  · rw [hp] at hsingle
    simp only [hnoBn, hopt, Bool.false_eq_true, ↓reduceIte] at hsingle
    obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨optArt, hrun, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    cases hsingle
    exact ⟨cert, optArt, except_mapError_ok hcertM, hrun, rfl⟩
  · rw [hp] at hsingle
    simp only [hopt, ↓reduceIte] at hsingle
    obtain ⟨cert, hcertM, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨optArt, hrunW, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    obtain ⟨_, -, hsingle⟩ := except_bind_ok hsingle
    cases hsingle
    exact ⟨cert, optArt, except_mapError_ok hcertM,
      (OptReplay.runOptWithContracts_parts hrunW).1, rfl⟩

/-- **End-to-end soundness of `verifyExeBytesGroundedWith` at arbitrary kernel `limits`**:
gives a plain, non-BigNat certified executable with exact trailer verification, HOOK (a)
`shape`, AND HOOK (b) on the exact replayed artifact and shape certificate: `gZ` after
`Recheck.run` (zero-RC / immortal), `gRc` after `RcReplay.runUnified` (plain-RC), `gZ` on the
base certificate after `OptReplay.runOpt` (zero-RC / immortal `--opt`), or `gRcF` on the RC part
of the certificate and the front of `OptReplay.runOptRc` (plain-RC `--opt`). -/
theorem verifyExeBytesGroundedWith_sound
    {shape : CompilePolicy → ExeKind → Nat → Recheck.Artifact → Except Err SrcShape.Cert}
    {gZ : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String IxCC.Correct.Abi}
    {gRc : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi}
    {gRcF : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi}
    {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : VerifiedExeGrounded}
    (h : verifyExeBytesGroundedWith shape gZ gRc gRcF exeBytes extEnv? extEq? limits = .ok vg) :
    vg.verified.isBigNat = false ∧
    vg.verified.exeKind = .plain ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (_ : CompileClaim.ClosureAccepted inp vg.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      shape v.claim.policy .plain v.claim.abiArity a = .ok vg.shapeCert ∧
      (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
            Recheck.run cfg inp.program cert = .ok a ∧
            gZ inp cert a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
            Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
            rcArt.toRecheckArtifact cert = .ok a ∧
            gRc inp cert rcArt vg.shapeCert v.claim.target = .ok vg.abi) ∨
       ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
            OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            gZ inp cert.base a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert optArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
            OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            gRcF inp cert.rc optArt.front vg.shapeCert
              v.claim.target = .ok vg.abi)) := by
  unfold verifyExeBytesGroundedWith at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  have hext := except_mapError_ok hextM
  obtain ⟨mode, -, h⟩ := except_bind_ok h
  split at h
  · -- Mode 0x01
    obtain ⟨payload, -, h⟩ := except_bind_ok h
    obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
    have hclm := optionToExcept_ok hclmE
    obtain ⟨envBytes, -, h⟩ := except_bind_ok h
    obtain ⟨eqRaw, -, h⟩ := except_bind_ok h
    obtain ⟨certText, -, h⟩ := except_bind_ok h
    obtain ⟨equations, -, h⟩ := except_bind_ok h
    obtain ⟨inp, hing, h⟩ := except_bind_ok h
    obtain ⟨_, hIdU, h⟩ := except_bind_ok h
    have hIdCheck := requireBool_ok hIdU
    simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
    obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
    obtain ⟨rep, hsingleT, h⟩ := except_bind_ok h
    have hsingle := (verifyCertSinglePassTyped_sound hsingleT).1
    generalize rep.toRecheckArtifact = a at h hsingle
    obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
    obtain ⟨_, htrU, h⟩ := except_bind_ok h
    have htr := requireBool_ok htrU
    simp only [Bool.and_eq_true, beq_iff_eq] at htr
    obtain ⟨hcoreEq, hchk⟩ := htr
    obtain ⟨sc, hshape, h⟩ := except_bind_ok h
    obtain ⟨abi, hground, h⟩ := except_bind_ok h
    cases h
    obtain ⟨hkind, hnoBnText, hGImm, hGRc⟩ := checkArtifactGroundedWith_spec hground
    have hnoBn : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = false := by
      rw [hnoBnText, Bool.and_false]
    obtain ⟨tc, cl, -, -, -, -, -, -, -, -, -, -, hPlain, -⟩ :=
      verifyExePayload_body_sound_at hsingle hcore
    rw [hcoreEq] at hext
    rw [hkind] at hshape
    refine ⟨hnoBn, hkind, payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
      hext, hclm, hing, henvRoot, hroleAddr, hchk, hshape, hPlain hkind, ?_⟩
    cases hpol : claim.policy with
    | immortal =>
      rcases hGImm (.inl hpol) with ⟨-, ⟨hnoOpt1, cert, hcert, hgs⟩ | ⟨hopt1, cert, hcert, hgs⟩⟩
      · obtain ⟨cert', hcert', hrun⟩ := verifyCertSinglePass_nonOpt_immortal hsingle (.inl hpol) hnoBnText hnoOpt1
        rw [hcert] at hcert'; cases hcert'
        exact .inl ⟨.inl rfl, cert, hcert, hrun, hgs⟩
      · obtain ⟨cert', optArt, hcert', hrun, hto⟩ :=
          verifyCertSinglePass_opt_immortal hsingle (.inl hpol) hnoBnText hopt1
        rw [hcert] at hcert'; cases hcert'
        exact .inr (.inr (.inl ⟨.inl rfl, cert, optArt, hcert, hrun, hto, hgs⟩))
    | zeroRc =>
      rcases hGImm (.inr hpol) with ⟨-, ⟨hnoOpt1, cert, hcert, hgs⟩ | ⟨hopt1, cert, hcert, hgs⟩⟩
      · obtain ⟨cert', hcert', hrun⟩ := verifyCertSinglePass_nonOpt_immortal hsingle (.inr hpol) hnoBnText hnoOpt1
        rw [hcert] at hcert'; cases hcert'
        exact .inl ⟨.inr rfl, cert, hcert, hrun, hgs⟩
      · obtain ⟨cert', optArt, hcert', hrun, hto⟩ :=
          verifyCertSinglePass_opt_immortal hsingle (.inr hpol) hnoBnText hopt1
        rw [hcert] at hcert'; cases hcert'
        exact .inr (.inr (.inl ⟨.inr rfl, cert, optArt, hcert, hrun, hto, hgs⟩))
    | plainRc =>
      rcases hGRc hpol with ⟨hnoOpt2, -, cert, rcArt, hcert, hrun, hgs⟩ | ⟨hopt2, cert, front, hcert, hfront, hgs⟩
      · obtain ⟨cert', rcArt', hcert', hrun', hto⟩ := verifyCertSinglePass_nonOpt_plainRc hsingle hpol hnoOpt2
        rw [hcert] at hcert'; cases hcert'
        rw [hrun] at hrun'; cases hrun'
        exact .inr (.inl ⟨rfl, cert, rcArt, hcert, hrun, hto, hgs⟩)
      · obtain ⟨cert', optArt, hcert', hrun, hto⟩ := verifyCertSinglePass_opt_plainRc hsingle hpol hopt2
        rw [hcert] at hcert'; cases hcert'
        have hfront' := (OptReplay.runOptRc_parts hrun).1
        rw [hfront] at hfront'; cases hfront'
        exact .inr (.inr (.inr ⟨rfl, cert, optArt, hcert, hrun, hto, hgs⟩))
  · split at h
    · -- Mode 0x02
      obtain ⟨m02, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨payload, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
      have hclm := optionToExcept_ok hclmE
      obtain ⟨roleTableAddr, -, h⟩ := except_bind_ok h
      obtain ⟨envBytes, -, h⟩ := except_bind_ok h
      obtain ⟨eqRaw, -, h⟩ := except_bind_ok h
      obtain ⟨certText, -, h⟩ := except_bind_ok h
      obtain ⟨equations, -, h⟩ := except_bind_ok h
      obtain ⟨inp, hing, h⟩ := except_bind_ok h
      obtain ⟨_, hIdU, h⟩ := except_bind_ok h
      have hIdCheck := requireBool_ok hIdU
      simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
      obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
      obtain ⟨rep, hsingleT, h⟩ := except_bind_ok h
      have hsingle := (verifyCertSinglePassTyped_sound hsingleT).1
      generalize rep.toRecheckArtifact = a at h hsingle
      obtain ⟨expectedCore, hcore, h⟩ := except_bind_ok h
      obtain ⟨_, htrU, h⟩ := except_bind_ok h
      have htr := requireBool_ok htrU
      simp only [Bool.and_eq_true, beq_iff_eq] at htr
      obtain ⟨hcoreEq, hchk⟩ := htr
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨sc, hshape, h⟩ := except_bind_ok h
      obtain ⟨abi, hground, h⟩ := except_bind_ok h
      cases h
      obtain ⟨hkind, hnoBnText, hGImm, hGRc⟩ := checkArtifactGroundedWith_spec hground
      have hnoBn : ((claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText) = false := by
        rw [hnoBnText, Bool.and_false]
      obtain ⟨tc, cl, -, -, -, -, -, -, -, -, -, -, hPlain, -⟩ :=
        verifyExePayload_body_sound_at hsingle hcore
      rw [hcoreEq] at hext
      rw [hkind] at hshape
      refine ⟨hnoBn, hkind, payloadBytes, payload, envBytes, equations, certText, inp, tc, cl, a, expectedCore,
        hext, hclm, hing, henvRoot, hroleAddr, hchk, hshape, hPlain hkind, ?_⟩
      cases hpol : claim.policy with
      | immortal =>
        rcases hGImm (.inl hpol) with ⟨-, ⟨hnoOpt1, cert, hcert, hgs⟩ | ⟨hopt1, cert, hcert, hgs⟩⟩
        · obtain ⟨cert', hcert', hrun⟩ := verifyCertSinglePass_nonOpt_immortal hsingle (.inl hpol) hnoBnText hnoOpt1
          rw [hcert] at hcert'; cases hcert'
          exact .inl ⟨.inl rfl, cert, hcert, hrun, hgs⟩
        · obtain ⟨cert', optArt, hcert', hrun, hto⟩ :=
            verifyCertSinglePass_opt_immortal hsingle (.inl hpol) hnoBnText hopt1
          rw [hcert] at hcert'; cases hcert'
          exact .inr (.inr (.inl ⟨.inl rfl, cert, optArt, hcert, hrun, hto, hgs⟩))
      | zeroRc =>
        rcases hGImm (.inr hpol) with ⟨-, ⟨hnoOpt1, cert, hcert, hgs⟩ | ⟨hopt1, cert, hcert, hgs⟩⟩
        · obtain ⟨cert', hcert', hrun⟩ := verifyCertSinglePass_nonOpt_immortal hsingle (.inr hpol) hnoBnText hnoOpt1
          rw [hcert] at hcert'; cases hcert'
          exact .inl ⟨.inr rfl, cert, hcert, hrun, hgs⟩
        · obtain ⟨cert', optArt, hcert', hrun, hto⟩ :=
            verifyCertSinglePass_opt_immortal hsingle (.inr hpol) hnoBnText hopt1
          rw [hcert] at hcert'; cases hcert'
          exact .inr (.inr (.inl ⟨.inr rfl, cert, optArt, hcert, hrun, hto, hgs⟩))
      | plainRc =>
        rcases hGRc hpol with ⟨hnoOpt2, -, cert, rcArt, hcert, hrun, hgs⟩ | ⟨hopt2, cert, front, hcert, hfront, hgs⟩
        · obtain ⟨cert', rcArt', hcert', hrun', hto⟩ := verifyCertSinglePass_nonOpt_plainRc hsingle hpol hnoOpt2
          rw [hcert] at hcert'; cases hcert'
          rw [hrun] at hrun'; cases hrun'
          exact .inr (.inl ⟨rfl, cert, rcArt, hcert, hrun, hto, hgs⟩)
        · obtain ⟨cert', optArt, hcert', hrun, hto⟩ := verifyCertSinglePass_opt_plainRc hsingle hpol hopt2
          rw [hcert] at hcert'; cases hcert'
          have hfront' := (OptReplay.runOptRc_parts hrun).1
          rw [hfront] at hfront'; cases hfront'
          exact .inr (.inr (.inr ⟨rfl, cert, optArt, hcert, hrun, hto, hgs⟩))
    · cases h

/-- **End-to-end soundness of `verifyExeBytesGrounded`**: `verifyExeBytesGroundedWith_sound` at
`checkArtifactShape` and the scalar grounding decisions. -/
theorem verifyExeBytesGrounded_sound {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : VerifiedExeGrounded}
    (h : verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg) :
    vg.verified.isBigNat = false ∧
    vg.verified.exeKind = .plain ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (_ : CompileClaim.ClosureAccepted inp vg.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShape v.claim.policy .plain v.claim.abiArity a = .ok vg.shapeCert ∧
      (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
            Recheck.run cfg inp.program cert = .ok a ∧
            IxCC.Correct.groundShapeCheck inp cert a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
            Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
            rcArt.toRecheckArtifact cert = .ok a ∧
            IxCC.Correct.groundShapeCheckRc inp cert rcArt vg.shapeCert v.claim.target = .ok vg.abi) ∨
       ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
            OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            IxCC.Correct.groundShapeCheck inp cert.base a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert optArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
            OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            IxCC.Correct.groundShapeCheckRcFront inp cert.rc optArt.front vg.shapeCert
              v.claim.target = .ok vg.abi)) :=
  verifyExeBytesGroundedWith_sound h

/-- **End-to-end soundness of the array route's grounded verifier `verifyExeBytesGroundedT`** at
arbitrary kernel `limits`: as `verifyExeBytesGrounded_sound`, with the trap-allowing shape check
`checkArtifactShapeT` and the array grounding decisions (`groundShapeCheckA` on the four
immortal / zero-RC artifacts, `groundShapeCheckRcFrontA` on the plain-RC fronts). -/
theorem verifyExeBytesGroundedT_sound {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : VerifiedExeGrounded}
    (h : verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg) :
    vg.verified.isBigNat = false ∧
    vg.verified.exeKind = .plain ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (_ : CompileClaim.ClosureAccepted inp vg.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShapeT v.claim.policy .plain v.claim.abiArity a = .ok vg.shapeCert ∧
      (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert, Recheck.Cert.ofText certText = .ok cert ∧
            Recheck.run cfg inp.program cert = .ok a ∧
            IxCC.Correct.groundShapeCheckA inp cert a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert rcArt, Recheck.RcReplay.Cert.ofText certText = .ok cert ∧
            Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
            rcArt.toRecheckArtifact cert = .ok a ∧
            IxCC.Correct.groundShapeCheckRcFrontA inp cert rcArt.front vg.shapeCert v.claim.target = .ok vg.abi) ∨
       ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert optArt, OptReplay.OptReplayCert.ofText certText = .ok cert ∧
            OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            IxCC.Correct.groundShapeCheckA inp cert.base a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert optArt, OptReplay.RcOptReplayCert.ofText certText = .ok cert ∧
            OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            IxCC.Correct.groundShapeCheckRcFrontA inp cert.rc optArt.front vg.shapeCert
              v.claim.target = .ok vg.abi)) :=
  verifyExeBytesGroundedWith_sound h

/-- **`checkArtifactShapeBytes` eliminates the stuck-source escape**: whenever
`checkArtifactShapeBytes a = .ok sc`, `a.front` passes `SrcShape.certOkT` and `byteRootOkT`, so
`¬ ByteSourceStuck` holds for every input byte list `bs`. -/
theorem checkArtifactShapeBytes_notStuck {a : Recheck.Artifact} {sc : SrcShape.Cert}
    (h : checkArtifactShapeBytes a = .ok sc) :
    ∃ (r0 : Recheck.Root) (ids : Exe.ByteArrayIds),
      a.roots.head? = some r0 ∧
      Exe.rootByteArrayIds? a.src r0 = some ids ∧
      SrcShape.certOkT a.src sc = true ∧
      SrcShape.byteRootOkT a.front sc ids = true ∧
      ∀ pArr pList bs, ¬ Exe.Bytes.ByteSourceStuck a.front.src a.front.checked a.front.view ids pArr pList bs := by
  unfold checkArtifactShapeBytes at h
  obtain ⟨r0, hr0E, h⟩ := except_bind_ok h
  have hr0 := optionToExcept_ok hr0E
  obtain ⟨ids, hidsE, h⟩ := except_bind_ok h
  have hids := optionToExcept_ok hidsE
  dsimp only at h
  split at h
  · rename_i hcT
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp only [Bool.and_eq_true] at hcT
    exact ⟨r0, ids, hr0, hids, hcT.1.2, hcT.2,
      SrcShape.byteNotStuck_of_byteRootOkT hcT.1.2 hcT.2⟩
  · split at h
    · rename_i hc
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      exact ⟨r0, ids, hr0, hids, hc.1.2, hc.2,
        SrcShape.byteNotStuck_of_byteRootOkT hc.1.2 hc.2⟩
    · split at h
      · cases h
      · split at h <;> cases h

/-- Unpacks a successful `checkArtifactGroundedBytes` check into non-BigNat, root 0 `ByteArrayIds`,
extracted relevance annotation, and `IxCC.Correct.groundShapeCheckStdinA = .ok abi`. -/
theorem checkArtifactGroundedBytes_spec {inp : Recheck.Input} {policy : CompilePolicy}
    {target : Ixon.Address} {certText : String} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    {abi : IxCC.Correct.Abi}
    (h : checkArtifactGroundedBytes inp policy target certText a sc = .ok abi) :
    BigNatReplay.isBigNatCertText certText = false ∧
    ∃ (r0 : Recheck.Root) (ids : Exe.ByteArrayIds) (ann : Src.Relevance.Ann),
      a.roots.head? = some r0 ∧
      Exe.rootByteArrayIds? a.src r0 = some ids ∧
      relevanceOfCertText policy certText = .ok ann ∧
      IxCC.Correct.groundShapeCheckStdinA inp.kernel a.src a.checked ann (a.front.view 0) ids sc target =
        .ok abi := by
  unfold checkArtifactGroundedBytes at h
  cases hbn : BigNatReplay.isBigNatCertText certText with
  | true =>
    simp only [hbn, ↓reduceIte] at h
    cases h
  | false =>
    simp only [hbn, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r0, hr0E, h⟩ := except_bind_ok h
    have hr0 := optionToExcept_ok hr0E
    obtain ⟨ids, hidsE, h⟩ := except_bind_ok h
    have hids := optionToExcept_ok hidsE
    obtain ⟨ann, hann, h⟩ := except_bind_ok h
    cases hgs : IxCC.Correct.groundShapeCheckStdinA inp.kernel a.src a.checked ann (a.front.view 0) ids sc target with
    | error _ => rw [hgs] at h; cases h
    | ok abi' =>
      rw [hgs] at h
      cases h
      exact ⟨rfl, r0, ids, ann, hr0, hids, hann, hgs⟩

/-- **End-to-end soundness of `verifyExeBytesGroundedBytes` at arbitrary kernel `limits`**
(Mode `0x01` and Mode `0x02`, across all four certified `--stdin` replay paths: zero-RC/immortal,
plain-RC, zero-RC `--opt`, and plain-RC `--opt`, both cons-list and native-array layouts):
matching `verifyExeBytesGrounded_sound`, gives exact trailer verification (`checkTrailer`),
`StdinReplayAccepted` (`KF-4` seed-closure, canonical relevance, replay), `Exe.buildBytesFor`,
HOOK (a) `checkArtifactShapeBytes`, AND HOOK (b) `groundShapeCheckStdinA`. -/
theorem verifyExeBytesGroundedBytes_sound {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : VerifiedExeGrounded}
    (h : verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) :
    vg.verified.isBigNat = false ∧
    vg.verified.exeKind = .bytes ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (equations : Lean.Json) (certText : String) (inp : Recheck.Input)
      (a : Recheck.Artifact) (r0 : Recheck.Root) (ids : Exe.ByteArrayIds)
      (ann : Src.Relevance.Ann) (inpExe : X86.Exe.Input)
      (ce : X86.Exe.Bytes.Certified inpExe),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      v.coreSize = ce.checked.bytes.size ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingress envBytes equations
        (CompileClaim.selectTargetRoots selCfg equations v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      StdinReplayAccepted cfg inp v.claim certText a limits ∧
      Exe.buildBytesFor a v.layout (allowArr := v.claim.policy == .plainRc) = .ok ⟨inpExe, ce⟩ ∧
      checkTrailer ce.checked.bytes payloadBytes exeBytes = true ∧
      checkArtifactShapeBytes a = .ok vg.shapeCert ∧
      a.roots.head? = some r0 ∧
      Exe.rootByteArrayIds? a.src r0 = some ids ∧
      relevanceOfCertText v.claim.policy certText = .ok ann ∧
      IxCC.Correct.groundShapeCheckStdinA inp.kernel a.src a.checked ann (a.front.view 0)
        ids vg.shapeCert v.claim.target = .ok vg.abi := by
  unfold verifyExeBytesGroundedBytes at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := except_bind_ok h
  have hext := except_mapError_ok hextM
  obtain ⟨mode, -, h⟩ := except_bind_ok h
  cases hm1 : (mode == modeRecheck) with
  | true =>
    simp only [hm1, ↓reduceIte] at h
    obtain ⟨payload, -, h⟩ := except_bind_ok h
    obtain ⟨_, hkindU, h⟩ := except_bind_ok h
    have hkind : payload.exeKind = .bytes := by
      have hk := requireBool_ok hkindU
      cases hk' : payload.exeKind with
      | bytes => rfl
      | plain => rw [hk'] at hk; cases hk
      | machine => rw [hk'] at hk; cases hk
    obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
    have hclm := optionToExcept_ok hclmE
    obtain ⟨envBytes, -, h⟩ := except_bind_ok h
    obtain ⟨eqRaw, -, h⟩ := except_bind_ok h
    obtain ⟨certText, -, h⟩ := except_bind_ok h
    obtain ⟨equations, -, h⟩ := except_bind_ok h
    obtain ⟨inp, hing, h⟩ := except_bind_ok h
    obtain ⟨_, hIdU, h⟩ := except_bind_ok h
    have hIdCheck := requireBool_ok hIdU
    simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
    obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
    obtain ⟨a, hsingle, h⟩ := except_bind_ok h
    obtain ⟨⟨inpExe, ce⟩, hbuild, h⟩ := except_bind_ok h
    obtain ⟨_, htrU, h⟩ := except_bind_ok h
    have htr := requireBool_ok htrU
    simp only [Bool.and_eq_true, beq_iff_eq] at htr
    obtain ⟨hcoreEq, hchk⟩ := htr
    obtain ⟨sc, hshape, h⟩ := except_bind_ok h
    obtain ⟨abi, hground, h⟩ := except_bind_ok h
    cases h
    obtain ⟨-, r0, ids, ann, hr0, hids, hann, hgs⟩ := checkArtifactGroundedBytes_spec hground
    rw [hcoreEq] at hext
    exact ⟨rfl, hkind, payloadBytes, payload, envBytes, equations, certText, inp, a, r0, ids, ann,
      inpExe, ce, hext, rfl, hclm, hing, henvRoot, hroleAddr,
      verifyCertSinglePassBytes_sound hsingle, hbuild, hchk, hshape, hr0, hids, hann, hgs⟩
  | false =>
    simp only [hm1, Bool.false_eq_true, ↓reduceIte] at h
    cases hm2 : (mode == modeSuccinct) with
    | true =>
      simp only [hm2, ↓reduceIte] at h
      obtain ⟨m02, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨payload, -, h⟩ := except_bind_ok h
      obtain ⟨_, hkindU, h⟩ := except_bind_ok h
      have hkind : payload.exeKind = .bytes := by
        have hk := requireBool_ok hkindU
        cases hk' : payload.exeKind with
        | bytes => rfl
        | plain => rw [hk'] at hk; cases hk
        | machine => rw [hk'] at hk; cases hk
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨claim, hclmE, h⟩ := except_bind_ok h
      have hclm := optionToExcept_ok hclmE
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨envBytes, -, h⟩ := except_bind_ok h
      obtain ⟨eqRaw, -, h⟩ := except_bind_ok h
      obtain ⟨certText, -, h⟩ := except_bind_ok h
      obtain ⟨equations, -, h⟩ := except_bind_ok h
      obtain ⟨inp, hing, h⟩ := except_bind_ok h
      obtain ⟨_, hIdU, h⟩ := except_bind_ok h
      have hIdCheck := requireBool_ok hIdU
      simp only [Bool.and_eq_true, beq_iff_eq] at hIdCheck
      obtain ⟨henvRoot, hroleAddr⟩ := hIdCheck
      obtain ⟨a, hsingle, h⟩ := except_bind_ok h
      obtain ⟨⟨inpExe, ce⟩, hbuild, h⟩ := except_bind_ok h
      obtain ⟨_, htrU, h⟩ := except_bind_ok h
      have htr := requireBool_ok htrU
      simp only [Bool.and_eq_true, beq_iff_eq] at htr
      obtain ⟨hcoreEq, hchk⟩ := htr
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨sc, hshape, h⟩ := except_bind_ok h
      obtain ⟨abi, hground, h⟩ := except_bind_ok h
      cases h
      obtain ⟨-, r0, ids, ann, hr0, hids, hann, hgs⟩ := checkArtifactGroundedBytes_spec hground
      rw [hcoreEq] at hext
      exact ⟨rfl, hkind, payloadBytes, payload, envBytes, equations, certText, inp, a, r0, ids, ann,
        inpExe, ce, hext, rfl, hclm, hing, henvRoot, hroleAddr,
        verifyCertSinglePassBytes_sound hsingle, hbuild, hchk, hshape, hr0, hids, hann, hgs⟩
    | false =>
      simp only [hm2, Bool.false_eq_true, ↓reduceIte] at h
      cases h

end IxCC.Exe.Cert
