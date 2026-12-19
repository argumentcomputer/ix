import IxCC.Exe.Cert.Proof
import IxCC.Shape.Src.Hook
import IxCC.Shape.Src.Tree
import IxCC.Shape.Src.Produce
import IxCC.Shape.Src.ProduceT
import IxCC.Shape.Src.ByteCheckT
import IxCC.Shape.Codec
import IxCC.Ground.Pipeline
import IxCC.Ground.ExtRead
import IxCC.Exe.CertTrapFree
import IxCC.Ground.StrRead

/-! # HOOK (a) Shape & HOOK (b) Grounding Enforcement for `.ix.cert` Executables (`IxCC.Exe.CertShaped`)

Strengthens `IxCC.Exe.Cert.verifyExeBytes` with production HOOK (a) shape verification
(`checkArtifactShape`, `checkAllRootsShape`, `verifyExeBytesShaped`) and production
HOOK (b) kernel-meaning grounding verification (`checkArtifactGroundedRc`,
`verifyExeBytesGrounded`) without modifying `verifyExeBytes` or
introducing an import cycle with `IxCC.Shape.Progress`:

- `checkArtifactShape` / `checkAllRootsShape`: verifies the untrusted shape producer's
  certificate on the replayed `Recheck.Artifact` via `SrcShape.certOk` and `SrcShape.rootOk`
  (zero-RC / immortal) or `SrcShape.artDataRootOk` (plain-RC: a `Nat` root, an enumeration
  root or a first-order data root read by the reference-counted tree view).
- `checkArtifactGroundedRc`: runs production `IxCC.Correct.groundShapeCheck` (zero-RC /
  immortal) or `IxCC.Correct.groundShapeCheckRc` (plain-RC) on the exact replayed artifact
  and shape certificate, failing closed on `--machine` and on a route the policy does not admit.
- `verifyExeBytesShaped` / `verifyExeBytesGrounded`: single-pass `.ix.cert` Mode `0x01` /
  `0x02` verifiers, the level stages of `IxCC.Check.run`, failing closed on any check refusal.
- `verifyExeBytesShaped_sound_at` / `verifyExeBytesGrounded_sound`: end-to-end soundness
  parametric in arbitrary kernel `limits`. -/

set_option autoImplicit false

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert

/-! ## Definitions -/

/-- The shape certificate a trailer ships (`Payload.shapeBytes`), decoded. -/
def shippedShape (shapeBytes : ByteArray) : Except Err SrcShape.Cert :=
  match Shape.Codec.decode shapeBytes with
  | some sc => .ok sc
  | none => .error { stage := .cert, code := "shape.decode",
                     message := "the shipped shape certificate does not decode" }

/-- The untrusted scalar shape producer (`SrcShape.Produce.produceAll`). What it proposes is
shipped and checked; nothing trusts it. -/
def produceShape (a : Recheck.Artifact) : SrcShape.Cert :=
  SrcShape.Produce.produceAll a.src (a.src.roots.map (·.2))

/-- The untrusted trap-allowing shape producer (`SrcShape.Produce.produceAllT`). -/
def produceShapeT (a : Recheck.Artifact) : SrcShape.Cert :=
  SrcShape.Produce.produceAllT a.src (a.src.roots.map (·.2))

/-- **HOOK (a): shape decision on a replayed `Recheck.Artifact`** at the
executable's parameter count (`arity` for `.plain`, `2` for `.machine`). Checks the
shipped shape certificate `shapeBytes` with `SrcShape.certOk` and `SrcShape.rootOk`
(zero-RC / immortal) or `SrcShape.artDataRootOk` (plain-RC), eliminating the
"source goes wrong" escape (`checkArtifactShape_immortal_notWrong`,
`checkArtifactShape_plainRc_notWrong`). -/
def checkArtifactShape (policy : CompilePolicy) (kind : ExeKind) (arity : Nat)
    (shapeBytes : ByteArray) (a : Recheck.Artifact) : Except Err SrcShape.Cert :=
  match kind with
  | .bytes =>
    .error { stage := .cert, code := "shape.kind",
             message := "stdin executables use the byte-root shape verifier" }
  | .plain | .machine => do
  let n := match kind with | .plain => arity | .machine => 2 | .bytes => 1
  let sc ← shippedShape shapeBytes
  if 4000 < sc.insts.length then
    .error { stage := .cert, code := "shape.large",
             message := s!"the shipped shape certificate has {sc.insts.length} instances (at most 4000)" }
  else if SrcShape.certOk a.src sc then
    match policy with
    | .plainRc =>
      if SrcShape.artDataRootOk a sc 0 n then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or first-order data root of the plain-RC shape certificate at {n} parameters: {SrcShape.natRootMiss a.src sc 0 n}" }
    | .immortal | .zeroRc =>
      if SrcShape.rootOk a.front sc 0 n then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or enumeration root of the shape certificate at {n} parameters: {SrcShape.natRootMiss a.src sc 0 n}" }
  else
    .error { stage := .cert, code := "shape.cert",
             message := "the shape certificate does not check" }

/-- **HOOK (a), trap-allowing discipline, on a replayed `Recheck.Artifact`** of a plain
executable. Checks the shipped shape certificate `shapeBytes` with `SrcShape.certOkT` and
the same root-0 check as `checkArtifactShape` (`SrcShape.rootOk` for immortal / zero-RC,
`SrcShape.natRootOk` for plain-RC). `certOkT` admits array programs: acceptance gives
`NeverStuck` rather than `NeverWrong` (the source may trap on an out-of-range index, an erased
bound), so its executables are covered by the trap-allowing outcome (`PlainExeOutcomeT`). -/
def checkArtifactShapeT (policy : CompilePolicy) (kind : ExeKind) (arity : Nat)
    (shapeBytes : ByteArray) (a : Recheck.Artifact) : Except Err SrcShape.Cert :=
  match kind with
  | .bytes | .machine =>
    .error { stage := .cert, code := "shape.kind",
             message := "the trap-allowing shape check covers plain executables only" }
  | .plain => do
  let sc ← shippedShape shapeBytes
  if 4000 < sc.insts.length then
    .error { stage := .cert, code := "shape.large",
             message := s!"the shipped shape certificate has {sc.insts.length} instances (at most 4000)" }
  else if SrcShape.certOkT a.src sc then
    match policy with
    | .plainRc =>
      if SrcShape.artDataRootOk a sc 0 arity then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or first-order data root of the plain-RC trap-allowing shape certificate at {arity} parameters: {SrcShape.natRootMiss a.src sc 0 arity}" }
    | .immortal | .zeroRc =>
      if SrcShape.rootOk a.front sc 0 arity then .ok sc
      else .error { stage := .cert, code := "shape.root",
                    message := s!"root 0 is not a Nat or enumeration root of the trap-allowing shape certificate at {arity} parameters: {SrcShape.natRootMiss a.src sc 0 arity}" }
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
                message := s!"root {i} is not a Nat or first-order data root of the plain-RC shape certificate at {n} parameters: {SrcShape.natRootMiss a.src sc i n}" }
    | .immortal | .zeroRc =>
      unless SrcShape.rootOk a.front sc i n do
        throw { stage := .cert, code := "shape.root",
                message := s!"root {i} is not a Nat or enumeration root of the shape certificate at {n} parameters: {SrcShape.natRootMiss a.src sc i n}" }
  pure sc

/-- **HOOK (b): production kernel-meaning grounding decision on a replayed artifact.**
Runs the grounding decision `gZ` (zero-RC / immortal, with or without `--opt`; on the scalar
route `IxCC.Correct.groundShapeCheck`), `gRc` (plain-RC without `--opt`; `groundShapeCheckRc`) or
`gRcF` (plain-RC `--opt`; `groundShapeCheckRcFront`) against the exact shape certificate `sc` already verified by HOOK (a), on the typed replay
certificate `rc`. Grounding reads only the
source side of the artifact (`src`, `checked`, the relevance annotation and the root's view),
which an `--opt` replay keeps from its front end: an immortal / zero-RC `--opt` certificate is
grounded on its base certificate and the replayed artifact (`OptArtifact.toRecheckArtifact`), a
plain-RC `--opt` certificate on its RC part and the RC front `RcReplay.runFrontUnified` replays
from it (the front `runOptRc` keeps). Fails closed on machine executables and on a
certificate route the policy does not admit (`routeMismatch`). -/
def checkArtifactGroundedRc
    (gZ : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String IxCC.Correct.Abi)
    (gRc : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi)
    (gRcF : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi)
    (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (target : Ixon.Address) (kind : ExeKind)
    (rc : Recheck.RouteCert) (a : Recheck.Artifact) (sc : SrcShape.Cert) :
    Except Err IxCC.Correct.Abi := do
  match kind with
  | .machine =>
    throw { stage := .cert, code := "ground.kind",
            message := "HOOK (b) grounding covers plain executables only (use --shape-only for machines)" }
  | .bytes =>
    throw { stage := .cert, code := "ground.kind",
            message := "stdin executables use the byte-root grounding verifier" }
  | .plain =>
    match policy with
    | .immortal | .zeroRc =>
      match rc with
      | .opt cert =>
        match gZ inp cert.base a sc target with
        | .ok abi => pure abi
        | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }
      | .plain cert =>
        match gZ inp cert a sc target with
        | .ok abi => pure abi
        | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }
      | .rc _ | .rcOpt _ => throw (routeMismatch rc.route policy)
    | .plainRc =>
      match rc with
      | .rcOpt cert =>
        let front ← Recheck.RcReplay.runFrontUnified cfg inp.program cert.rc
        match gRcF inp cert.rc front sc target with
        | .ok abi => pure abi
        | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }
      | .rc cert =>
        let rcArt ← Recheck.RcReplay.runUnified cfg inp.program cert
        match gRc inp cert rcArt sc target with
        | .ok abi => pure abi
        | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }
      | .plain _ | .opt _ => throw (routeMismatch rc.route policy)

/-- Summary of a certified executable that passed both full `.ix.cert` verification and
HOOK (a) (`checkArtifactShape`), eliminating the "source goes wrong" escape. -/
structure VerifiedExeShaped where
  verified : VerifiedExe
  shapeCert : SrcShape.Cert

/-- Summary of a grounded certified executable that passed full `.ix.cert` verification,
HOOK (a) (`checkArtifactShape`), AND HOOK (b) (`checkArtifactGroundedRc`), establishing
kernel-meaning `Admits ∧ LayoutIs ∧ Tier1 ∧ Tier2`. -/
structure VerifiedExeGrounded where
  verified : VerifiedExe
  shapeCert : SrcShape.Cert
  abi : IxCC.Correct.Abi

/-- Verification result of `IxCC.Check.run`, carrying the certification level it checked at. -/
structure VerifiedExeCertified where
  verified : VerifiedExe
  enforcedLevel : CertLevel
  shapeCert? : Option SrcShape.Cert := none
  abi? : Option IxCC.Correct.Abi := none
  /-- The shape check accepted under the trap-allowing discipline (`checkArtifactShapeT`), the
  array route: below the grounded level the source may trap, and the executable reports it; at
  the grounded level the trap-free decisions exclude a trap. -/
  trapAllowed : Bool := false

/-- **Single-pass `.ix.cert` verifier with a HOOK (a) shape decision `shape`**: runs the exact
same Mode `0x01` / `0x02` checks as `verifyExeBytes` (the certificate parsed as the trailer's route
names), then `shape` on the replayed `Recheck.Artifact` before
accepting. Instantiated by `verifyExeBytesShaped` (`checkArtifactShape`) and
`verifyExeBytesShapedT` (`checkArtifactShapeT`). -/
def verifyExeBytesShapedWith
    (shape : CompilePolicy → ExeKind → Nat → ByteArray → Recheck.Artifact → Except Err SrcShape.Cert)
    (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeShaped := do
  let ev ← Check.envelope exeBytes
  let (envBytes, hints, rc) ← Check.inputs ev extEnv? extEq?
  let o ← Check.core exeBytes ev envBytes hints rc limits
  let sc ← shape ev.claim.policy ev.payload.exeKind ev.claim.abiArity ev.payload.shapeBytes
    o.replay.toRecheckArtifact
  pure { verified := o.verified, shapeCert := sc }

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
enforcement, over the shape decision `shape` and the grounding decisions `gZ`, `gRc`, `gRcF`**:
`Check.envelope`, the payload's readers `Check.inputs`, `Check.core`, then `shape` and
`checkArtifactGroundedRc gZ gRc gRcF` on the exact replayed artifact, shape certificate and typed
replay certificate. -/
def verifyExeBytesGroundedWith
    (shape : CompilePolicy → ExeKind → Nat → ByteArray → Recheck.Artifact → Except Err SrcShape.Cert)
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
  let ev ← Check.envelope exeBytes
  let (envBytes, hints, rc) ← Check.inputs ev extEnv? extEq?
  let o ← Check.core exeBytes ev envBytes hints rc limits
  let a := o.replay.toRecheckArtifact
  let sc ← shape ev.claim.policy ev.payload.exeKind ev.claim.abiArity ev.payload.shapeBytes a
  let replayIsa : Xv.Select.IsaTarget := if ev.payload.isaV3 then .modern else .base
  let cfg := Recheck.Config.forInput { names := ev.payload.rootNames, isa := some replayIsa } o.inp
  let abi ← checkArtifactGroundedRc gZ gRc gRcF cfg o.inp ev.claim.policy ev.claim.target
    ev.payload.exeKind rc a sc
  pure { verified := o.verified, shapeCert := sc, abi }

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape AND HOOK (b) grounding
enforcement** (default `ixcc verify-exe` / `--certified`): `verifyExeBytesGroundedWith` at
`checkArtifactShape` and the scalar grounding decisions (`checkArtifactGroundedRc` at the scalar
gates). -/
def verifyExeBytesGrounded (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded :=
  verifyExeBytesGroundedWith checkArtifactShape IxCC.Correct.groundShapeCheck
    IxCC.Correct.groundShapeCheckRc IxCC.Correct.groundShapeCheckRcFront exeBytes extEnv? extEq?
    limits

/-- **The array route's grounded verifier without the trap-free decisions**:
`verifyExeBytesGroundedWith` at the trap-allowing shape check `checkArtifactShapeT` and the array
grounding decisions (`checkArtifactGroundedRc` at the array gates). Not run by `Check.run`: what
`verifyExeBytesGroundedAT` accepts, it accepts (`verifyExeBytesGroundedAT_T`), and its
shipped-file theorem carries over. -/
def verifyExeBytesGroundedT (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded :=
  verifyExeBytesGroundedWith checkArtifactShapeT IxCC.Correct.groundShapeCheckA
    (fun inp c rc => IxCC.Correct.groundShapeCheckRcFrontA inp c rc.front)
    IxCC.Correct.groundShapeCheckRcFrontA exeBytes extEnv? extEq? limits

/-- **The array route's grounded verifier**: `verifyExeBytesGroundedWith` at the trap-allowing
shape check `checkArtifactShapeT` and the trap-free array grounding decisions (`trapFreeZ`,
`trapFreeRcF`), reading the in-range theorem at `thm` in the Ixon record `record`. An accepted
executable's source never traps (`IxCC.Correct.verifyExeBytesGroundedAT_noTrap`). `Check.run`
runs it at `IxCC.Correct.arrayLtRecord` and `IxCC.Correct.arrayLtThm`. -/
def verifyExeBytesGroundedAT (record : ByteArray) (thm : Ixon.Address) (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded :=
  verifyExeBytesGroundedWith checkArtifactShapeT (IxCC.Correct.trapFreeZ record thm)
    (fun inp c rc => IxCC.Correct.trapFreeRcF record thm inp c rc.front)
    (IxCC.Correct.trapFreeRcF record thm) exeBytes extEnv? extEq? limits

/-- **HOOK (a) for standard-input `ByteArray` executables (`checkArtifactShapeBytes`)**:
checks the shipped shape certificate `shapeBytes` with `SrcShape.certOkT` and
`SrcShape.byteRootOkT` at root 0, eliminating the stuck-source escape (`checkArtifactShapeBytes_notStuck`). -/
def checkArtifactShapeBytes (shapeBytes : ByteArray) (a : Recheck.Artifact) :
    Except Err SrcShape.Cert := do
  let r0 ← optionToExcept
    (Exe.err "shape.root" "stdin artifact has no exported root")
    a.roots.head?
  let ids ← optionToExcept
    (Exe.err "shape.root" "stdin artifact root 0 does not have a ByteArray parameter")
    (Exe.rootByteArrayIds? a.src r0)
  let sc ← shippedShape shapeBytes
  if 4000 < sc.insts.length then
    throw { stage := .cert, code := "shape.large",
            message := s!"the shipped shape certificate has {sc.insts.length} instances (at most 4000)" }
  else if !SrcShape.certOkT a.src sc then
    throw { stage := .cert, code := "shape.cert",
            message := "the trap-allowing stdin shape certificate does not check" }
  else if !SrcShape.byteRootOkT a.front sc ids then
    throw { stage := .cert, code := "shape.root",
            message := "root 0 is not a ByteArray -> Nat | Enum root of the stdin shape certificate" }
  else pure sc

/-- The untrusted shape producer for a standard-input executable: the trap-allowing certificate,
or the scalar one for a tower `produceAllT` does not cover, whichever passes
`checkArtifactShapeBytes`; the trap-allowing one when neither does. -/
def produceShapeBytes (a : Recheck.Artifact) : SrcShape.Cert :=
  let scT := produceShapeT a
  if (checkArtifactShapeBytes (Shape.Codec.encode scT) a).toBool then scT
  else
    let sc := produceShape a
    if (checkArtifactShapeBytes (Shape.Codec.encode sc) a).toBool then sc else scT

/-- The relevance annotation of the typed replay certificate `rc` (`ixcc/cert/1`,
`ixcc/opt-cert/1`, `ixcc/rc-cert/2`, `ixcc/rc-opt-cert/1`), refused when the policy
does not admit its route. -/
def relevanceOfRouteCert (policy : CompilePolicy) (rc : Recheck.RouteCert) :
    Except Err Src.Relevance.Ann :=
  match policy with
  | .immortal | .zeroRc =>
    match rc with
    | .opt c => pure c.base.relevance
    | .plain c => pure c.relevance
    | .rc _ | .rcOpt _ => throw (routeMismatch rc.route policy)
  | .plainRc =>
    match rc with
    | .rcOpt c => pure c.rc.base.relevance
    | .rc c => pure c.base.relevance
    | .plain _ | .opt _ => throw (routeMismatch rc.route policy)

/-- **HOOK (b) for a data result** (plain-RC objects, with or without `--opt`): the data-result
grounding gate `IxCC.Correct.groundCheckExtResR` on the replayed artifact's source at `n` `Nat`
parameters, under the relevance annotation of the typed certificate `rc`. Executables are
refused: they render a `Nat` or a field-less constructor only. -/
def checkArtifactGroundedExt (inp : Recheck.Input) (policy : CompilePolicy)
    (target : Ixon.Address) (kind : ExeKind) (n : Nat) (rc : Recheck.RouteCert)
    (a : Recheck.Artifact) : Except Err (List IxCC.Correct.FoTyExtP × IxCC.Correct.FoTyExtP) := do
  unless policy == .plainRc && kind == .plain do
    throw { stage := .cert, code := "ground.ext",
            message := "data-result grounding covers plain-RC objects only" }
  let ann ← relevanceOfRouteCert policy rc
  (IxCC.Correct.groundCheckExtResR inp.kernel a.src ann n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (SrcShape.artTys a 0)).mapError
    fun msg => { stage := .cert, code := "ground.ext", message := msg }

/-- **HOOK (b) for a data result on the array route** (plain-RC objects under the trap-allowing
shape check, with or without `--opt`): the array grounding gate `IxCC.Correct.groundCheckAExtResR`
with the trap-free decisions (`IxCC.Correct.trapFreeAExt`) on the replayed artifact's source at
`n` `Nat` parameters, under the relevance annotation of the typed certificate `rc`. Executables
are refused, as for `checkArtifactGroundedExt`. -/
def checkArtifactGroundedAExt (inp : Recheck.Input) (policy : CompilePolicy)
    (target : Ixon.Address) (kind : ExeKind) (n : Nat) (rc : Recheck.RouteCert)
    (a : Recheck.Artifact) : Except Err IxCC.Correct.FoTyExtP := do
  unless policy == .plainRc && kind == .plain do
    throw { stage := .cert, code := "ground.ext",
            message := "data-result grounding covers plain-RC objects only" }
  let ann ← relevanceOfRouteCert policy rc
  (IxCC.Correct.trapFreeAExt IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm inp a.src ann n
      target (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (SrcShape.artTys a 0)).mapError
    fun msg => { stage := .cert, code := "ground.ext", message := msg }

/-- **HOOK (b) for a `String` result on the array route** (plain-RC objects under the
trap-allowing shape check, with or without `--opt`): the `String`-result gate with the trap-free
decisions (`IxCC.Correct.trapFreeAStr`) on the replayed artifact's source at `n` `Nat`
parameters, under the relevance annotation of the typed certificate `rc`, with the object's
observation read at `ByteArray` (`strReadOkB`, on the artifact's erasure input, Anf constructor
table and root 0's readback type). Executables are refused, as for `checkArtifactGroundedExt`. -/
def checkArtifactGroundedAStr (inp : Recheck.Input) (policy : CompilePolicy)
    (target : Ixon.Address) (kind : ExeKind) (n : Nat) (rc : Recheck.RouteCert)
    (a : Recheck.Artifact) : Except Err Unit := do
  unless policy == .plainRc && kind == .plain do
    throw { stage := .cert, code := "ground.strResult",
            message := "String-result grounding covers plain-RC objects only" }
  let ann ← relevanceOfRouteCert policy rc
  (IxCC.Correct.trapFreeAStr IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm inp a.src ann n
      target (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (SrcShape.artTys a 0)).mapError
    fun msg => { stage := .cert, code := "ground.strResult", message := msg }

/-- **HOOK (b) for standard-input `ByteArray` executables (`checkArtifactGroundedBytesRc`)**:
runs production `IxCC.Correct.groundShapeCheckStdinA` (Route M `LetTyped` + F6a `Array`) with the
trap-free decisions (`IxCC.Correct.trapFreeStdin` at `IxCC.Correct.arrayLtRecord` and
`IxCC.Correct.arrayLtThm`) across all four certified stdin paths (zero-RC / immortal, plain-RC, zero-RC `--opt`, plain-RC `--opt`),
failing closed on any grounding refusal and on a certificate route the policy does not admit. -/
def checkArtifactGroundedBytesRc (inp : Recheck.Input) (policy : CompilePolicy)
    (target : Ixon.Address) (rc : Recheck.RouteCert) (a : Recheck.Artifact)
    (sc : SrcShape.Cert) : Except Err IxCC.Correct.Abi := do
  let r0 ← optionToExcept
    (Exe.err "ground.root" "stdin artifact has no exported root")
    a.roots.head?
  let ids ← optionToExcept
    (Exe.err "ground.root" "stdin artifact root 0 does not have a ByteArray parameter")
    (Exe.rootByteArrayIds? a.src r0)
  let ann ← relevanceOfRouteCert policy rc
  match IxCC.Correct.trapFreeStdin IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm inp a.src
      a.checked ann (a.front.view 0) ids sc target with
  | .ok abi => pure abi
  | .error msg => throw { stage := .cert, code := "ground.tier1", message := msg }

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape enforcement for standard-input
`ByteArray` executables** (Mode `0x01` and Mode `0x02`). -/
def verifyExeBytesShapedBytes (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeShaped := do
  let ev ← Check.envelope exeBytes
  let (envBytes, hints, rc) ← Check.inputs ev extEnv? extEq?
  let o ← Check.coreBytes exeBytes ev envBytes hints rc limits
  let sc ← checkArtifactShapeBytes ev.payload.shapeBytes o.art
  pure { verified := o.verified, shapeCert := sc }

/-- **Strict single-pass `.ix.cert` verifier with HOOK (a) shape AND HOOK (b) Route M + Array
grounding enforcement for standard-input `ByteArray` executables** (Mode `0x01` and Mode `0x02`). -/
def verifyExeBytesGroundedBytes (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExeGrounded := do
  let ev ← Check.envelope exeBytes
  let (envBytes, hints, rc) ← Check.inputs ev extEnv? extEq?
  let o ← Check.coreBytes exeBytes ev envBytes hints rc limits
  let sc ← checkArtifactShapeBytes ev.payload.shapeBytes o.art
  let abi ← checkArtifactGroundedBytesRc o.inp ev.claim.policy ev.claim.target rc o.art sc
  pure { verified := o.verified, shapeCert := sc, abi }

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
    {shapeBytes : ByteArray} (h : checkArtifactShape policy kind arity shapeBytes a = .ok sc) :
    SrcShape.certOk a.src sc = true ∧
    SrcShape.rootOk a.front sc 0 (match kind with | .plain => arity | .machine => 2 | .bytes => 1) = true := by
  cases kind with
  | bytes => simp [checkArtifactShape] at h
  | plain =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    obtain ⟨sc0, -, h⟩ := except_bind_ok h
    by_cases hlen : 4000 < sc0.insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src sc0 with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        rcases hpol with rfl | rfl <;>
        · dsimp only at h
          cases hr : SrcShape.rootOk a.front sc0 0 arity with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨hc, hr⟩
  | machine =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    obtain ⟨sc0, -, h⟩ := except_bind_ok h
    by_cases hlen : 4000 < sc0.insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src sc0 with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        rcases hpol with rfl | rfl <;>
        · dsimp only at h
          cases hr : SrcShape.rootOk a.front sc0 0 2 with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact ⟨hc, hr⟩

/-- What `checkArtifactShape` checked for `.plainRc`: `SrcShape.certOk` and
`SrcShape.artDataRootOk` at the executable's parameter count. -/
theorem checkArtifactShape_plainRc_checks {kind : ExeKind}
    {arity : Nat} {a : Recheck.Artifact} {sc : SrcShape.Cert}
    {shapeBytes : ByteArray} (h : checkArtifactShape .plainRc kind arity shapeBytes a = .ok sc) :
    SrcShape.certOk a.src sc = true ∧
    SrcShape.artDataRootOk a sc 0 (match kind with | .plain => arity | .machine => 2 | .bytes => 1) = true := by
  cases kind with
  | bytes => simp [checkArtifactShape] at h
  | plain =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    obtain ⟨sc0, -, h⟩ := except_bind_ok h
    by_cases hlen : 4000 < sc0.insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src sc0 with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases hr : SrcShape.artDataRootOk a sc0 0 arity with
        | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
        | true =>
          simp only [hr, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨hc, hr⟩
  | machine =>
    unfold checkArtifactShape at h
    dsimp only at h ⊢
    obtain ⟨sc0, -, h⟩ := except_bind_ok h
    by_cases hlen : 4000 < sc0.insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOk a.src sc0 with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases hr : SrcShape.artDataRootOk a sc0 0 2 with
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
  cases hsel : Xv.Select.selectFor rc.isa rc.front.lowered.program with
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
    {shapeBytes : ByteArray} (h : checkArtifactShape .plainRc kind arity shapeBytes a = .ok sc) {f : Recheck.RcReplay.Front}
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
    {shapeBytes : ByteArray} (h : checkArtifactShape policy kind arity shapeBytes a = .ok sc)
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
    {shapeBytes : ByteArray} (h : checkArtifactShapeT policy kind arity shapeBytes a = .ok sc) :
    kind = .plain ∧ SrcShape.certOkT a.src sc = true ∧
    ((policy = .immortal ∨ policy = .zeroRc) → SrcShape.rootOk a.front sc 0 arity = true) ∧
    (policy = .plainRc → SrcShape.artDataRootOk a sc 0 arity = true) := by
  cases kind with
  | bytes => simp [checkArtifactShapeT] at h
  | machine => simp [checkArtifactShapeT] at h
  | plain =>
    unfold checkArtifactShapeT at h
    dsimp only at h
    obtain ⟨sc0, -, h⟩ := except_bind_ok h
    by_cases hlen : 4000 < sc0.insts.length
    · simp only [hlen, ↓reduceIte] at h; cases h
    · simp only [hlen, ↓reduceIte] at h
      cases hc : SrcShape.certOkT a.src sc0 with
      | false => simp only [hc, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [hc, ↓reduceIte] at h
        cases policy with
        | plainRc =>
          dsimp only at h
          cases hr : SrcShape.artDataRootOk a sc0 0 arity with
          | false => simp only [hr, Bool.false_eq_true, ↓reduceIte] at h; cases h
          | true =>
            simp only [hr, ↓reduceIte, Except.ok.injEq] at h
            subst h
            refine ⟨rfl, hc, ?_, fun _ => hr⟩
            intro hp
            rcases hp with hp | hp <;> cases hp
        | immortal | zeroRc =>
          dsimp only at h
          cases hr : SrcShape.rootOk a.front sc0 0 arity with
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
    {shapeBytes : ByteArray} (h : checkArtifactShapeT .plainRc kind arity shapeBytes a = .ok sc) {f : Recheck.RcReplay.Front}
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
    {shapeBytes : ByteArray} (h : checkArtifactShapeT policy kind arity shapeBytes a = .ok sc)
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

private theorem rcToRecheck_roots {rc : Recheck.RcReplay.Artifact}
    {c : Recheck.RcReplay.Cert} {a : Recheck.Artifact}
    (hto : rc.toRecheckArtifact c = .ok a) : a.roots = rc.roots := by
  unfold Recheck.RcReplay.Artifact.toRecheckArtifact at hto
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure] at hto
  cases hsel : Xv.Select.selectFor rc.isa rc.front.lowered.program with
  | error e => simp [hsel] at hto
  | ok xv' =>
    simp only [hsel] at hto
    cases happ : Xv.Alloc.applyProgram xv' c.base.alloc with
    | error e => simp [happ] at hto
    | ok xl' =>
      simp only [happ, Except.ok.injEq] at hto
      subst hto
      rfl

/-- A Mode `0x02` envelope's header level is its inner payload's. -/
theorem _root_.IxCC.Check.envelope_mode02_level {exeBytes : ByteArray} {ev : Check.Envelope}
    {m02 : CertMode02Payload} {rt : Ixon.Address}
    (h : Check.envelope exeBytes = .ok ev) (hm : ev.mode02? = some (m02, rt)) :
    m02.certLevel = ev.payload.certLevel := by
  unfold Check.envelope at h
  obtain ⟨⟨coreSz, payloadBytes⟩, -, h⟩ := except_bind_ok h
  obtain ⟨mode, -, h⟩ := except_bind_ok h
  split at h
  · obtain ⟨payload, -, h⟩ := except_bind_ok h
    obtain ⟨claim, -, h⟩ := except_bind_ok h
    cases h
    cases hm
  · split at h
    · obtain ⟨m02', -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨_, -, h⟩ := except_bind_ok h
      obtain ⟨payload, -, h⟩ := except_bind_ok h
      obtain ⟨_, hlvU, h⟩ := except_bind_ok h
      obtain ⟨claim, -, h⟩ := except_bind_ok h
      obtain ⟨rt', -, h⟩ := except_bind_ok h
      cases h
      have hm' : (some (m02', rt') : Option _) = some (m02, rt) := hm
      obtain ⟨hmm, -⟩ := Prod.mk.inj (Option.some.inj hm')
      subst hmm
      have hlv := requireBool_ok hlvU
      cases h1 : m02'.certLevel <;> cases h2 : payload.certLevel <;>
        rw [h1, h2] at hlv <;> first | rfl | cases hlv
    · cases h

/-- `verifyExeBytesShaped_refines` for `verifyExeBytesShapedWith shape`, at any shape decision `shape`. -/
theorem verifyExeBytesShapedWith_refines {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {shape : CompilePolicy → ExeKind → Nat → ByteArray → Recheck.Artifact → Except Err SrcShape.Cert}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShapedWith shape exeBytes extEnv? extEq? limits = .ok vs) :
    verifyExeBytes exeBytes extEnv? extEq? limits = .ok vs.verified := by
  unfold verifyExeBytesShapedWith at h
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, hints, rc⟩, hin, h⟩ := except_bind_ok h
  obtain ⟨o, ho, h⟩ := except_bind_ok h
  obtain ⟨sc, -, h⟩ := except_bind_ok h
  cases h
  unfold verifyExeBytes verifyExeBytesCore verifyExeBytesTyped
  simp only [bind, Except.bind, pure, Except.pure, Functor.map, Except.map, hev, hin, ho]

/-- **`verifyExeBytesShaped` refines `verifyExeBytes`**: it only refuses more (adding
HOOK (a) shape enforcement). -/
theorem verifyExeBytesShaped_refines {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) :
    verifyExeBytes exeBytes extEnv? extEq? limits = .ok vs.verified :=
  verifyExeBytesShapedWith_refines h

/-- `verifyExeBytesShaped_sound_at` for `verifyExeBytesShapedWith shape`, at any shape decision `shape`. -/
theorem verifyExeBytesShapedWith_sound_at {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {shape : CompilePolicy → ExeKind → Nat → ByteArray → Recheck.Artifact → Except Err SrcShape.Cert}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShapedWith shape exeBytes extEnv? extEq? limits = .ok vs) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc limits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      (rc.route = payload.route ∧
        RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
        ∃ eqRaw, resolveEqBytes payload extEq? = .ok eqRaw ∧ Src.Hints.ofBytes eqRaw = .ok hints) ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      shape v.claim.policy v.exeKind v.claim.abiArity payload.shapeBytes a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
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
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, hints, rc⟩, hin, h⟩ := except_bind_ok h
  obtain ⟨⟨verified, rep, inp, expectedCore⟩, ho, h⟩ := except_bind_ok h
  obtain ⟨sc, hshape, h⟩ := except_bind_ok h
  cases h
  obtain ⟨⟨eqRaw, heqRaw, hhints⟩, hdec⟩ := Check.inputs_spec hin
  obtain ⟨hext, hclm, hmodes⟩ := Check.envelope_spec hev
  obtain ⟨hass, hing, henvRoot, hroleAddr, hrep, -, -, -, har, hcore, hcoreEq, hchk, hv01, hv02⟩ :=
    Check.core_sound ho
  obtain ⟨tc, cl, hkf4, hacc, hrest, hmod, hrel, -, hvp, hImmRun, hRcRun, hPlain, hMachine⟩ :=
    replayRouteCert_body_sound hrep hcore
  rw [hcoreEq] at hext
  rcases hmodes with ⟨hm, hdecP⟩ | ⟨m02, rt, hm, hm02, hkindEq, hproofEmpty, hdecP, hroleSome⟩
  · have hv := hv01 hm
    simp only at hv
    subst hv
    exact ⟨ev.payloadBytes, ev.payload, envBytes, hints, rc, inp, tc, cl,
      rep.toRecheckArtifact, expectedCore,
      hext, .inl ⟨rfl, hdecP⟩, hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
      hrel, ⟨hass, hdec, eqRaw, heqRaw, hhints⟩, hvp, hchk, hshape, har, hImmRun, hRcRun, hPlain,
      hMachine⟩
  · have hlvEq := Check.envelope_mode02_level hev hm
    obtain ⟨hv, hm02Hdr⟩ := hv02 m02 rt hm
    simp only at hv hm02Hdr
    subst hv
    have hm02Parts := IxCC.checkMode02Header_ok hm02Hdr
    have hmetEq : m02.metrics =
        IxCC.computeQualityMetrics rep.toRecheckArtifact expectedCore
          (policyTierOf ev.claim.policy) :=
      hm02Parts.2.2.2.2.2
    have hroleEq : rt = m02.roleTableAddr := hm02Parts.2.2.1.symm
    rw [hroleEq] at hroleSome hm02Hdr
    exact ⟨ev.payloadBytes, ev.payload, envBytes, hints, rc, inp, tc, cl,
      rep.toRecheckArtifact, expectedCore,
      hext,
      .inr ⟨rfl, m02, hm02, hkindEq, hproofEmpty, hdecP, hlvEq, rfl, rfl,
        congrArg some hmetEq.symm, hroleSome, hm02Hdr⟩,
      hclm, hing, henvRoot, hroleAddr, hkf4, hacc, hrest, hmod,
      hrel, ⟨hass, hdec, eqRaw, heqRaw, hhints⟩, hvp, hchk, hshape, har, hImmRun, hRcRun, hPlain,
      hMachine⟩



/-- **End-to-end soundness of `verifyExeBytesShaped` at arbitrary kernel `limits`**:
gives every guarantee of `verifyExeBytes_sound` at `limits`, PLUS
exact root-0 arity equality, and `checkArtifactShape` acceptance on the exact replayed artifact `a`. -/
theorem verifyExeBytesShaped_sound_at {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vs : VerifiedExeShaped}
    (h : verifyExeBytesShaped exeBytes extEnv? extEq? limits = .ok vs) :
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc limits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      (rc.route = payload.route ∧
        RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
        ∃ eqRaw, resolveEqBytes payload extEq? = .ok eqRaw ∧ Src.Hints.ofBytes eqRaw = .ok hints) ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShape v.claim.policy v.exeKind v.claim.abiArity payload.shapeBytes a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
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
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc Src.KernelFront.defaultLimits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        Src.KernelFront.defaultLimits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc Src.KernelFront.defaultLimits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        Src.KernelFront.defaultLimits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      (rc.route = payload.route ∧
        RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
        ∃ eqRaw, resolveEqBytes payload extEq? = .ok eqRaw ∧ Src.Hints.ofBytes eqRaw = .ok hints) ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShape v.claim.policy v.exeKind v.claim.abiArity payload.shapeBytes a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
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
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (cl : CompileClaim.ClosureAccepted inp vs.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vs.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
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
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      (rc.table = tc ∧
        CompileClaim.checkSeedClosure inp v.claim.target tc limits = .ok cl) ∧
      Ix.Kernel.Admission.checkBytes Src.KernelFront.hash cl.defBinding
        limits cl.records cl.blobs cl.hints.lookup = .ok cl.env ∧
      CompileClaim.tableRestrictsDefault inp.kernel.acc.table cl.defTable = true ∧
      CompileClaim.checkClosureModes cl.defTable cl.pre cl.env cl.constants cl.blobs
        (Recheck.modeCheckEqns inp.hints) = .ok () ∧
      Recheck.checkCanonicalRelevance cfg inp rc.table rc.relevance = true ∧
      (rc.route = payload.route ∧
        RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
        ∃ eqRaw, resolveEqBytes payload extEq? = .ok eqRaw ∧ Src.Hints.ofBytes eqRaw = .ok hints) ∧
      (∃ rootId, inp.program.roots.head? = some (v.claim.target, rootId)) ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShapeT v.claim.policy v.exeKind v.claim.abiArity payload.shapeBytes a = .ok vs.shapeCert ∧
      (∃ r, a.roots.head? = some r ∧ r.params = v.claim.abiArity) ∧
      ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) →
        (∃ cert, rc = .plain cert ∧ Recheck.run cfg inp.program cert = .ok a) ∨
        (∃ cert optArt, rc = .opt cert ∧
          OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
          optArt.toRecheckArtifact = a)) ∧
      (v.claim.policy = .plainRc →
        (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          rcArt.toRecheckArtifact cert = .ok a) ∨
        (∃ cert rcOptArt, rc = .rcOpt cert ∧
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

theorem checkArtifactGroundedRc_spec
    {gZ : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String IxCC.Correct.Abi}
    {gRc : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi}
    {gRcF : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front → SrcShape.Cert →
      Ixon.Address → Except String IxCC.Correct.Abi}
    {cfg : Recheck.Config} {inp : Recheck.Input}
    {policy : CompilePolicy} {target : Ixon.Address} {kind : ExeKind}
    {rc : Recheck.RouteCert} {a : Recheck.Artifact} {sc : SrcShape.Cert} {abi : IxCC.Correct.Abi}
    (hg : checkArtifactGroundedRc gZ gRc gRcF cfg inp policy target kind rc a sc = .ok abi) :
    kind = .plain ∧
    ((policy = .immortal ∨ policy = .zeroRc) →
      (∃ cert, rc = .plain cert ∧ gZ inp cert a sc target = .ok abi) ∨
      (∃ cert, rc = .opt cert ∧ gZ inp cert.base a sc target = .ok abi)) ∧
    (policy = .plainRc →
      (∃ cert rcArt, rc = .rc cert ∧
          Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
          gRc inp cert rcArt sc target = .ok abi) ∨
      (∃ cert front, rc = .rcOpt cert ∧
          Recheck.RcReplay.runFrontUnified cfg inp.program cert.rc = .ok front ∧
          gRcF inp cert.rc front sc target = .ok abi)) := by
  unfold checkArtifactGroundedRc at hg
  cases kind with
  | machine => cases hg
  | bytes => cases hg
  | plain =>
    dsimp only at hg
    refine ⟨rfl, ?_, ?_⟩
    · intro hpol
      cases policy with
      | plainRc => rcases hpol with h | h <;> cases h
      | immortal | zeroRc =>
        dsimp only at hg
        cases rc with
        | opt cert =>
          dsimp only at hg
          cases hgs : gZ inp cert.base a sc target with
          | error e => rw [hgs] at hg; cases hg
          | ok abi' =>
            rw [hgs] at hg
            cases hg
            exact .inr ⟨cert, rfl, hgs⟩
        | plain cert =>
          dsimp only at hg
          cases hgs : gZ inp cert a sc target with
          | error e => rw [hgs] at hg; cases hg
          | ok abi' =>
            rw [hgs] at hg
            cases hg
            exact .inl ⟨cert, rfl, hgs⟩
        | rc _ => cases hg
        | rcOpt _ => cases hg
    · intro hpol
      subst hpol
      dsimp only at hg
      cases rc with
      | rcOpt cert =>
        dsimp only at hg
        obtain ⟨front, hfront, hg⟩ := except_bind_ok hg
        cases hgs : gRcF inp cert.rc front sc target with
        | error e => rw [hgs] at hg; cases hg
        | ok abi' =>
          rw [hgs] at hg
          cases hg
          exact .inr ⟨cert, front, rfl, hfront, hgs⟩
      | rc cert =>
        dsimp only at hg
        obtain ⟨rcArt, hrun, hg⟩ := except_bind_ok hg
        cases hgs : gRc inp cert rcArt sc target with
        | error e => rw [hgs] at hg; cases hg
        | ok abi' =>
          rw [hgs] at hg
          cases hg
          exact .inl ⟨cert, rcArt, rfl, hrun, hgs⟩
      | plain _ => cases hg
      | opt _ => cases hg

/-- **End-to-end soundness of `verifyExeBytesGroundedWith` at arbitrary kernel `limits`**:
gives a plain certified executable with exact trailer verification, HOOK (a)
`shape`, AND HOOK (b) on the exact replayed artifact and shape certificate, stated over the
typed replay certificate `rc` the checker replayed: `gZ` after `Recheck.run` (zero-RC /
immortal), `gRc` after `RcReplay.runUnified` (plain-RC), `gZ` on the base certificate after
`OptReplay.runOpt` (zero-RC / immortal `--opt`), or `gRcF` on the RC part of the certificate and
the front of `OptReplay.runOptRc` (plain-RC `--opt`). -/
theorem verifyExeBytesGroundedWith_sound
    {shape : CompilePolicy → ExeKind → Nat → ByteArray → Recheck.Artifact → Except Err SrcShape.Cert}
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
    vg.verified.exeKind = .plain ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : Recheck.RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (_ : CompileClaim.ClosureAccepted inp vg.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      (RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
        ∃ eqRaw, resolveEqBytes payload extEq? = .ok eqRaw ∧ Src.Hints.ofBytes eqRaw = .ok hints) ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      shape v.claim.policy .plain v.claim.abiArity payload.shapeBytes a = .ok vg.shapeCert ∧
      (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert, rc = .plain cert ∧
            Recheck.run cfg inp.program cert = .ok a ∧
            gZ inp cert a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert rcArt, rc = .rc cert ∧
            Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
            rcArt.toRecheckArtifact cert = .ok a ∧
            gRc inp cert rcArt vg.shapeCert v.claim.target = .ok vg.abi) ∨
       ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert optArt, rc = .opt cert ∧
            OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            gZ inp cert.base a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert optArt, rc = .rcOpt cert ∧
            OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            gRcF inp cert.rc optArt.front vg.shapeCert
              v.claim.target = .ok vg.abi)) := by
  unfold verifyExeBytesGroundedWith at h
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, hints, rc⟩, hin, h⟩ := except_bind_ok h
  obtain ⟨⟨verified, rep, inp, expectedCore⟩, ho, h⟩ := except_bind_ok h
  obtain ⟨sc, hshape, h⟩ := except_bind_ok h
  obtain ⟨abi, hground, h⟩ := except_bind_ok h
  cases h
  obtain ⟨⟨eqRaw, heqRaw, hhints⟩, hdec⟩ := Check.inputs_spec hin
  obtain ⟨hext, hclm, hmodes⟩ := Check.envelope_spec hev
  obtain ⟨hrt, hing, henvRoot, hroleAddr, hrep, -, -, -, -, hcore, hcoreEq, hchk, hv01, hv02⟩ :=
    Check.core_sound ho
  obtain ⟨hPl, hOp, hRc, hRcO⟩ := routeReplayValid_parts (replayRouteCert_sound hrep).2.2.1
  have hvf : verified.claim = ev.claim ∧
      verified.layout = { stack := ev.payload.stack, region := ev.payload.region } ∧
      verified.rootNames = ev.payload.rootNames ∧ verified.coreSize = expectedCore.size ∧
      verified.exeKind = ev.payload.exeKind ∧
      verified.replayIsa = (if ev.payload.isaV3 then .modern else .base) := by
    rcases hmodes with ⟨hm, -⟩ | ⟨m02, rt, hm, -⟩
    · have hv := hv01 hm
      simp only at hv
      subst hv
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨hv, -⟩ := hv02 m02 rt hm
      simp only at hv
      subst hv
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hvc, hvl, hvr, hvs, hvk, hvi⟩ := hvf
  obtain ⟨hkind, hGImm, hGRc⟩ := checkArtifactGroundedRc_spec hground
  obtain ⟨tc, cl, -, -, -, -, -, -, -, -, -, hPlain, -⟩ :=
    replayRouteCert_body_sound hrep hcore
  rw [hcoreEq] at hext
  rw [hkind] at hshape
  dsimp only
  rw [hvc, hvl, hvr, hvs, hvk, hvi]
  refine ⟨hkind, ev.payloadBytes, ev.payload, envBytes, hints, rc, inp, tc, cl,
    rep.toRecheckArtifact, expectedCore, hext, hclm, hing, ⟨hdec, eqRaw, heqRaw, hhints⟩, henvRoot,
    hroleAddr, hchk, hshape,
    hPlain hkind, ?_⟩
  by_cases hIZ : ev.claim.policy = .immortal ∨ ev.claim.policy = .zeroRc
  · rcases hGImm hIZ with ⟨cert, hrc, hgs⟩ | ⟨cert, hrc, hgs⟩
    · exact .inl ⟨hIZ, cert, hrc, hPl cert hrc, hgs⟩
    · obtain ⟨optArt, hrun, hto⟩ := hOp cert hrc
      exact .inr (.inr (.inl ⟨hIZ, cert, optArt, hrc, hrun, hto, hgs⟩))
  · have hpol : ev.claim.policy = .plainRc := by
      cases hp : ev.claim.policy with
      | immortal => exact absurd (.inl hp) hIZ
      | zeroRc => exact absurd (.inr hp) hIZ
      | plainRc => rfl
    rcases hGRc hpol with ⟨cert, rcArt, hrc, hrun, hgs⟩ | ⟨cert, front, hrc, hfront, hgs⟩
    · obtain ⟨rcArt', hrun', hto⟩ := hRc cert hrc
      rw [hrun] at hrun'; cases hrun'
      exact .inr (.inl ⟨hpol, cert, rcArt, hrc, hrun, hto, hgs⟩)
    · obtain ⟨optArt, hrun, hto⟩ := hRcO cert hrc
      have hfront' := (OptReplay.runOptRc_parts hrun).1
      rw [hfront] at hfront'; cases hfront'
      exact .inr (.inr (.inr ⟨hpol, cert, optArt, hrc, hrun, hto, hgs⟩))

/-- **End-to-end soundness of `verifyExeBytesGrounded`**: `verifyExeBytesGroundedWith_sound` at
`checkArtifactShape` and the scalar grounding decisions. -/
theorem verifyExeBytesGrounded_sound {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : VerifiedExeGrounded}
    (h : verifyExeBytesGrounded exeBytes extEnv? extEq? limits = .ok vg) :
    vg.verified.exeKind = .plain ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : Recheck.RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (_ : CompileClaim.ClosureAccepted inp vg.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      (RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
        ∃ eqRaw, resolveEqBytes payload extEq? = .ok eqRaw ∧ Src.Hints.ofBytes eqRaw = .ok hints) ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShape v.claim.policy .plain v.claim.abiArity payload.shapeBytes a = .ok vg.shapeCert ∧
      (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert, rc = .plain cert ∧
            Recheck.run cfg inp.program cert = .ok a ∧
            IxCC.Correct.groundShapeCheck inp cert a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert rcArt, rc = .rc cert ∧
            Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
            rcArt.toRecheckArtifact cert = .ok a ∧
            IxCC.Correct.groundShapeCheckRc inp cert rcArt vg.shapeCert v.claim.target = .ok vg.abi) ∨
       ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert optArt, rc = .opt cert ∧
            OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            IxCC.Correct.groundShapeCheck inp cert.base a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert optArt, rc = .rcOpt cert ∧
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
    vg.verified.exeKind = .plain ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : Recheck.RouteCert) (inp : Recheck.Input)
      (tc : Src.Table.TableCert)
      (_ : CompileClaim.ClosureAccepted inp vg.verified.claim.target tc limits)
      (a : Recheck.Artifact) (expectedCore : ByteArray),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      (RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
        ∃ eqRaw, resolveEqBytes payload extEq? = .ok eqRaw ∧ Src.Hints.ofBytes eqRaw = .ok hints) ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      checkTrailer expectedCore payloadBytes exeBytes = true ∧
      checkArtifactShapeT v.claim.policy .plain v.claim.abiArity payload.shapeBytes a = .ok vg.shapeCert ∧
      (∃ (i : X86.Exe.Input) (ce : X86.Exe.Certified i),
        Exe.build a v.layout = .ok ⟨i, ce⟩ ∧ ce.bytes = expectedCore) ∧
      (((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert, rc = .plain cert ∧
            Recheck.run cfg inp.program cert = .ok a ∧
            IxCC.Correct.groundShapeCheckA inp cert a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert rcArt, rc = .rc cert ∧
            Recheck.RcReplay.runUnified cfg inp.program cert = .ok rcArt ∧
            rcArt.toRecheckArtifact cert = .ok a ∧
            IxCC.Correct.groundShapeCheckRcFrontA inp cert rcArt.front vg.shapeCert v.claim.target = .ok vg.abi) ∨
       ((v.claim.policy = .immortal ∨ v.claim.policy = .zeroRc) ∧
          ∃ cert optArt, rc = .opt cert ∧
            OptReplay.runOpt cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            IxCC.Correct.groundShapeCheckA inp cert.base a vg.shapeCert v.claim.target = .ok vg.abi) ∨
       (v.claim.policy = .plainRc ∧
          ∃ cert optArt, rc = .rcOpt cert ∧
            OptReplay.runOptRc cfg inp.program cert = .ok optArt ∧
            optArt.toRecheckArtifact = a ∧
            IxCC.Correct.groundShapeCheckRcFrontA inp cert.rc optArt.front vg.shapeCert
              v.claim.target = .ok vg.abi)) :=
  verifyExeBytesGroundedWith_sound h

/-- `checkArtifactGroundedRc` is monotone in its grounding decisions: decisions that accept, with
the same ABI, whatever `gZ`, `gRc` and `gRcF` accept, accept the same artifact. -/
theorem checkArtifactGroundedRc_mono
    {gZ gZ' : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String IxCC.Correct.Abi}
    {gRc gRc' : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact →
      SrcShape.Cert → Ixon.Address → Except String IxCC.Correct.Abi}
    {gRcF gRcF' : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front →
      SrcShape.Cert → Ixon.Address → Except String IxCC.Correct.Abi}
    (hZ : ∀ {inp c a sc target abi}, gZ inp c a sc target = .ok abi →
      gZ' inp c a sc target = .ok abi)
    (hRc : ∀ {inp c rcArt sc target abi}, gRc inp c rcArt sc target = .ok abi →
      gRc' inp c rcArt sc target = .ok abi)
    (hRcF : ∀ {inp c f sc target abi}, gRcF inp c f sc target = .ok abi →
      gRcF' inp c f sc target = .ok abi)
    {cfg : Recheck.Config} {inp : Recheck.Input} {policy : CompilePolicy}
    {target : Ixon.Address} {kind : ExeKind} {rc : Recheck.RouteCert} {a : Recheck.Artifact}
    {sc : SrcShape.Cert} {abi : IxCC.Correct.Abi}
    (hg : checkArtifactGroundedRc gZ gRc gRcF cfg inp policy target kind rc a sc = .ok abi) :
    checkArtifactGroundedRc gZ' gRc' gRcF' cfg inp policy target kind rc a sc = .ok abi := by
  unfold checkArtifactGroundedRc at hg ⊢
  cases kind with
  | machine => cases hg
  | bytes => cases hg
  | plain =>
    dsimp only at hg ⊢
    cases policy with
    | immortal | zeroRc =>
      dsimp only at hg ⊢
      cases rc with
      | opt cert =>
        dsimp only at hg ⊢
        cases hgs : gZ inp cert.base a sc target with
        | error e => rw [hgs] at hg; cases hg
        | ok abi' => rw [hgs] at hg; rw [hZ hgs]; exact hg
      | plain cert =>
        dsimp only at hg ⊢
        cases hgs : gZ inp cert a sc target with
        | error e => rw [hgs] at hg; cases hg
        | ok abi' => rw [hgs] at hg; rw [hZ hgs]; exact hg
      | rc _ => cases hg
      | rcOpt _ => cases hg
    | plainRc =>
      dsimp only at hg ⊢
      cases rc with
      | rcOpt cert =>
        dsimp only at hg ⊢
        obtain ⟨front, hfront, hg⟩ := except_bind_ok hg
        cases hgs : gRcF inp cert.rc front sc target with
        | error e => rw [hgs] at hg; cases hg
        | ok abi' =>
          rw [hgs] at hg
          simp only [hfront, bind, Except.bind]
          rw [hRcF hgs]
          exact hg
      | rc cert =>
        dsimp only at hg ⊢
        obtain ⟨rcArt, hrun, hg⟩ := except_bind_ok hg
        cases hgs : gRc inp cert rcArt sc target with
        | error e => rw [hgs] at hg; cases hg
        | ok abi' =>
          rw [hgs] at hg
          simp only [hrun, bind, Except.bind]
          rw [hRc hgs]
          exact hg
      | plain _ => cases hg
      | opt _ => cases hg

/-- `verifyExeBytesGroundedWith` is monotone in its grounding decisions
(`checkArtifactGroundedRc_mono`). -/
theorem verifyExeBytesGroundedWith_mono
    {shape : CompilePolicy → ExeKind → Nat → ByteArray → Recheck.Artifact → Except Err SrcShape.Cert}
    {gZ gZ' : Recheck.Input → Recheck.Cert → Recheck.Artifact → SrcShape.Cert → Ixon.Address →
      Except String IxCC.Correct.Abi}
    {gRc gRc' : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Artifact →
      SrcShape.Cert → Ixon.Address → Except String IxCC.Correct.Abi}
    {gRcF gRcF' : Recheck.Input → Recheck.RcReplay.Cert → Recheck.RcReplay.Front →
      SrcShape.Cert → Ixon.Address → Except String IxCC.Correct.Abi}
    (hZ : ∀ {inp c a sc target abi}, gZ inp c a sc target = .ok abi →
      gZ' inp c a sc target = .ok abi)
    (hRc : ∀ {inp c rcArt sc target abi}, gRc inp c rcArt sc target = .ok abi →
      gRc' inp c rcArt sc target = .ok abi)
    (hRcF : ∀ {inp c f sc target abi}, gRcF inp c f sc target = .ok abi →
      gRcF' inp c f sc target = .ok abi)
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {vg : VerifiedExeGrounded}
    (h : verifyExeBytesGroundedWith shape gZ gRc gRcF exeBytes extEnv? extEq? limits = .ok vg) :
    verifyExeBytesGroundedWith shape gZ' gRc' gRcF' exeBytes extEnv? extEq? limits = .ok vg := by
  unfold verifyExeBytesGroundedWith at h ⊢
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, hints, rc⟩, hin, h⟩ := except_bind_ok h
  obtain ⟨o, ho, h⟩ := except_bind_ok h
  obtain ⟨sc, hshape, h⟩ := except_bind_ok h
  obtain ⟨abi, hground, h⟩ := except_bind_ok h
  cases h
  simp only [bind, Except.bind, pure, Except.pure, hev, hin, ho, hshape,
    checkArtifactGroundedRc_mono hZ hRc hRcF hground]

/-- What the array route's grounded verifier accepts, the same verifier without the trap-free
decisions accepts (`IxCC.Correct.trapFreeZ_A`, `IxCC.Correct.trapFreeRcF_A`). -/
theorem verifyExeBytesGroundedAT_T {record : ByteArray} {thm : Ixon.Address}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {vg : VerifiedExeGrounded}
    (h : verifyExeBytesGroundedAT record thm exeBytes extEnv? extEq? limits = .ok vg) :
    verifyExeBytesGroundedT exeBytes extEnv? extEq? limits = .ok vg :=
  verifyExeBytesGroundedWith_mono (fun h => IxCC.Correct.trapFreeZ_A h)
    (fun h => IxCC.Correct.trapFreeRcF_A h) (fun h => IxCC.Correct.trapFreeRcF_A h) h

/-- **`checkArtifactShapeBytes` eliminates the stuck-source escape**: whenever
`checkArtifactShapeBytes shapeBytes a = .ok sc`, `a.front` passes `SrcShape.certOkT` and `byteRootOkT`, so
`¬ ByteSourceStuck` holds for every input byte list `bs`. -/
theorem checkArtifactShapeBytes_notStuck {shapeBytes : ByteArray} {a : Recheck.Artifact}
    {sc : SrcShape.Cert}
    (h : checkArtifactShapeBytes shapeBytes a = .ok sc) :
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
  obtain ⟨sc0, -, h⟩ := except_bind_ok h
  by_cases hlen : 4000 < sc0.insts.length
  · simp only [hlen, ↓reduceIte] at h; cases h
  simp only [hlen, ↓reduceIte] at h
  cases hc : SrcShape.certOkT a.src sc0 <;> simp only [hc, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  cases hb : SrcShape.byteRootOkT a.front sc0 ids <;> simp only [hb, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  · cases h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨r0, ids, hr0, hids, hc, hb, SrcShape.byteNotStuck_of_byteRootOkT hc hb⟩

/-- Unpacks a successful `checkArtifactGroundedBytesRc` check into root 0 `ByteArrayIds`,
extracted relevance annotation, `IxCC.Correct.trapFreeStdin = .ok abi`, and
`IxCC.Correct.groundShapeCheckStdinA = .ok abi` (`IxCC.Correct.trapFreeStdin_A`). -/
theorem checkArtifactGroundedBytesRc_spec {inp : Recheck.Input} {policy : CompilePolicy}
    {target : Ixon.Address} {rc : Recheck.RouteCert} {a : Recheck.Artifact}
    {sc : SrcShape.Cert} {abi : IxCC.Correct.Abi}
    (h : checkArtifactGroundedBytesRc inp policy target rc a sc = .ok abi) :
    ∃ (r0 : Recheck.Root) (ids : Exe.ByteArrayIds) (ann : Src.Relevance.Ann),
      a.roots.head? = some r0 ∧
      Exe.rootByteArrayIds? a.src r0 = some ids ∧
      relevanceOfRouteCert policy rc = .ok ann ∧
      IxCC.Correct.trapFreeStdin IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm inp a.src
        a.checked ann (a.front.view 0) ids sc target = .ok abi ∧
      IxCC.Correct.groundShapeCheckStdinA inp.kernel a.src a.checked ann (a.front.view 0) ids sc target =
        .ok abi := by
  unfold checkArtifactGroundedBytesRc at h
  obtain ⟨r0, hr0E, h⟩ := except_bind_ok h
  have hr0 := optionToExcept_ok hr0E
  obtain ⟨ids, hidsE, h⟩ := except_bind_ok h
  have hids := optionToExcept_ok hidsE
  obtain ⟨ann, hann, h⟩ := except_bind_ok h
  cases hgs : IxCC.Correct.trapFreeStdin IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm inp
      a.src a.checked ann (a.front.view 0) ids sc target with
  | error _ => rw [hgs] at h; cases h
  | ok abi' =>
    rw [hgs] at h
    cases h
    exact ⟨r0, ids, ann, hr0, hids, hann, hgs, IxCC.Correct.trapFreeStdin_A hgs⟩

/-- The closure bytes `Check.inputs` returns are the ones `resolveEnvBytes` chose: the
payload's own, or the external closure when one is given. -/
private theorem inputs_resolve {ev : Check.Envelope} {extEnv? extEq? : Option ByteArray}
    {envBytes : ByteArray} {hints : Src.Hints} {rc : RouteCert}
    (h : Check.inputs ev extEnv? extEq? = .ok (envBytes, hints, rc)) :
    resolveEnvBytes ev.payload extEnv? = .ok envBytes := by
  unfold Check.inputs at h
  obtain ⟨e, he, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  obtain ⟨_, -, h⟩ := except_bind_ok h
  cases h
  exact he

/-- **End-to-end soundness of `verifyExeBytesGroundedBytes` at arbitrary kernel `limits`**
(Mode `0x01` and Mode `0x02`, across all four certified `--stdin` replay paths: zero-RC/immortal,
plain-RC, zero-RC `--opt`, and plain-RC `--opt`, both cons-list and native-array layouts):
matching `verifyExeBytesGrounded_sound`, gives exact trailer verification (`checkTrailer`),
`StdinReplayAccepted` (`KF-4` seed-closure, canonical relevance, replay), `Exe.buildBytesFor`,
HOOK (a) `checkArtifactShapeBytes`, AND HOOK (b) `groundShapeCheckStdinA` with the trap-free decisions
(`IxCC.Correct.trapFreeStdin`). -/
theorem verifyExeBytesGroundedBytes_sound {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {vg : VerifiedExeGrounded}
    (h : verifyExeBytesGroundedBytes exeBytes extEnv? extEq? limits = .ok vg) :
    vg.verified.exeKind = .bytes ∧
    ∃ (payloadBytes : ByteArray) (payload : Payload) (envBytes : ByteArray)
      (hints : Src.Hints) (rc : Recheck.RouteCert) (inp : Recheck.Input)
      (a : Recheck.Artifact) (r0 : Recheck.Root) (ids : Exe.ByteArrayIds)
      (ann : Src.Relevance.Ann) (inpExe : X86.Exe.Input)
      (ce : X86.Exe.Bytes.Certified inpExe),
      let v := vg.verified
      let selCfg : Recheck.Config := { names := v.rootNames, isa := some v.replayIsa }
      let cfg : Recheck.Config := Recheck.Config.forInput selCfg inp
      extractTrailer exeBytes = .ok (v.coreSize, payloadBytes) ∧
      v.coreSize = ce.checked.bytes.size ∧
      CompileClaim.ofClaimBytes payload.claimBytes = some v.claim ∧
      resolveEnvBytes payload extEnv? = .ok envBytes ∧
      Recheck.ingressHints envBytes hints
        (CompileClaim.selectTargetRootsH selCfg hints v.claim.target)
        limits = .ok inp ∧
      (RouteCert.ofBytesAt payload.route payload.certBytes = .ok rc ∧
        ∃ eqRaw, resolveEqBytes payload extEq? = .ok eqRaw ∧ Src.Hints.ofBytes eqRaw = .ok hints) ∧
      inp.env.root = v.claim.env ∧
      inp.env.bindingAddress = v.claim.roleTable ∧
      StdinReplayAccepted cfg inp v.claim rc a limits ∧
      Exe.buildBytesFor a v.layout (allowArr := v.claim.policy == .plainRc) = .ok ⟨inpExe, ce⟩ ∧
      checkTrailer ce.checked.bytes payloadBytes exeBytes = true ∧
      checkArtifactShapeBytes payload.shapeBytes a = .ok vg.shapeCert ∧
      a.roots.head? = some r0 ∧
      Exe.rootByteArrayIds? a.src r0 = some ids ∧
      relevanceOfRouteCert v.claim.policy rc = .ok ann ∧
      IxCC.Correct.trapFreeStdin IxCC.Correct.arrayLtRecord IxCC.Correct.arrayLtThm inp a.src
        a.checked ann (a.front.view 0) ids vg.shapeCert v.claim.target = .ok vg.abi ∧
      IxCC.Correct.groundShapeCheckStdinA inp.kernel a.src a.checked ann (a.front.view 0)
        ids vg.shapeCert v.claim.target = .ok vg.abi := by
  unfold verifyExeBytesGroundedBytes at h
  obtain ⟨ev, hev, h⟩ := except_bind_ok h
  obtain ⟨⟨envBytes, hints, rc⟩, htext, h⟩ := except_bind_ok h
  obtain ⟨o, ho, h⟩ := except_bind_ok h
  obtain ⟨sc, hshape, h⟩ := except_bind_ok h
  obtain ⟨abi, hgroundRc, h⟩ := except_bind_ok h
  cases h
  obtain ⟨⟨eqRaw, heqRaw, hhints⟩, hdec⟩ := Check.inputs_spec htext
  obtain ⟨hext, hclm, hmodes⟩ := Check.envelope_spec hev
  obtain ⟨hkind, -, hing, henvRoot, hroleAddr, hrep, hbuild, hcoreEq, hchk, hv01, hv02⟩ :=
    Check.coreBytes_sound ho
  obtain ⟨r0, ids, ann, hr0, hids, hann, htf, hgs⟩ := checkArtifactGroundedBytesRc_spec hgroundRc
  have hvf : o.verified.claim = ev.claim ∧ o.verified.exeKind = ev.payload.exeKind ∧
      o.verified.layout = { stack := ev.payload.stack, region := ev.payload.region } ∧
      o.verified.rootNames = ev.payload.rootNames ∧
      o.verified.coreSize = o.exe.2.checked.bytes.size ∧
      o.verified.replayIsa = (if ev.payload.isaV3 then .modern else .base) := by
    rcases hmodes with ⟨hm, -⟩ | ⟨m02, rt, hm, -⟩
    · rw [hv01 hm]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [(hv02 m02 rt hm).1]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hvc, hvk, hvl, hvr, hvs, hvi⟩ := hvf
  rw [hcoreEq] at hext
  dsimp only
  rw [hvc, hvk, hvl, hvr, hvs, hvi]
  exact ⟨hkind, ev.payloadBytes, ev.payload, envBytes, hints, rc, o.inp, o.art,
    r0, ids, ann, o.exe.1, o.exe.2, hext, rfl, hclm, inputs_resolve htext, hing,
    ⟨hdec, eqRaw, heqRaw, hhints⟩, henvRoot, hroleAddr,
    replayRouteCertBytes_sound hrep, hbuild, hchk, hshape, hr0, hids, hann, htf, hgs⟩

end IxCC.Exe.Cert
