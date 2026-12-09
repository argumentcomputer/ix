import IxCC.Exe
import IxCC.X86.Exe.Cert
import IxCC.CompileClaim
import IxCC.Recheck.Bytes
import IxCC.Recheck.Rc.BytesReplay
import IxCC.Recheck.OptReplayCore
import IxCC.Recheck.BigNatReplayCore

/-! # End-to-End Certified Executable Builder & Verifier (`ixcc verify-exe`)

Connects `CompileClaim` (with `KF-4` + `SP-0` logical seed-closure kernel
acceptance and `N5` resource mode checking) to hardened `.ix.cert` v1
standalone Linux x86-64 executables (`X86.Exe.Cert`):

- `buildCertifiedExe`: wraps a checked standalone executable core (`Exe.build`
  or `Exe.buildMachine`) with a hardened `.ix.cert` v1 trailer (strict `0xCC`
  RX page-tail trap sled, page-aligned non-alloc `.ix.cert` section, exact
  `.shstrtab`, flush 3-entry ELF64 section header table).
- `verifyExeBytes`: deterministically validates a certified executable from its
  bytes alone (or with optional external `--closure` / `--equations`):
  1. Strictly parses the 3-section ELF64 trailer and `0xCC` RX page-tail sled
     (`X86.Exe.Cert.extractTrailer`).
  2. Decodes the canonical `.ix.cert` v1 payload (`Payload.decode`) and
     `CompileClaim` wire bytes (`CompileClaim.ofClaimBytes`).
  3. Runs full `Recheck.ingress`, `KF-4` pure logical seed-closure checking
     under committed `preludeFor` + committed `defaultBinding` + `N5` mode
     checking (`CompileClaim.checkCertSeedClosure`), canonical relevance
     (`Stage A`), Ixon v5 `Definition.asserts` (`EM-0`), and `Recheck.run` /
     `runWithContracts` / `RcReplay.run` + `CompileClaim.verifyProgram`.
  4. Deterministically re-assembles `expectedCore` via `Exe.build` or
     `Exe.buildMachine` (`planFor` + `assembleFor` + `checkFor` + `Shell.check`).
  5. Checks exact whole-image equality via `X86.Exe.Cert.checkTrailer` (blocking
     ANY core modification, RX page-tail code smuggling, header forgery, or
     trailing garbage).

End-to-end soundness theorems live in `IxCC.Exe.Cert.Proof`. -/

set_option autoImplicit false

namespace IxCC

/-! ## Deterministic static quality metrics and Mode `0x02` header binding

Shared by `IxCC.Exe.Cert` (CLI Mode `0x02` builder & verifier), `IxCC.VerifySound`,
and `IxCCCorrect.VerifySoundShipped`. -/

/-- Static instruction + terminator count over the laid-out typed x86 program. -/
def staticProgramCost (prog : X86.Program) : Nat :=
  prog.blocks.toList.foldl (fun acc b => acc + b.instructions.size + 1) 0

/-- Maximum single-function stack frame footprint (checked minimal frame size
plus 8-byte return address) across all functions in `xl`. -/
def maxFrameBytes (xl : Xv.LProgram) : Nat :=
  xl.funcs.toList.foldl
    (fun acc f => max acc (Xv.Stacking.FrameLayout.expectedSize f.facts + 8)) 0

/-- Deterministic static quality metric computation from `a`, `core`, and `policyTier`. -/
def computeQualityMetrics (a : Recheck.Artifact) (core : ByteArray) (policyTier : Nat := 0) :
    QualityMetrics :=
  { codeBytes := a.backend.encoded.text.size
    staticCost := staticProgramCost a.backend.program
    maxStackBytes := maxFrameBytes a.xl
    elfBytes := core.size
    policyTier }

/-- `MetricsMatch a core m`: `m` is the exact deterministic static quality
metrics of artifact `a` and core executable `core` at a valid certified policy
tier (`0` = zero-RC / immortal, `1` = plain-RC). -/
def MetricsMatch (a : Recheck.Artifact) (core : ByteArray) (m : QualityMetrics) : Prop :=
  ∃ policyTier, (policyTier = 0 ∨ policyTier = 1) ∧
    m = computeQualityMetrics a core policyTier

/-- Pure deterministic check binding a decoded `.ix.cert` mode `0x02` payload
(`CertMode02Payload`) to `core`, `(envAddr, roleTableAddr, targetAddr)`,
`layout`, and static `QualityMetrics`. -/
def checkMode02Header (p : X86.Exe.Cert.CertMode02Payload)
    (core : ByteArray) (envAddr roleTableAddr targetAddr : Ixon.Address)
    (layout : X86.Exe.Layout) (metrics : QualityMetrics) : Bool :=
  p.coreHash == Ixon.Address.blake3Pure (X86.Exe.Cert.zeroShdr core) &&
  p.claimEnvAddr == envAddr &&
  p.roleTableAddr == roleTableAddr &&
  p.targetAddr == targetAddr &&
  p.layout.stack == layout.stack &&
  p.layout.region == layout.region &&
  p.metrics == metrics

theorem checkMode02Header_ok {p : X86.Exe.Cert.CertMode02Payload} {core : ByteArray}
    {envAddr roleTableAddr targetAddr : Ixon.Address}
    {layout : X86.Exe.Layout} {metrics : QualityMetrics}
    (h : checkMode02Header p core envAddr roleTableAddr targetAddr layout metrics = true) :
    p.coreHash = Ixon.Address.blake3Pure (X86.Exe.Cert.zeroShdr core) ∧
    p.claimEnvAddr = envAddr ∧
    p.roleTableAddr = roleTableAddr ∧
    p.targetAddr = targetAddr ∧
    p.layout = layout ∧
    p.metrics = metrics := by
  unfold checkMode02Header at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hcore, henv⟩, hrole⟩, htgt⟩, hstack⟩, hreg⟩, hmet⟩ := h
  have hlay : p.layout = layout := by
    cases hp : p.layout; cases hl : layout
    simp only [hp, hl] at hstack hreg
    rw [hstack, hreg]
  exact ⟨hcore, henv, hrole, htgt, hlay, hmet⟩

end IxCC

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.X86.Exe.Cert

/-- The policy the claim of a certified executable binds, for a certificate `check-cert`'s
verifier accepted (`certText`, with its artifact `a`): `plainRc` for a plain-RC certificate; for a
zero-RC one, `zeroRc` when the program selects the zero-RC policy, once the contract recheck that
claim stands on (`Recheck.runWithContracts`, which `verify-exe` replays for it) has accepted the
certificate, else `immortal` (a program that selects plain RC, compiled under the immortal
policy). A refusal by that recheck is an error (`exe.cert.policy`), never a weaker label, and so
is a certificate that does not parse (its reader's error). -/
def policyOfArtifact (cfg : Recheck.Config) (inp : Recheck.Input) (a : Recheck.Artifact)
    (isPlainRc : Bool) (certText : String) : Except Err CompilePolicy :=
  if isPlainRc then .ok .plainRc
  else if BigNatReplay.isBigNatCertText certText then do
    let cert ← BigNatReplay.BigNatReplayCert.parse certText
    unless cert.lib.isSome do
      throw (Exe.err "exe.cert.bignat"
        "embedded BigNat certificate must carry its compiled BigNat library")
    pure .immortal
  else if OptReplay.isOptCertText certText then do
    let cert ← OptReplay.OptReplayCert.parse certText
    if Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc then
      match OptReplay.runOptWithContracts cfg inp.program cert with
      | .ok _ => pure .zeroRc
      | .error e =>
        throw (Exe.err "exe.cert.policy"
          s!"the program selects the zero-RC policy, and the contract recheck its claim stands on \
            refused the certificate ({e.render})")
    else pure .immortal
  else do
    let cert ← Recheck.Cert.ofText certText
    if Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc then
      match Recheck.runWithContracts cfg inp.program cert with
      | .ok _ => pure .zeroRc
      | .error e =>
        throw (Exe.err "exe.cert.policy"
          s!"the program selects the zero-RC policy, and the contract recheck its claim stands on \
            refused the certificate ({e.render})")
    else pure .immortal

/-- Policy tier tag for `QualityMetrics` (`0` = zero-RC / immortal, `1` = plain-RC). -/
def policyTierOf : CompilePolicy → Nat
  | .plainRc => 1
  | .immortal | .zeroRc => 0

/-- Result of building a certified standalone executable. -/
structure BuiltCertifiedExe where
  bytes : ByteArray
  claim : CompileClaim
  coreSize : Nat
  payloadSize : Nat
  placement : X86.Exe.Placement
  certMode : UInt8 := modeRecheck
  certLevel : CertLevel := .replayOnly
  coreHash? : Option Ixon.Address := none
  metrics? : Option IxCC.QualityMetrics := none
  deriving Inhabited

/-- Build a hardened `.ix.cert` v1 (Mode `0x01`) certified standalone executable
from a verified artifact `a`, its certificate text `certText`, its policy, and
the `.ixe` / equations bytes to embed in `.ix.cert`. The trailer records the trap-allowing route
when `trapAllowed` is set, and always for a standard-input executable, and ships the shape
certificate `shapeBytes` (`Shape.Codec.encode`) the verifier checks at the recorded level. -/
def buildCertifiedExe (inp : Recheck.Input) (rootSelection : List String)
    (policy : CompilePolicy) (route : Route) (certText : String) (a : Recheck.Artifact)
    (exeKind : ExeKind) (layout : X86.Exe.Layout)
    (envBytes eqBytes : ByteArray)
    (certLevel : CertLevel := .replayOnly) (trapAllowed : Bool := false)
    (shapeBytes : ByteArray := ByteArray.empty) :
    Except Err BuiltCertifiedExe := do
  let some (target, _) := inp.program.roots.head?
    | throw (Exe.err "exe.cert.root" "ingested program has no root")
  let some root := a.roots.head?
    | throw (Exe.err "exe.cert.root" "artifact has no root")
  let (core, placement) ← match exeKind with
    | .plain =>
      let ⟨_, certExe⟩ ← Exe.build a layout
      pure (certExe.bytes, certExe.plan.placement)
    | .machine =>
      let L : X86.Exe.Machine.Layout := { stack := layout.stack, region := layout.region }
      let ⟨_, certExe⟩ ← Exe.buildMachine a L
      pure (certExe.checked.bytes, certExe.checked.plan.placement)
    | .bytes =>
      let ⟨_, certExe⟩ ← Exe.buildBytesFor a layout (allowArr := policy == .plainRc)
      pure (certExe.checked.bytes, certExe.checked.plan.placement)
  let claim : CompileClaim := {
    env := inp.env.root
    roleTable := inp.env.bindingAddress
    target
    policy
    abiArity := root.params
    elfHash := Ixon.Address.blake3Pure a.object
  }
  let payload : Payload := {
    exeKind
    stack := layout.stack
    region := layout.region
    rootNames := rootSelection
    claimBytes := claim.toClaimBytes
    certBytes := certText.toUTF8
    envBytes
    eqBytes
    certLevel
    trapAllowed := trapAllowed || exeKind == .bytes
    shapeBytes
    route
  }
  let payloadBytes := payload.encode
  let bytes ← (attachTrailer core payloadBytes).mapError fun e =>
    Exe.err "exe.cert.attach" e.render
  unless checkTrailer core payloadBytes bytes do
    throw (Exe.err "exe.cert.attach" "certified executable failed trailer self-check")
  pure { bytes, claim, coreSize := core.size, payloadSize := payloadBytes.size, placement, certLevel }

/-- Package an already-assembled checked core executable into a hardened
`.ix.cert` Mode `0x02` succinct envelope (`CertMode02Payload`) carrying
`coreHash`, `claimEnvAddr`, `roleTableAddr`, `targetAddr`, `layout`, static
`QualityMetrics`, `certLevel`, and the self-contained verification bundle `innerPayload`. -/
def buildMode02FromCore (core : ByteArray) (claim : CompileClaim) (a : Recheck.Artifact)
    (layout : X86.Exe.Layout) (innerPayload : Payload)
    (certKind : CertKind := .soundness)
    (proofProtocol : ProofProtocol := .goldilocksIxAggr2)
    (proofBytes : ByteArray := ByteArray.empty) :
    Except Err (ByteArray × Nat × Ixon.Address × IxCC.QualityMetrics) := do
  let some roleTableAddr := claim.roleTable
    | throw (Exe.err "exe.cert.env" "mode 0x02 requires a role-bound environment")
  let coreHash := Ixon.Address.blake3Pure (zeroShdr core)
  let metrics := IxCC.computeQualityMetrics a core (policyTierOf claim.policy)
  let m02 : CertMode02Payload := {
    coreHash
    claimEnvAddr := claim.env
    roleTableAddr
    targetAddr := claim.target
    layout
    metrics
    certKind
    proofProtocol
    proofBytes
    bundleBytes := innerPayload.encode
    certLevel := innerPayload.certLevel
  }
  let payloadBytes := encodeMode02Payload m02
  let bytes ← (attachTrailer core payloadBytes).mapError fun e =>
    Exe.err "exe.cert.attach" e.render
  unless checkTrailer core payloadBytes bytes do
    throw (Exe.err "exe.cert.attach" "certified executable failed mode 0x02 trailer self-check")
  pure (bytes, payloadBytes.size, coreHash, metrics)

/-- Build a hardened `.ix.cert` Mode `0x02` (`CertMode02Payload`) certified
standalone executable binding `coreHash`, `claimEnvAddr`, `roleTableAddr`,
`targetAddr`, `layout`, static `QualityMetrics`, `certLevel`, and the self-contained
verification bundle. -/
def buildCertifiedExeMode02 (inp : Recheck.Input) (rootSelection : List String)
    (policy : CompilePolicy) (route : Route) (certText : String) (a : Recheck.Artifact)
    (exeKind : ExeKind) (layout : X86.Exe.Layout)
    (envBytes eqBytes : ByteArray)
    (certKind : CertKind := .soundness)
    (proofProtocol : ProofProtocol := .goldilocksIxAggr2)
    (proofBytes : ByteArray := ByteArray.empty)
    (certLevel : CertLevel := .replayOnly) (trapAllowed : Bool := false)
    (shapeBytes : ByteArray := ByteArray.empty) :
    Except Err BuiltCertifiedExe := do
  let some (target, _) := inp.program.roots.head?
    | throw (Exe.err "exe.cert.root" "ingested program has no root")
  let some root := a.roots.head?
    | throw (Exe.err "exe.cert.root" "artifact has no root")
  let (core, placement) ← match exeKind with
    | .plain =>
      let ⟨_, certExe⟩ ← Exe.build a layout
      pure (certExe.bytes, certExe.plan.placement)
    | .machine =>
      let L : X86.Exe.Machine.Layout := { stack := layout.stack, region := layout.region }
      let ⟨_, certExe⟩ ← Exe.buildMachine a L
      pure (certExe.checked.bytes, certExe.checked.plan.placement)
    | .bytes =>
      let ⟨_, certExe⟩ ← Exe.buildBytesFor a layout (allowArr := policy == .plainRc)
      pure (certExe.checked.bytes, certExe.checked.plan.placement)
  let claim : CompileClaim := {
    env := inp.env.root
    roleTable := inp.env.bindingAddress
    target
    policy
    abiArity := root.params
    elfHash := Ixon.Address.blake3Pure a.object
  }
  let innerPayload : Payload := {
    exeKind
    stack := layout.stack
    region := layout.region
    rootNames := rootSelection
    claimBytes := claim.toClaimBytes
    certBytes := certText.toUTF8
    envBytes
    eqBytes
    certLevel
    trapAllowed := trapAllowed || exeKind == .bytes
    shapeBytes
    route
  }
  let (bytes, payloadSize, coreHash, metrics) ←
    buildMode02FromCore core claim a layout innerPayload certKind proofProtocol proofBytes
  pure {
    bytes, claim, coreSize := core.size, payloadSize, placement,
    certMode := modeSuccinct, certLevel, coreHash? := some coreHash, metrics? := some metrics
  }

/-- Verifier-supplied trust anchor for `--bignat` (`ixcc/bignat-cert/1`) certificates.
Both fields default to `none`, which fails closed on every BigNat certificate so
an untrusted certificate can never authenticate its own embedded `CompiledBigNatLib`. -/
structure BigNatTrust where
  expectedDigest? : Option Ixon.Address := none
  trustedLib? : Option Rt.BigNat.CompiledBigNatLib := none
  deriving Inhabited

/-- Resolve the `CompiledBigNatLib` to replay for a BigNat certificate `cert` under
verifier-supplied `trust`:
* Fails closed when both `trust.trustedLib?` and `trust.expectedDigest?` are `none`.
* When `trust.expectedDigest? = some expectedDig` (and `trustedLib? = none`), requires
  `cert.bigNatLibDigest == expectedDig` and `cert.lib = some embLib` (`BigNatReplay.run`
  then verifies `bigNatLibDigest embLib == cert.bigNatLibDigest == expectedDig`).
* When `trust.trustedLib? = some extLib`, replays strictly with `extLib` after verifying
  `cert.bigNatLibDigest == bigNatLibDigest extLib`, matching `expectedDigest?` if also
  given, and checking that any embedded `cert.lib` agrees with the trusted digest. -/
def resolveBigNatLib (trust : BigNatTrust) (cert : BigNatReplay.BigNatReplayCert) :
    Except Err Rt.BigNat.CompiledBigNatLib :=
  match trust.trustedLib?, trust.expectedDigest? with
  | none, none =>
    .error (Exe.err "exe.cert.bignat"
      "BigNat certificate refused without verifier-supplied --bignat-lib or --expect-bignat-digest")
  | none, some expectedDig =>
    if cert.bigNatLibDigest != expectedDig then
      .error (Exe.err "exe.cert.bignat"
        s!"BigNat library digest {cert.bigNatLibDigest.toHex} does not match expected {expectedDig.toHex}")
    else
      match cert.lib with
      | some embLib => .ok embLib
      | none =>
        .error (Exe.err "exe.cert.bignat"
          "embedded BigNat certificate omits compiled BigNat library")
  | some extLib, none =>
    let extDig := BigNatReplay.bigNatLibDigest extLib
    if cert.bigNatLibDigest != extDig then
      .error (Exe.err "exe.cert.bignat"
        s!"BigNat library digest {cert.bigNatLibDigest.toHex} does not match trusted library digest {extDig.toHex}")
    else
      match cert.lib with
      | some embLib =>
        if BigNatReplay.bigNatLibDigest embLib == extDig then .ok extLib
        else .error (Exe.err "exe.cert.bignat"
          "embedded BigNat library digest disagrees with trusted --bignat-lib")
      | none => .ok extLib
  | some extLib, some expectedDig =>
    let extDig := BigNatReplay.bigNatLibDigest extLib
    if extDig != expectedDig then
      .error (Exe.err "exe.cert.bignat"
        s!"trusted --bignat-lib digest {extDig.toHex} does not match --expect-bignat-digest {expectedDig.toHex}")
    else if cert.bigNatLibDigest != expectedDig then
      .error (Exe.err "exe.cert.bignat"
        s!"BigNat library digest {cert.bigNatLibDigest.toHex} does not match expected {expectedDig.toHex}")
    else
      match cert.lib with
      | some embLib =>
        if BigNatReplay.bigNatLibDigest embLib == expectedDig then .ok extLib
        else .error (Exe.err "exe.cert.bignat"
          "embedded BigNat library digest disagrees with expected digest")
      | none => .ok extLib

/-- The weakest x86-64 tier a typed program runs on. `beyondV3` is a program with a row
neither tier admits (AES-NI or PCLMULQDQ: `Op.isaTier` assigns no row to AVX2). -/
inductive RequiredIsa where
  | base
  | v3
  | beyondV3
  deriving DecidableEq, Repr, Inhabited

def requiredIsaOf (p : X86.Program) : RequiredIsa :=
  if Xv.Select.IsaTarget.base.programAllows p then .base
  else if Xv.Select.IsaTarget.v3.programAllows p then .v3
  else .beyondV3

def RequiredIsa.render : RequiredIsa → String
  | .base => "x86-64 base"
  | .v3 => "x86-64-v3"
  | .beyondV3 => "beyond x86-64-v3 (AES-NI or PCLMULQDQ rows)"

/-- Whether a processor of tier `t` runs a program requiring `r`. -/
def RequiredIsa.within : RequiredIsa → Xv.Select.IsaTarget → Bool
  | .base, _ => true
  | .v3, t => t == .v3
  | .beyondV3, _ => false

/-- Summary of a successfully verified certified executable. `requiredIsa` is read off the
program the verifier's own replay produced (`requiredIsaOf`), so it is the tier of the shipped
code, not a trailer field. -/
structure VerifiedExe where
  claim : CompileClaim
  exeKind : ExeKind
  layout : X86.Exe.Layout
  rootNames : List String
  coreSize : Nat
  payloadSize : Nat
  objectSize : Nat
  requiredIsa : RequiredIsa
  certMode : UInt8 := modeRecheck
  certLevel : CertLevel := .replayOnly
  coreHash? : Option Ixon.Address := none
  metrics? : Option IxCC.QualityMetrics := none
  mode02? : Option CertMode02Payload := none
  isBigNat : Bool := false
  bigNatLibDigest? : Option Ixon.Address := none
  deriving Repr, Inhabited

/-- Resolve `.ixe` closure bytes from `.ix.cert` and optional external `--closure`. -/
def resolveEnvBytes (payload : Payload) (extEnv? : Option ByteArray) : Except Err ByteArray :=
  match extEnv? with
  | some ext =>
    if payload.envBytes.isEmpty || payload.envBytes == ext then .ok ext
    else .error (Exe.err "exe.cert.env" "external --closure disagrees with embedded closure bytes")
  | none =>
    if payload.envBytes.isEmpty then
      .error (Exe.err "exe.cert.env" ".ix.cert omits closure bytes; supply --closure")
    else .ok payload.envBytes

/-- Resolve equations JSON bytes from `.ix.cert` and optional external `--equations`. -/
def resolveEqBytes (payload : Payload) (extEq? : Option ByteArray) : Except Err ByteArray :=
  match extEq? with
  | some ext =>
    if payload.eqBytes.isEmpty || payload.eqBytes == ext then .ok ext
    else .error (Exe.err "exe.cert.eq" "external --equations disagrees with embedded equations bytes")
  | none =>
    if payload.eqBytes.isEmpty then
      .error (Exe.err "exe.cert.eq" ".ix.cert omits equations bytes; supply --equations")
    else .ok payload.eqBytes

/-- Parse and validate equations JSON bytes. -/
def parseEquationsJson (eqRaw : ByteArray) : Except Err Lean.Json :=
  match String.fromUTF8? eqRaw with
  | none => .error (Exe.err "exe.cert.utf8" "invalid UTF-8 in equations JSON")
  | some eqText =>
    match Src.Hints.checkJsonText eqText >>= fun () => Lean.Json.parse eqText with
    | .ok j => .ok j
    | .error e => .error (Exe.err "exe.cert.eq" s!"invalid equations JSON: {e}")

/-- Extract the `TableCert` from any certified certificate format (`ixcc/cert/1`,
`ixcc/rc-cert/2`, `ixcc/opt-cert/1`, `ixcc/rc-opt-cert/1`, `ixcc/bignat-cert/1`). -/
def tableCertOfText (policy : CompilePolicy) (certText : String) :
    Except String Src.Table.TableCert :=
  match policy with
  | .immortal =>
    if BigNatReplay.isBigNatCertText certText then
      (·.base.table) <$> BigNatReplay.BigNatReplayCert.ofText certText
    else if OptReplay.isOptCertText certText then
      (·.base.table) <$> OptReplay.OptReplayCert.ofText certText
    else
      CompileClaim.tableCertOfText policy certText
  | .zeroRc =>
    if OptReplay.isOptCertText certText then
      (·.base.table) <$> OptReplay.OptReplayCert.ofText certText
    else
      CompileClaim.tableCertOfText policy certText
  | .plainRc =>
    if OptReplay.isRcOptCertText certText then
      (·.rc.base.table) <$> OptReplay.RcOptReplayCert.ofText certText
    else
      CompileClaim.tableCertOfText policy certText

/-- Verify the seed closure `S = {target} ∪ theorems(table)` for any certified
certificate format (including `"ixcc/opt-cert/1"`, `"ixcc/rc-opt-cert/1"`,
and `"ixcc/bignat-cert/1"`). -/
def checkCertSeedClosure (inp : Recheck.Input) (target : Ixon.Address)
    (policy : CompilePolicy) (certText : String)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except String (Σ tc : Src.Table.TableCert, CompileClaim.ClosureAccepted inp target tc limits) := do
  let tc ← tableCertOfText policy certText
  let acc ← CompileClaim.checkSeedClosure inp target tc limits
  pure ⟨tc, acc⟩

/-- Verify canonical relevance (`Stage A`) for any certified certificate format. -/
def checkCertCanonicalRelevance (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (certText : String) : Bool :=
  match policy with
  | .immortal =>
    if BigNatReplay.isBigNatCertText certText then
      match BigNatReplay.BigNatReplayCert.ofText certText with
      | .ok cert => Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance
      | .error _ => false
    else if OptReplay.isOptCertText certText then
      match OptReplay.OptReplayCert.ofText certText with
      | .ok cert => Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance
      | .error _ => false
    else
      CompileClaim.checkCertCanonicalRelevance cfg inp policy certText
  | .zeroRc =>
    if OptReplay.isOptCertText certText then
      match OptReplay.OptReplayCert.ofText certText with
      | .ok cert => Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance
      | .error _ => false
    else
      CompileClaim.checkCertCanonicalRelevance cfg inp policy certText
  | .plainRc =>
    if OptReplay.isRcOptCertText certText then
      match OptReplay.RcOptReplayCert.ofText certText with
      | .ok cert => Recheck.checkCanonicalRelevance cfg inp cert.rc.base.table cert.rc.base.relevance
      | .error _ => false
    else
      CompileClaim.checkCertCanonicalRelevance cfg inp policy certText

/-- Verify decoded Ixon v5 `Definition.asserts` (`EM-0`) and written `@borrowed`/`@unique`
ownership contracts (`Own.Plain.writtenHonouredE`, O1) for any certified certificate format. -/
def checkCertDefAsserts (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (certText : String)
    (bigNatTrust : BigNatTrust := {}) : Bool :=
  match policy with
  | .immortal =>
    if BigNatReplay.isBigNatCertText certText then
      match BigNatReplay.BigNatReplayCert.ofText certText with
      | .ok cert =>
        match resolveBigNatLib bigNatTrust cert with
        | .ok lib =>
          match BigNatReplay.run cfg lib inp.program cert with
          | .ok a => (BigNatReplay.checkBigNatWithReading inp.kernel.rd a cert).isOk
          | .error _ => false
        | .error _ => false
      | .error _ => false
    else if OptReplay.isOptCertText certText then
      match OptReplay.OptReplayCert.ofText certText with
      | .ok cert =>
        match OptReplay.runOpt cfg inp.program cert with
        | .ok a => (OptReplay.checkOptWithReading inp.kernel.rd a cert).isOk
        | .error _ => false
      | .error _ => false
    else
      CompileClaim.checkCertDefAsserts cfg inp policy certText
  | .zeroRc =>
    if OptReplay.isOptCertText certText then
      match OptReplay.OptReplayCert.ofText certText with
      | .ok cert =>
        match OptReplay.runOpt cfg inp.program cert with
        | .ok a => (OptReplay.checkOptWithReading inp.kernel.rd a cert).isOk
        | .error _ => false
      | .error _ => false
    else
      CompileClaim.checkCertDefAsserts cfg inp policy certText
  | .plainRc =>
    if OptReplay.isRcOptCertText certText then
      match OptReplay.RcOptReplayCert.ofText certText with
      | .ok cert =>
        match OptReplay.runOptRc cfg inp.program cert with
        | .ok a => (OptReplay.checkRcOptWithReading inp.kernel.rd a cert).isOk
        | .error _ => false
      | .error _ => false
    else
      CompileClaim.checkCertDefAsserts cfg inp policy certText

/-- Verify a `CompileClaim` against `P` for any certified certificate format
(`"ixcc/cert/1"`, `"ixcc/rc-cert/2"`, `"ixcc/opt-cert/1"`, `"ixcc/rc-opt-cert/1"`,
and verifier-pinned `"ixcc/bignat-cert/1"`). -/
def verifyProgramAny (cfg : Recheck.Config) (P : Src.Program) (c : CompileClaim)
    (certText : String) (bigNatTrust : BigNatTrust := {}) : Bool :=
  c.checkWellFormed &&
    match P.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == c.target then
        match c.policy with
        | .immortal =>
          if BigNatReplay.isBigNatCertText certText then
            match BigNatReplay.BigNatReplayCert.ofText certText with
            | .ok cert =>
              match resolveBigNatLib bigNatTrust cert with
              | .ok lib =>
                match BigNatReplay.run cfg lib P cert with
                | .ok a =>
                  match a.roots.head? with
                  | some root =>
                    CompileClaim.checkImmortalRoot a.front.src root &&
                      (root.params == c.abiArity) &&
                      (Ixon.Address.blake3Pure a.object == c.elfHash)
                  | none => false
                | .error _ => false
              | .error _ => false
            | .error _ => false
          else if OptReplay.isOptCertText certText then
            match OptReplay.OptReplayCert.ofText certText with
            | .ok cert =>
              match OptReplay.runOpt cfg P cert with
              | .ok a =>
                match a.roots.head? with
                | some root =>
                  CompileClaim.checkImmortalRoot a.front.src root &&
                    (root.params == c.abiArity) &&
                    (Ixon.Address.blake3Pure a.object == c.elfHash)
                | none => false
              | .error _ => false
            | .error _ => false
          else
            match Recheck.Cert.ofText certText with
            | .ok cert =>
              match Recheck.run cfg P cert with
              | .ok a =>
                match a.roots.head? with
                | some root =>
                  CompileClaim.checkImmortalRoot a.src root &&
                    (root.params == c.abiArity) &&
                    (Ixon.Address.blake3Pure a.object == c.elfHash)
                | none => false
              | .error _ => false
            | .error _ => false
        | .zeroRc =>
          if OptReplay.isOptCertText certText then
            match OptReplay.OptReplayCert.ofText certText with
            | .ok cert =>
              match OptReplay.runOptWithContracts cfg P cert with
              | .ok a =>
                match a.roots.head? with
                | some root =>
                  CompileClaim.checkImmortalRoot a.front.src root &&
                    (Own.Plain.selectRcPolicyForSrc a.front.src a.front.fir == .zeroRc) &&
                    (root.params == c.abiArity) &&
                    (Ixon.Address.blake3Pure a.object == c.elfHash)
                | none => false
              | .error _ => false
            | .error _ => false
          else
            match Recheck.Cert.ofText certText with
            | .ok cert =>
              match Recheck.runWithContracts cfg P cert with
              | .ok a =>
                match a.roots.head? with
                | some root =>
                  CompileClaim.checkImmortalRoot a.src root &&
                    (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc) &&
                    (root.params == c.abiArity) &&
                    (Ixon.Address.blake3Pure a.object == c.elfHash)
                | none => false
              | .error _ => false
            | .error _ => false
        | .plainRc =>
          if OptReplay.isRcOptCertText certText then
            match OptReplay.RcOptReplayCert.ofText certText with
            | .ok cert =>
              match OptReplay.runOptRc cfg P cert with
              | .ok a =>
                match a.roots.head? with
                | some root =>
                  CompileClaim.checkPlainRcRoot a.front.src root &&
                    (root.params == c.abiArity) &&
                    (Ixon.Address.blake3Pure a.backend.object == c.elfHash)
                | none => false
              | .error _ => false
            | .error _ => false
          else
            match Recheck.RcReplay.Cert.ofText certText with
            | .ok cert =>
              match Recheck.RcReplay.runUnified cfg P cert with
              | .ok a =>
                match a.roots.head? with
                | some root =>
                  CompileClaim.checkPlainRcRoot a.front.src root &&
                    (root.params == c.abiArity) &&
                    (Ixon.Address.blake3Pure a.backend.object == c.elfHash)
                | none => false
              | .error _ => false
            | .error _ => false
      else false
    | none => false

/-- Convert an `Option` to `Except Err` using error `e`. -/
def optionToExcept {α : Type} (e : Err) : Option α → Except Err α
  | some a => .ok a
  | none => .error e

/-- Require a boolean predicate, returning `e` when `false`. -/
def requireBool (cond : Bool) (e : Err) : Except Err Unit :=
  if cond then .ok () else .error e

/-- Replay the certificate according to `policy` (and certificate format tag) to
obtain the checked `Recheck.Artifact`. -/
def replayArtifact (cfg : Recheck.Config) (prog : Src.Program)
    (policy : CompilePolicy) (certText : String)
    (bigNatTrust : BigNatTrust := {}) : Except Err Recheck.Artifact :=
  match policy with
  | .immortal =>
    if BigNatReplay.isBigNatCertText certText then do
      let cert ← (BigNatReplay.BigNatReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.parse" e
      let lib ← resolveBigNatLib bigNatTrust cert
      let bnArt ← BigNatReplay.run cfg lib prog cert
      pure bnArt.toRecheckArtifact
    else if OptReplay.isOptCertText certText then do
      let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.parse" e
      let optArt ← OptReplay.runOpt cfg prog cert
      pure optArt.toRecheckArtifact
    else do
      let cert ← Recheck.Cert.ofText certText
      Recheck.run cfg prog cert
  | .zeroRc =>
    if OptReplay.isOptCertText certText then do
      let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.parse" e
      let optArt ← OptReplay.runOptWithContracts cfg prog cert
      unless Own.Plain.selectRcPolicyForSrc optArt.front.src optArt.front.fir == .zeroRc do
        throw (Exe.err "exe.cert.policy" "program does not select zeroRc policy")
      pure optArt.toRecheckArtifact
    else do
      let cert ← Recheck.Cert.ofText certText
      let art ← Recheck.runWithContracts cfg prog cert
      unless Own.Plain.selectRcPolicyForSrc art.src art.front.fir == .zeroRc do
        throw (Exe.err "exe.cert.policy" "program does not select zeroRc policy")
      pure art
  | .plainRc =>
    if OptReplay.isRcOptCertText certText then do
      let cert ← (OptReplay.RcOptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.parse" e
      let rcOptArt ← OptReplay.runOptRc cfg prog cert
      pure rcOptArt.toRecheckArtifact
    else do
      let cert ← (Recheck.RcReplay.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.parse" e
      let rcArt ← Recheck.RcReplay.runUnified cfg prog cert
      rcArt.toRecheckArtifact cert

/-- Deterministically re-assemble the checked ELF core bytes for `kind` and `layout`. -/
def rebuildExpectedCore (a : Recheck.Artifact) (kind : ExeKind)
    (layout : X86.Exe.Layout) : Except Err ByteArray :=
  match kind with
  | .plain => do
    let ⟨_, certExe⟩ ← Exe.build a layout
    pure certExe.bytes
  | .machine => do
    let L : X86.Exe.Machine.Layout := { stack := layout.stack, region := layout.region }
    let ⟨_, certExe⟩ ← Exe.buildMachine a L
    pure certExe.checked.bytes
  | .bytes =>
    throw (Exe.err "exe.cert.kind"
      "a standard-input executable is verified by verifyExeBytesStdin, which checks its root's claim")

/-- Check the `CompileClaim` fields (`WellFormed`, target match, root shape,
arity, and ELF object BLAKE3 hash) against an already-replayed immortal or
zero-RC `Recheck.Artifact`. -/
def checkImmortalClaimFields (prog : Src.Program) (claim : CompileClaim)
    (a : Recheck.Artifact) : Bool :=
  claim.checkWellFormed &&
    match prog.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == claim.target then
        match a.roots.head? with
        | some root =>
          CompileClaim.checkImmortalRoot a.src root &&
            (root.params == claim.abiArity) &&
            (Ixon.Address.blake3Pure a.object == claim.elfHash)
        | none => false
      else false
    | none => false

/-- Check the `CompileClaim` fields (`WellFormed`, target match, root shape,
arity, and ELF object BLAKE3 hash) against an already-replayed plain-RC
`Recheck.RcReplay.Artifact`. -/
def checkPlainRcClaimFields (prog : Src.Program) (claim : CompileClaim)
    (rcArt : Recheck.RcReplay.Artifact) : Bool :=
  claim.checkWellFormed &&
    match prog.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == claim.target then
        match rcArt.roots.head? with
        | some root =>
          CompileClaim.checkPlainRcRoot rcArt.front.src root &&
            (root.params == claim.abiArity) &&
            (Ixon.Address.blake3Pure rcArt.backend.object == claim.elfHash)
        | none => false
      else false
    | none => false

/-- Check the `CompileClaim` fields (`WellFormed`, target match, root shape,
arity, and ELF object BLAKE3 hash) against an already-replayed optimized
immortal or zero-RC `OptReplay.OptArtifact`. -/
def checkOptImmortalClaimFields (prog : Src.Program) (claim : CompileClaim)
    (a : OptReplay.OptArtifact) : Bool :=
  claim.checkWellFormed &&
    match prog.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == claim.target then
        match a.roots.head? with
        | some root =>
          CompileClaim.checkImmortalRoot a.front.src root &&
            (root.params == claim.abiArity) &&
            (Ixon.Address.blake3Pure a.object == claim.elfHash)
        | none => false
      else false
    | none => false

/-- Check the `CompileClaim` fields (`WellFormed`, target match, root shape,
arity, and ELF object BLAKE3 hash) against an already-replayed optimized
plain-RC `OptReplay.RcOptArtifact`. -/
def checkRcOptClaimFields (prog : Src.Program) (claim : CompileClaim)
    (rcOptArt : OptReplay.RcOptArtifact) : Bool :=
  claim.checkWellFormed &&
    match prog.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == claim.target then
        match rcOptArt.roots.head? with
        | some root =>
          CompileClaim.checkPlainRcRoot rcOptArt.front.src root &&
            (root.params == claim.abiArity) &&
            (Ixon.Address.blake3Pure rcOptArt.backend.object == claim.elfHash)
        | none => false
      else false
    | none => false

/-- Check the `CompileClaim` fields (`WellFormed`, target match, root shape,
arity, and ELF object BLAKE3 hash) against an already-replayed certified `--bignat`
`BigNatReplay.BigNatArtifact`. -/
def checkBigNatClaimFields (prog : Src.Program) (claim : CompileClaim)
    (a : BigNatReplay.BigNatArtifact) : Bool :=
  claim.checkWellFormed &&
    match prog.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == claim.target then
        match a.roots.head? with
        | some root =>
          CompileClaim.checkImmortalRoot a.front.src root &&
            (root.params == claim.abiArity) &&
            (Ixon.Address.blake3Pure a.object == claim.elfHash)
        | none => false
      else false
    | none => false

/-- Typed replay outcome of `verifyCertSinglePassTyped`, preserving the exact
route-specific artifact (including `Recheck.RcReplay.Front` on plain-RC routes
rather than erasing it to an immortal `Recheck.Front`). -/
inductive VerifiedReplay where
  | zero (cert : Recheck.Cert) (art : Recheck.Artifact)
  | opt (cert : OptReplay.OptReplayCert) (art : OptReplay.OptArtifact)
  | plainRc (cert : Recheck.RcReplay.Cert) (art : Recheck.RcReplay.Artifact)
      (recheck : Recheck.Artifact)
  | rcOpt (cert : OptReplay.RcOptReplayCert) (art : OptReplay.RcOptArtifact)
  | bigNat (cert : BigNatReplay.BigNatReplayCert) (lib : Rt.BigNat.CompiledBigNatLib)
      (art : BigNatReplay.BigNatArtifact)

/-- Project a `VerifiedReplay` to its unified `Recheck.Artifact` view. -/
def VerifiedReplay.toRecheckArtifact : VerifiedReplay → Recheck.Artifact
  | .zero _ a => a
  | .opt _ a => a.toRecheckArtifact
  | .plainRc _ _ a => a
  | .rcOpt _ a => a.toRecheckArtifact
  | .bigNat _ _ a => a.toRecheckArtifact

/-- Single-parse, single-replay certificate verification returning the exact typed
`VerifiedReplay` witness (preserving `Recheck.RcReplay.Front`, `OptArtifact`, and
`RcOptArtifact` for grounded shape verification without duplicate replay). -/
def verifyCertSinglePassTyped (cfg : Recheck.Config) (inp : Recheck.Input)
    (claim : CompileClaim) (certText : String)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) :
    Except Err VerifiedReplay :=
  match claim.policy with
  | .immortal =>
    if BigNatReplay.isBigNatCertText certText then do
      let cert ← (BigNatReplay.BigNatReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let lib ← resolveBigNatLib bigNatTrust cert
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let bnArt ← BigNatReplay.run cfg lib inp.program cert
      let () ← requireBool
        (BigNatReplay.checkBigNatWithReading inp.kernel.rd bnArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkBigNatClaimFields inp.program claim bnArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure (.bigNat cert lib bnArt)
    else if OptReplay.isOptCertText certText then do
      let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let optArt ← OptReplay.runOpt cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkOptImmortalClaimFields inp.program claim optArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure (.opt cert optArt)
    else do
      let cert ← (Recheck.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e.render
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let a ← Recheck.run cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkImmortalClaimFields inp.program claim a)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure (.zero cert a)
  | .zeroRc =>
    if OptReplay.isOptCertText certText then do
      let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let optArt ← OptReplay.runOptWithContracts cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (Own.Plain.selectRcPolicyForSrc optArt.front.src optArt.front.fir == .zeroRc)
        (Exe.err "exe.cert.policy" "program does not select zeroRc policy")
      let () ← requireBool (checkOptImmortalClaimFields inp.program claim optArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure (.opt cert optArt)
    else do
      let cert ← (Recheck.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e.render
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let a ← Recheck.runWithContracts cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc)
        (Exe.err "exe.cert.policy" "program does not select zeroRc policy")
      let () ← requireBool (checkImmortalClaimFields inp.program claim a)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure (.zero cert a)
  | .plainRc =>
    if OptReplay.isRcOptCertText certText then do
      let cert ← (OptReplay.RcOptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.rc.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.rc.base.table cert.rc.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let rcOptArt ← OptReplay.runOptRc cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkRcOptClaimFields inp.program claim rcOptArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure (.rcOpt cert rcOptArt)
    else do
      let cert ← (Recheck.RcReplay.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let rcArt ← Recheck.RcReplay.runUnified cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let a ← rcArt.toRecheckArtifact cert
      let () ← requireBool (checkPlainRcClaimFields inp.program claim rcArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure (.plainRc cert rcArt a)

/-- Single-parse, single-replay certificate verification for `verifyExeBytes`.
Parses `certText` once and replays `Recheck.run` / `Recheck.runWithContracts` /
`Recheck.RcReplay.runUnified` / `OptReplay.runOpt` / `OptReplay.runOptWithContracts` /
`OptReplay.runOptRc` / `BigNatReplay.run` once, while checking the exact same
logical invariants as `checkCertSeedClosure`, `checkCertCanonicalRelevance`,
`checkCertDefAsserts`, `replayArtifact`, and `verifyProgramAny`
(`verifyCertSinglePass_ok_iff`). -/
def verifyCertSinglePass (cfg : Recheck.Config) (inp : Recheck.Input)
    (claim : CompileClaim) (certText : String)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) :
    Except Err Recheck.Artifact :=
  match claim.policy with
  | .immortal =>
    if BigNatReplay.isBigNatCertText certText then do
      let cert ← (BigNatReplay.BigNatReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let lib ← resolveBigNatLib bigNatTrust cert
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let bnArt ← BigNatReplay.run cfg lib inp.program cert
      let () ← requireBool
        (BigNatReplay.checkBigNatWithReading inp.kernel.rd bnArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkBigNatClaimFields inp.program claim bnArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure bnArt.toRecheckArtifact
    else if OptReplay.isOptCertText certText then do
      let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let optArt ← OptReplay.runOpt cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkOptImmortalClaimFields inp.program claim optArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure optArt.toRecheckArtifact
    else do
      let cert ← (Recheck.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e.render
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let a ← Recheck.run cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkImmortalClaimFields inp.program claim a)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure a
  | .zeroRc =>
    if OptReplay.isOptCertText certText then do
      let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let optArt ← OptReplay.runOptWithContracts cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (Own.Plain.selectRcPolicyForSrc optArt.front.src optArt.front.fir == .zeroRc)
        (Exe.err "exe.cert.policy" "program does not select zeroRc policy")
      let () ← requireBool (checkOptImmortalClaimFields inp.program claim optArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure optArt.toRecheckArtifact
    else do
      let cert ← (Recheck.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e.render
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let a ← Recheck.runWithContracts cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc)
        (Exe.err "exe.cert.policy" "program does not select zeroRc policy")
      let () ← requireBool (checkImmortalClaimFields inp.program claim a)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure a
  | .plainRc =>
    if OptReplay.isRcOptCertText certText then do
      let cert ← (OptReplay.RcOptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.rc.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.rc.base.table cert.rc.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let rcOptArt ← OptReplay.runOptRc cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkRcOptClaimFields inp.program claim rcOptArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure rcOptArt.toRecheckArtifact
    else do
      let cert ← (Recheck.RcReplay.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let rcArt ← Recheck.RcReplay.runUnified cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let a ← rcArt.toRecheckArtifact cert
      let () ← requireBool (checkPlainRcClaimFields inp.program claim rcArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure a

/-- Reference five-pass certificate check (the five independent checks fused by
`verifyCertSinglePass`). -/
def verifyCertMultiPass (cfg : Recheck.Config) (inp : Recheck.Input)
    (claim : CompileClaim) (certText : String)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) :
    Except Err Recheck.Artifact := do
  let _ ← (checkCertSeedClosure inp claim.target claim.policy certText limits).mapError fun e =>
    Exe.err "exe.cert.kf4" e
  let () ← requireBool (checkCertCanonicalRelevance cfg inp claim.policy certText)
    (Exe.err "exe.cert.relevance" "canonical relevance check failed")
  let () ← requireBool (checkCertDefAsserts cfg inp claim.policy certText bigNatTrust)
    (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
  let a ← replayArtifact cfg inp.program claim.policy certText bigNatTrust
  let () ← requireBool (verifyProgramAny cfg inp.program claim certText bigNatTrust)
    (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
  pure a

/-- Inspect the 8-byte `.ix.cert` magic header and mode byte (`0x01` replay,
`0x02` succinct envelope). -/
def payloadModeOf (payloadBytes : ByteArray) : Except CertError UInt8 := do
  unless 9 ≤ payloadBytes.size do throw .badMagic
  if payloadBytes.extract 0 8 == certMagicV1 then throw .oldFormat
  if payloadBytes.extract 0 8 == certMagicV2 then throw .oldFormatV2
  unless payloadBytes.extract 0 8 == certMagic do throw .badMagic
  match payloadBytes[8]? with
  | some m => pure m
  | none => throw .badMagic

/-- Peek the certification level recorded in a hardened `.ix.cert` executable's trailer
(Mode `0x01` byte `[9]` high nibble, or Mode `0x02` header byte `[11]` cross-checked
against the inner Mode `0x01` bundle byte `[9]` high nibble). -/
def trailerCertLevel (exeBytes : ByteArray) : Except Err CertLevel := do
  let (_, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
    Exe.err "exe.cert.trailer" e.render
  let mode ← (payloadModeOf payloadBytes).mapError fun e =>
    Exe.err "exe.cert.payload" e.render
  if mode == modeRecheck then do
    let payload ← (Payload.decode payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    pure payload.certLevel
  else if mode == modeSuccinct then do
    let m02 ← (decodeMode02Payload payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let payload ← (Payload.decode m02.bundleBytes).mapError fun e =>
      Exe.err "exe.cert.payload" s!"mode 0x02 bundle: {e.render}"
    let () ← requireBool (m02.certLevel == payload.certLevel)
      (Exe.err "exe.cert.level"
        "mode 0x02 header certLevel disagrees with inner bundle certLevel")
    pure payload.certLevel
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-- The decoded payload of a hardened `.ix.cert` executable's trailer: the mode `0x01` payload, or
the mode `0x02` envelope's inner bundle. -/
def trailerPayload (exeBytes : ByteArray) : Except Err Payload := do
  let (_, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
    Exe.err "exe.cert.trailer" e.render
  let mode ← (payloadModeOf payloadBytes).mapError fun e =>
    Exe.err "exe.cert.payload" e.render
  if mode == modeRecheck then do
    let payload ← (Payload.decode payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    pure payload
  else if mode == modeSuccinct then do
    let m02 ← (decodeMode02Payload payloadBytes).mapError fun e =>
      Exe.err "exe.cert.payload" e.render
    let payload ← (Payload.decode m02.bundleBytes).mapError fun e =>
      Exe.err "exe.cert.payload" s!"mode 0x02 bundle: {e.render}"
    pure payload
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-- Whether the trailer records the trap-allowing route (byte `[9]` high-nibble bit 2). -/
def trailerTrapAllowed (exeBytes : ByteArray) : Except Err Bool :=
  (trailerPayload exeBytes).map (·.trapAllowed)

/-- Core deterministic verifier returning both the `VerifiedExe` summary and the
exact typed `VerifiedReplay` witness (so `verifyExeBytesGrounded` can verify a
route-accurate `SrcShape` certificate — including `Recheck.RcReplay.Front` on
plain-RC routes — in a single pass with zero duplicate replay). -/
def verifyExeBytesTyped (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) :
    Except Err (VerifiedExe × VerifiedReplay) := do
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
    let rep ← verifyCertSinglePassTyped cfg inp claim certText limits bigNatTrust
    let a := rep.toRecheckArtifact
    let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
    let expectedCore ← rebuildExpectedCore a payload.exeKind layout
    let () ← requireBool (coreSz == expectedCore.size && checkTrailer expectedCore payloadBytes exeBytes)
      (Exe.err "exe.cert.trailer" CertError.trailerMismatch.render)
    let isBn := (claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText
    let bnDig? :=
      if isBn then
        match BigNatReplay.BigNatReplayCert.ofText certText with
        | .ok c => some c.bigNatLibDigest
        | .error _ => none
      else none
    pure ({
      claim
      exeKind := payload.exeKind
      layout
      rootNames := payload.rootNames
      coreSize := expectedCore.size
      payloadSize := payloadBytes.size
      objectSize := a.object.size
      requiredIsa := requiredIsaOf a.backend.program
      certMode := modeRecheck
      certLevel := payload.certLevel
      isBigNat := isBn
      bigNatLibDigest? := bnDig?
    }, rep)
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
    let rep ← verifyCertSinglePassTyped cfg inp claim certText limits bigNatTrust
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
    let isBn := (claim.policy == .immortal) && BigNatReplay.isBigNatCertText certText
    let bnDig? :=
      if isBn then
        match BigNatReplay.BigNatReplayCert.ofText certText with
        | .ok c => some c.bigNatLibDigest
        | .error _ => none
      else none
    pure ({
      claim
      exeKind := payload.exeKind
      layout
      rootNames := payload.rootNames
      coreSize := expectedCore.size
      payloadSize := payloadBytes.size
      objectSize := a.object.size
      requiredIsa := requiredIsaOf a.backend.program
      certMode := modeSuccinct
      certLevel := payload.certLevel
      coreHash? := some m02.coreHash
      metrics? := some metrics
      mode02? := some m02
      isBigNat := isBn
      bigNatLibDigest? := bnDig?
    }, rep)
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-- Core deterministic verifier returning both the `VerifiedExe` summary and the
exact replayed `Recheck.Artifact`. -/
def verifyExeBytesCore (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) :
    Except Err (VerifiedExe × Recheck.Artifact) :=
  (fun p => (p.1, p.2.toRecheckArtifact)) <$>
    verifyExeBytesTyped exeBytes extEnv? extEq? limits bigNatTrust

/-- Deterministically verify a hardened `.ix.cert` (Mode `0x01` replay OR Mode
`0x02` replay-backed envelope) certified executable from its raw file bytes (plus
optional external `.ixe` closure and equations JSON bytes when omitted from or
cross-checked against `.ix.cert`, and optional verifier-supplied `bigNatTrust`
required to accept `"ixcc/bignat-cert/1"` certificates). -/
def verifyExeBytes (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) :
    Except Err VerifiedExe :=
  (·.1) <$> verifyExeBytesCore exeBytes extEnv? extEq? limits bigNatTrust

/-! ## Standard-input executables (`--stdin`)

The same verification for a payload of kind `bytes`, with the claim's root check
for a `ByteArray` root (`checkBytesRoot`) in place of the all-`Nat` one
(`CompileClaim.checkImmortalRoot`, `checkPlainRcRoot`), and the core rebuilt by
`Exe.buildBytes`. `verifyExeBytes` itself refuses a payload of that kind (its
`rebuildExpectedCore`), so its statement is unchanged. -/

/-- The claim's root check for a standard-input executable: one `ByteArray`
parameter (`Exe.rootParamByteArray`) and a result the shell renders. -/
def checkBytesRoot (src : Src.Program) (root : Recheck.Root) : Bool :=
  Exe.rootParamByteArray src root &&
    match root.ty with
    | some (sig, ty) => CompileClaim.isImmortalViewType sig ty
    | none => false

/-- `checkImmortalClaimFields` and `checkPlainRcClaimFields` for a standard-input
executable, over the replayed source, roots and object. -/
def checkBytesClaimFields (prog : Src.Program) (claim : CompileClaim) (src : Src.Program)
    (roots : List Recheck.Root) (object : ByteArray) : Bool :=
  claim.checkWellFormed &&
    match prog.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == claim.target then
        match roots.head? with
        | some root =>
          checkBytesRoot src root && (root.params == claim.abiArity) &&
            (Ixon.Address.blake3Pure object == claim.elfHash)
        | none => false
      else false
    | none => false

/-- `policyOfArtifact` for a standard-input executable (`--stdin`): supports zero-RC /
immortal, plain-RC (`RcReplay.runUnifiedBytes`), and certified `--opt`
(`OptReplay.runOptBytes` / `OptReplay.runOptWithContractsBytes` / `OptReplay.runOptRcBytes`). -/
def policyOfArtifactBytes (cfg : Recheck.Config) (inp : Recheck.Input) (a : Recheck.Artifact)
    (isPlainRc : Bool) (certText : String) : Except Err CompilePolicy :=
  if isPlainRc then
    if OptReplay.isRcOptCertText certText then do
      let cert ← (OptReplay.RcOptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.policy" e
      match OptReplay.runOptRcBytes cfg inp.program cert with
      | .ok _ => pure .plainRc
      | .error e =>
        throw (Exe.err "exe.cert.policy"
          s!"plain-RC --opt stdin certificate recheck refused ({e.render})")
    else do
      let cert ← (RcReplay.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.policy" e
      match RcReplay.runUnifiedBytes cfg inp.program cert with
      | .ok _ => pure .plainRc
      | .error e =>
        throw (Exe.err "exe.cert.policy"
          s!"plain-RC stdin certificate recheck refused ({e.render})")
  else if OptReplay.isOptCertText certText then do
    let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
      Exe.err "exe.cert.policy" e
    if Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc then
      match OptReplay.runOptWithContractsBytes cfg inp.program cert with
      | .ok _ => pure .zeroRc
      | .error e =>
        throw (Exe.err "exe.cert.policy"
          s!"the program selects the zero-RC policy, and the contract --opt stdin recheck \
            refused the certificate ({e.render})")
    else pure .immortal
  else do
    let cert ← Recheck.Cert.ofText certText
    if Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc then
      match Recheck.runWithContractsBytes cfg inp.program cert with
      | .ok _ => pure .zeroRc
      | .error e =>
        throw (Exe.err "exe.cert.policy"
          s!"the program selects the zero-RC policy, and the contract recheck its claim stands on \
            refused the certificate ({e.render})")
    else pure .immortal

/-- `verifyCertSinglePass` for a standard-input executable's claim
(`checkBytesClaimFields`), replaying under `Recheck.runBytes` /
`Recheck.runWithContractsBytes`, `RcReplay.runUnifiedBytes`,
`OptReplay.runOptBytes` / `OptReplay.runOptWithContractsBytes`, or
`OptReplay.runOptRcBytes`. -/
def verifyCertSinglePassBytes (cfg : Recheck.Config) (inp : Recheck.Input)
    (claim : CompileClaim) (certText : String)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err Recheck.Artifact :=
  match claim.policy with
  | .immortal =>
    if OptReplay.isOptCertText certText then do
      let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let optArt ← OptReplay.runOptBytes cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool
        (checkBytesClaimFields inp.program claim optArt.front.src optArt.roots optArt.backend.object)
        (Exe.err "exe.cert.claim" "the standard-input claim's fields do not check")
      pure optArt.toRecheckArtifact
    else do
      let cert ← (Recheck.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e.render
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let a ← Recheck.runBytes cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (checkBytesClaimFields inp.program claim a.src a.roots a.object)
        (Exe.err "exe.cert.claim" "the standard-input claim's fields do not check")
      pure a
  | .zeroRc =>
    if OptReplay.isOptCertText certText then do
      let cert ← (OptReplay.OptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let optArt ← OptReplay.runOptWithContractsBytes cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (Own.Plain.selectRcPolicyForSrc optArt.front.src optArt.front.fir == .zeroRc)
        (Exe.err "exe.cert.policy" "program does not select zeroRc policy")
      let () ← requireBool
        (checkBytesClaimFields inp.program claim optArt.front.src optArt.roots optArt.backend.object)
        (Exe.err "exe.cert.claim" "the standard-input claim's fields do not check")
      pure optArt.toRecheckArtifact
    else do
      let cert ← (Recheck.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e.render
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.table cert.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let a ← Recheck.runWithContractsBytes cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool (Own.Plain.selectRcPolicyForSrc a.src a.front.fir == .zeroRc)
        (Exe.err "exe.cert.policy" "program does not select zeroRc policy")
      let () ← requireBool (checkBytesClaimFields inp.program claim a.src a.roots a.object)
        (Exe.err "exe.cert.claim" "the standard-input claim's fields do not check")
      pure a
  | .plainRc =>
    if OptReplay.isRcOptCertText certText then do
      let cert ← (OptReplay.RcOptReplayCert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.rc.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.rc.base.table cert.rc.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let rcOptArt ← OptReplay.runOptRcBytes cfg inp.program cert
      let () ← requireBool
        (OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let () ← requireBool
        (checkBytesClaimFields inp.program claim rcOptArt.front.src rcOptArt.roots rcOptArt.backend.object)
        (Exe.err "exe.cert.claim" "the standard-input claim's fields do not check")
      pure rcOptArt.toRecheckArtifact
    else do
      let cert ← (RcReplay.Cert.ofText certText).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let _ ← (CompileClaim.checkSeedClosure inp claim.target cert.base.table limits).mapError fun e =>
        Exe.err "exe.cert.kf4" e
      let () ← requireBool (Recheck.checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance)
        (Exe.err "exe.cert.relevance" "canonical relevance check failed")
      let rcArt ← RcReplay.runUnifiedBytes cfg inp.program cert
      let () ← requireBool
        (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert).isOk
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let a ← rcArt.toRecheckArtifactBytes cert
      let () ← requireBool
        (checkBytesClaimFields inp.program claim rcArt.front.src rcArt.roots rcArt.backend.object)
        (Exe.err "exe.cert.claim" "the standard-input claim's fields do not check")
      pure a

/-- **`verifyExeBytes` for a standard-input executable** (Mode `0x01` replay OR Mode `0x02`
replay-backed envelope): requires `payload.exeKind == .bytes`, checks the claim by
`verifyCertSinglePassBytes` (zero-RC, plain-RC, `--opt`, plain-RC `--opt`), and rebuilds the
core via `Exe.buildBytesFor`. -/
def verifyExeBytesStdin (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExe := do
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
    pure {
      claim
      exeKind := payload.exeKind
      layout
      rootNames := payload.rootNames
      coreSize := expectedCore.size
      payloadSize := payloadBytes.size
      objectSize := a.object.size
      requiredIsa := requiredIsaOf a.backend.program
      certMode := modeRecheck
      certLevel := payload.certLevel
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
    pure {
      claim
      exeKind := payload.exeKind
      layout
      rootNames := payload.rootNames
      coreSize := expectedCore.size
      payloadSize := payloadBytes.size
      objectSize := a.object.size
      requiredIsa := requiredIsaOf a.backend.program
      certMode := modeSuccinct
      certLevel := payload.certLevel
      coreHash? := some m02.coreHash
      metrics? := some metrics
      mode02? := some m02
    }
  else
    throw (Exe.err "exe.cert.payload" (CertError.unsupportedMode mode).render)

/-- Inspect whether an `.ix.cert` (Mode `0x01` or Mode `0x02`) executable's payload has
`exeKind == .bytes`. -/
def isBytesExePayload (exeBytes : ByteArray) : Bool :=
  match extractTrailer exeBytes with
  | .ok (_, payloadBytes) =>
    match payloadModeOf payloadBytes with
    | .ok m =>
      if m == modeRecheck then
        match Payload.decode payloadBytes with
        | .ok payload => payload.exeKind == .bytes
        | .error _ => false
      else if m == modeSuccinct then
        match decodeMode02Payload payloadBytes with
        | .ok m02 =>
          match Payload.decode m02.bundleBytes with
          | .ok payload => payload.exeKind == .bytes
          | .error _ => false
        | .error _ => false
      else false
    | .error _ => false
  | .error _ => false

/-- The verifier for an executable of any kind: `verifyExeBytesStdin` for a
standard-input executable, `verifyExeBytes` for the others. -/
def verifyExeBytesAny (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (bigNatTrust : BigNatTrust := {}) :
    Except Err VerifiedExe :=
  if isBytesExePayload exeBytes then verifyExeBytesStdin exeBytes extEnv? extEq? limits
  else verifyExeBytes exeBytes extEnv? extEq? limits bigNatTrust

end IxCC.Exe.Cert
