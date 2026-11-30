import IxCC.Exe
import IxCC.X86.Exe.Cert
import IxCC.CompileClaim
import IxCC.Recheck.OptReplayCore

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

/-- Result of building a certified standalone executable. -/
structure BuiltCertifiedExe where
  bytes : ByteArray
  claim : CompileClaim
  coreSize : Nat
  payloadSize : Nat
  placement : X86.Exe.Placement
  deriving Inhabited

/-- Build a hardened `.ix.cert` v1 certified standalone executable from a verified
artifact `a`, its certificate text `certText`, its policy, and the `.ixe` /
equations bytes to embed in `.ix.cert`. -/
def buildCertifiedExe (inp : Recheck.Input) (rootSelection : List String)
    (policy : CompilePolicy) (certText : String) (a : Recheck.Artifact)
    (exeKind : ExeKind) (layout : X86.Exe.Layout)
    (envBytes eqBytes : ByteArray) : Except Err BuiltCertifiedExe := do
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
  }
  let payloadBytes := payload.encode
  let bytes ← (attachTrailer core payloadBytes).mapError fun e =>
    Exe.err "exe.cert.attach" e.render
  unless checkTrailer core payloadBytes bytes do
    throw (Exe.err "exe.cert.attach" "certified executable failed trailer self-check")
  pure { bytes, claim, coreSize := core.size, payloadSize := payloadBytes.size, placement }

/-- Summary of a successfully verified certified executable. -/
structure VerifiedExe where
  claim : CompileClaim
  exeKind : ExeKind
  layout : X86.Exe.Layout
  rootNames : List String
  coreSize : Nat
  payloadSize : Nat
  objectSize : Nat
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
`ixcc/rc-cert/2`, `ixcc/opt-cert/1`, `ixcc/rc-opt-cert/1`). -/
def tableCertOfText (policy : CompilePolicy) (certText : String) :
    Except String Src.Table.TableCert :=
  match policy with
  | .immortal | .zeroRc =>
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
certificate format (including `"ixcc/opt-cert/1"` and `"ixcc/rc-opt-cert/1"`). -/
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
  | .immortal | .zeroRc =>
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

/-- Verify decoded Ixon v5 `Definition.asserts` (`EM-0`) for any certified certificate format. -/
def checkCertDefAsserts (cfg : Recheck.Config) (inp : Recheck.Input)
    (policy : CompilePolicy) (certText : String) : Bool :=
  if (inp.kernel.rd.assertsMap inp.program).toList.isEmpty then true
  else
    match policy with
    | .immortal | .zeroRc =>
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
(`"ixcc/cert/1"`, `"ixcc/rc-cert/2"`, `"ixcc/opt-cert/1"`, `"ixcc/rc-opt-cert/1"`). -/
def verifyProgramAny (cfg : Recheck.Config) (P : Src.Program) (c : CompileClaim)
    (certText : String) : Bool :=
  c.checkWellFormed &&
    match P.roots.head? with
    | some (rootAddr, _) =>
      if rootAddr == c.target then
        match c.policy with
        | .immortal =>
          if OptReplay.isOptCertText certText then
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
              match Recheck.RcReplay.run cfg P cert with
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

/-- Replay the certificate according to `policy` (and certificate format tag) to
obtain the checked `Recheck.Artifact`. -/
def replayArtifact (cfg : Recheck.Config) (prog : Src.Program)
    (policy : CompilePolicy) (certText : String) : Except Err Recheck.Artifact :=
  match policy with
  | .immortal =>
    if OptReplay.isOptCertText certText then do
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
      let rcArt ← Recheck.RcReplay.run cfg prog cert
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

/-- Convert an `Option` to `Except Err` using error `e`. -/
def optionToExcept {α : Type} (e : Err) : Option α → Except Err α
  | some a => .ok a
  | none => .error e

/-- Require a boolean predicate, returning `e` when `false`. -/
def requireBool (cond : Bool) (e : Err) : Except Err Unit :=
  if cond then .ok () else .error e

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

/-- Single-parse, single-replay certificate verification for `verifyExeBytes`.
Parses `certText` once and replays `Recheck.run` / `Recheck.runWithContracts` /
`Recheck.RcReplay.run` / `OptReplay.runOpt` / `OptReplay.runOptWithContracts` /
`OptReplay.runOptRc` once, while checking the exact same logical invariants as
`checkCertSeedClosure`, `checkCertCanonicalRelevance`, `checkCertDefAsserts`,
`replayArtifact`, and `verifyProgramAny` (`verifyCertSinglePass_ok_iff`). -/
def verifyCertSinglePass (cfg : Recheck.Config) (inp : Recheck.Input)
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
      let optArt ← OptReplay.runOpt cfg inp.program cert
      let () ← requireBool
        ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
          (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk)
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
        ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
          (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk)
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
        ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
          (OptReplay.checkOptWithReading inp.kernel.rd optArt cert).isOk)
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
        ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
          (Recheck.DefAsserts.checkWithReading inp.kernel.rd a cert).isOk)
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
        ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
          (OptReplay.checkRcOptWithReading inp.kernel.rd rcOptArt cert).isOk)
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
      let rcArt ← Recheck.RcReplay.run cfg inp.program cert
      let () ← requireBool
        ((inp.kernel.rd.assertsMap inp.program).toList.isEmpty ||
          (Recheck.DefAsserts.checkRcWithReading inp.kernel.rd rcArt cert).isOk)
        (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
      let a ← rcArt.toRecheckArtifact cert
      let () ← requireBool (checkPlainRcClaimFields inp.program claim rcArt)
        (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
      pure a

/-- Reference five-pass certificate check (the five independent checks fused by
`verifyCertSinglePass`). -/
def verifyCertMultiPass (cfg : Recheck.Config) (inp : Recheck.Input)
    (claim : CompileClaim) (certText : String)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err Recheck.Artifact := do
  let _ ← (checkCertSeedClosure inp claim.target claim.policy certText limits).mapError fun e =>
    Exe.err "exe.cert.kf4" e
  let () ← requireBool (checkCertCanonicalRelevance cfg inp claim.policy certText)
    (Exe.err "exe.cert.relevance" "canonical relevance check failed")
  let () ← requireBool (checkCertDefAsserts cfg inp claim.policy certText)
    (Exe.err "exe.cert.asserts" "Definition.asserts check failed")
  let a ← replayArtifact cfg inp.program claim.policy certText
  let () ← requireBool (verifyProgramAny cfg inp.program claim certText)
    (Exe.err "exe.cert.claim" "CompileClaim.verifyProgram failed")
  pure a

/-- Deterministically verify a hardened `.ix.cert` v1 certified executable from
its raw file bytes (plus optional external `.ixe` closure and equations JSON
bytes when omitted from or cross-checked against `.ix.cert`). -/
def verifyExeBytes (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits) :
    Except Err VerifiedExe := do
  let (coreSz, payloadBytes) ← (extractTrailer exeBytes).mapError fun e =>
    Exe.err "exe.cert.trailer" e.render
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
  let a ← verifyCertSinglePass cfg inp claim certText limits
  let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
  let expectedCore ← rebuildExpectedCore a payload.exeKind layout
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
  }

end IxCC.Exe.Cert
