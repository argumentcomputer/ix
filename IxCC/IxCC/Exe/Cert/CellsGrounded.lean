import IxCC.Exe.Cert.CellsCheck
import IxCC.Recheck.Rc.CellsBytesReplay
import IxCC.X86.Exe.CellsBytes
import IxCC.CompileClaim
import IxCC.Recheck.Codec.Hints
import IxCC.Recheck.Rc.CellsAsserts
import IxCC.Shape.Codec
import IxCC.Shape.Src.CheckT
import IxCC.Ground.Pipeline
import IxCC.Exe.CertTrapFree
import IxCC.Recheck.Rc.View

/-! # Self-Contained Grounded Counted-Cells `.ix.cert` Verifier (`IxCC.Exe.Cert.CellsGrounded`)

Pure, total, D17-compliant (zero `Lean.Json`, zero proof/grounding-model imports) codec, builder,
and standalone verifier for self-contained grounded counted-cells (`natCells := true`) ELF64
executables carrying a hardened `.ix.cert` Mode `0x03` trailer:

* `modeCellsGrounded` (`0x03`): disjoint from `X86.Exe.Cert.modeRecheck` (`0x01`),
  `X86.Exe.Cert.modeSuccinct` (`0x02`), and bare `CellsCertFile` route tags (`4` / `5`).
* `CellsGroundedPayload`: canonical binary framing carrying `isOpt`, `isaV3`, layout (`stack`,
  `region`), `rootNames`, `CompileClaim` wire bytes, `CellsCert` / `CellsOptCert` bytes,
  embedded closure (`envBytes`), `Src.Hints` sidecar (`eqBytes`), and `SrcShape.Cert`
  (`shapeBytes`), with round-trip (`decode_encode`) and canonicality (`decode_eq`).
* `attachCellsGroundedTrailer` / `buildCellsGroundedExe`: wraps a checked counted-cells ELF core
  with the hardened `.ix.cert` Mode `0x03` trailer and self-checks `X86.Exe.Cert.checkTrailer`.
* `verifyCellsExeBytesGrounded`: verifies a shipped ELF `ByteArray` directly (without requiring an
  external `--closure` when embedded): trailer extraction, canonical payload + `CompileClaim`
  decoding, `Recheck.ingressHints`, `Recheck.NatLib.prepare`, `runCells` / `runOptCells`,
  `exeInput`, `X86.Exe.Cells.writeChecked`, exact `checkTrailer`, user-root `groundCheck` +
  `SrcShape.certOk` / `SrcShape.certOkT` + `shapeRootB`, and `NatLib` `groundNatEntries` +
  per-entry shape, arity, `Bool` enumeration, root-index, and non-library-root-0 gates.
* `verifyCellsExeBytesGrounded_parts`: structural unpacking theorem consumed by
  `IxCCCorrect.CellsGroundedSound`. -/

set_option autoImplicit false

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.Recheck.RcReplay
open IxCC.Recheck.Codec
  (Dec putBool getBool putNat getNat putList getList putBytes getBytes natBound bytes_eq
   getBool_putBool getNat_putNat getList_putList getBytes_putBytes)
open IxCC.Rt.Rc.Array (ListLayout)

/-! ## Section 1: Mode `0x03` Self-Contained Grounded Cells Payload Codec -/

/-- Packaging mode byte `0x03`: self-contained grounded counted-cells `.ix.cert` payload,
disjoint from `X86.Exe.Cert.modeRecheck` (`0x01`) and `X86.Exe.Cert.modeSuccinct` (`0x02`). -/
def modeCellsGrounded : UInt8 := 0x03

/-- Structured contents of a self-contained `.ix.cert` Mode `0x03` counted-cells trailer. -/
structure CellsGroundedPayload where
  isOpt : Bool
  isaV3 : Bool
  stack : Nat
  region : Nat
  rootNames : List String
  claimBytes : ByteArray
  certBytes : ByteArray
  envBytes : ByteArray
  eqBytes : ByteArray
  shapeBytes : ByteArray
  isStdin : Bool := false
  deriving BEq, Repr, Inhabited

namespace CellsGroundedPayload

/-- Well-formedness bounds for canonical encoding via `Recheck.Codec` primitives. -/
def WellFormed (p : CellsGroundedPayload) : Prop :=
  p.stack < natBound ∧
  p.region < natBound ∧
  p.rootNames.length < natBound ∧
  (∀ s ∈ p.rootNames, s.toUTF8.size < natBound) ∧
  p.claimBytes.size < natBound ∧
  p.certBytes.size < natBound ∧
  p.envBytes.size < natBound ∧
  p.eqBytes.size < natBound ∧
  p.shapeBytes.size < natBound

private def putString (s : String) : List UInt8 :=
  putBytes s.toUTF8

private def getString : Dec String := fun bs => do
  let (raw, rest) ← getBytes bs
  let s ← String.fromUTF8? raw
  pure (s, rest)

private theorem putNat_ne_nil (n : Nat) : putNat n ≠ [] := by
  unfold putNat
  split <;> simp

private theorem putString_ne_nil (s : String) : putString s ≠ [] := by
  unfold putString putBytes
  intro h
  exact putNat_ne_nil s.toUTF8.size (List.append_eq_nil_iff.mp h).1

private theorem getString_putString (s : String) (h : s.toUTF8.size < natBound)
    (r : List UInt8) : getString (putString s ++ r) = some (s, r) := by
  unfold getString putString
  have hutf : String.fromUTF8? s.toUTF8 = some s := by
    simp [String.fromUTF8?, String.fromUTF8, s.isValidUTF8]
  simp only [getBytes_putBytes s.toUTF8 h r, bind, Option.bind_some, hutf, pure]

/-- Canonical body bytes of `CellsGroundedPayload` after the 9-byte `certMagic ++ [0x03]`
header. -/
def putBody (p : CellsGroundedPayload) : List UInt8 :=
  putBool p.isOpt ++
  putBool p.isaV3 ++
  putNat p.stack ++
  putNat p.region ++
  putList putString p.rootNames ++
  putBytes p.claimBytes ++
  putBytes p.certBytes ++
  putBytes p.envBytes ++
  putBytes p.eqBytes ++
  putBytes p.shapeBytes ++
  putBool p.isStdin

/-- Body decoder for `CellsGroundedPayload`. -/
def getBody : Dec CellsGroundedPayload := fun bs => do
  let (isOpt, bs) ← getBool bs
  let (isaV3, bs) ← getBool bs
  let (stack, bs) ← getNat bs
  let (region, bs) ← getNat bs
  let (rootNames, bs) ← getList getString bs
  let (claimBytes, bs) ← getBytes bs
  let (certBytes, bs) ← getBytes bs
  let (envBytes, bs) ← getBytes bs
  let (eqBytes, bs) ← getBytes bs
  let (shapeBytes, bs) ← getBytes bs
  let (isStdin, bs) ← getBool bs
  pure ({ isOpt, isaV3, stack, region, rootNames, claimBytes, certBytes,
          envBytes, eqBytes, shapeBytes, isStdin }, bs)

/-- Exact 9-byte header: `X86.Exe.Cert.certMagic` (`"IXCERT\0\3"`) followed by
`modeCellsGrounded` (`0x03`). -/
def headerBytes : List UInt8 :=
  X86.Exe.Cert.certMagic.data.toList ++ [modeCellsGrounded]

/-- Canonically serialize a `CellsGroundedPayload` into `.ix.cert` Mode `0x03` bytes. -/
def encode (p : CellsGroundedPayload) : ByteArray :=
  ⟨(headerBytes ++ putBody p).toArray⟩

/-- Strip the exact 9-byte Mode `0x03` header, returning the payload body bytes. -/
def stripHeader? (bs : ByteArray) : Option (List UInt8) :=
  let l := bs.data.toList
  if l.take headerBytes.length = headerBytes then some (l.drop headerBytes.length)
  else none

/-- Canonical decoder for a `.ix.cert` Mode `0x03` counted-cells payload: rejects wrong magic or
mode byte, truncated fields, invalid UTF-8, trailing bytes, and any non-canonical encoding. -/
def decode (bs : ByteArray) : Except Err CellsGroundedPayload :=
  match stripHeader? bs with
  | none =>
    .error { stage := .exe, code := "exe.cert.payload",
             message := "not a Mode 0x03 grounded counted-cells .ix.cert payload" }
  | some body =>
    match getBody body with
    | some (p, []) =>
      if p.encode.data = bs.data then .ok p
      else .error { stage := .exe, code := "exe.cert.payload",
                    message := "non-canonical Mode 0x03 grounded counted-cells payload" }
    | _ =>
      .error { stage := .exe, code := "exe.cert.payload",
               message := "malformed Mode 0x03 grounded counted-cells payload body" }

theorem getBody_putBody (p : CellsGroundedPayload) (hwf : p.WellFormed) (r : List UInt8) :
    getBody (putBody p ++ r) = some (p, r) := by
  obtain ⟨hstk, hreg, hrlen, hrutf, hcl, hce, henv, heq, hsh⟩ := hwf
  unfold getBody putBody
  simp only [List.append_assoc, bind, Option.bind_some, pure,
    getBool_putBool, getNat_putNat _ _ hstk, getNat_putNat _ _ hreg,
    getList_putList p.rootNames _ hrlen (fun s _ => putString_ne_nil s)
      (fun s hs r' => getString_putString s (hrutf s hs) r'),
    getBytes_putBytes _ hcl, getBytes_putBytes _ hce, getBytes_putBytes _ henv,
    getBytes_putBytes _ heq, getBytes_putBytes _ hsh]

theorem stripHeader?_encode (p : CellsGroundedPayload) :
    stripHeader? p.encode = some (putBody p) := by
  unfold stripHeader? encode
  simp only [List.take_left' rfl, ↓reduceIte, List.drop_left' rfl]

/-- Canonicality: every byte stream accepted by `CellsGroundedPayload.decode` equals `p.encode`. -/
theorem decode_eq {bs : ByteArray} {p : CellsGroundedPayload} (h : decode bs = .ok p) :
    p.encode = bs := by
  unfold decode at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact bytes_eq ‹_›
      · cases h
    · cases h

/-- Round-trip: every well-formed `CellsGroundedPayload` decodes back from `p.encode`. -/
theorem decode_encode (p : CellsGroundedPayload) (hwf : p.WellFormed) :
    decode p.encode = .ok p := by
  unfold decode
  rw [stripHeader?_encode]
  have hb := getBody_putBody p hwf []
  rw [List.append_nil] at hb
  simp [hb]

end CellsGroundedPayload

/-! ## Section 2: Hardened Mode `0x03` Trailer Builder -/

/-- Attach a hardened `.ix.cert` Mode `0x03` trailer carrying `payload` to a checked
counted-cells core executable `coreBytes`, verifying the resulting trailer via `checkTrailer`. -/
def attachCellsGroundedTrailer (coreBytes : ByteArray) (payload : CellsGroundedPayload) :
    Except Err ByteArray := do
  let payloadBytes := payload.encode
  let bytes ← (X86.Exe.Cert.attachTrailer coreBytes payloadBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.attach", message := e.render }
  unless X86.Exe.Cert.checkTrailer coreBytes payloadBytes bytes do
    throw { stage := .exe, code := "exe.cert.attach",
            message := "counted-cells grounded executable failed trailer self-check" }
  pure bytes

/-- Build a self-contained `.ix.cert` Mode `0x03` counted-cells executable from an ingested input,
replayed `CellsArtifact`, encoded certificate bytes (`CellsCert` or `CellsOptCert`), closure/hint
bytes, and encoded `SrcShape.Cert` bytes. -/
def buildCellsGroundedExe (inp : Recheck.Input) (rootSelection : List String)
    (isOpt isaV3 : Bool) (certBytes : ByteArray) (art : CellsArtifact)
    (layout : X86.Exe.Layout) (envBytes eqBytes shapeBytes : ByteArray) :
    Except Err (ByteArray × CompileClaim) := do
  let some (target, _) := inp.program.roots.head?
    | throw { stage := .exe, code := "exe.cert.root", message := "ingested program has no root" }
  let some root := art.roots.head?
    | throw { stage := .exe, code := "exe.cert.root", message := "artifact has no root" }
  let core ← art.buildExe layout
  let claim : CompileClaim := {
    env := inp.env.root
    roleTable := inp.env.bindingAddress
    target
    policy := .plainRc
    abiArity := root.params
    elfHash := Ixon.Address.blake3Pure art.object
  }
  let payload : CellsGroundedPayload := {
    isOpt
    isaV3
    stack := layout.stack
    region := layout.region
    rootNames := rootSelection
    claimBytes := claim.toClaimBytes
    certBytes
    envBytes
    eqBytes
    shapeBytes
  }
  let bytes ← attachCellsGroundedTrailer core payload
  pure (bytes, claim)

/-! ## Section 3: Pure D17 Grounding & Shape Gate Predicates -/

/-- Resolve closure `.ixe` bytes from a Mode `0x03` payload and optional external `--closure`. -/
def resolveCellsEnvBytes (p : CellsGroundedPayload) (extEnv? : Option ByteArray) :
    Except Err ByteArray :=
  match extEnv? with
  | some ext =>
    if p.envBytes.isEmpty || p.envBytes == ext then .ok ext
    else .error { stage := .exe, code := "exe.cert.env",
                  message := "external --closure disagrees with embedded closure bytes" }
  | none =>
    if p.envBytes.isEmpty then
      .error { stage := .exe, code := "exe.cert.env",
               message := ".ix.cert omits closure bytes; supply --closure" }
    else .ok p.envBytes

/-- Resolve `Src.Hints` sidecar bytes from a Mode `0x03` payload and optional external hints. -/
def resolveCellsEqBytes (p : CellsGroundedPayload) (extEq? : Option ByteArray) :
    Except Err ByteArray :=
  match extEq? with
  | some ext =>
    if p.eqBytes.isEmpty || p.eqBytes == ext then .ok ext
    else .error { stage := .exe, code := "exe.cert.eq",
                  message := "external --equations disagrees with embedded equations bytes" }
  | none =>
    if p.eqBytes.isEmpty then
      .error { stage := .exe, code := "exe.cert.eq",
               message := ".ix.cert omits equations bytes; supply --equations" }
    else .ok p.eqBytes

/-- Decidable check that every constructor listed by `sc` for the pinned `Bool` inductive is one of
`boolTrue`/`boolFalse` and declared as a level-monomorphic nullary constructor of `Bool`. -/
def cellsBoolEnumOkB (src : Src.Program) (sc : SrcShape.Cert) : Bool :=
  match src.known.bool with
  | none => true
  | some D =>
    match sc.sig.enums D with
    | none => true
    | some cs =>
      cs.all fun c =>
        (some c == src.known.boolTrue || some c == src.known.boolFalse) &&
        match src.decl? c with
        | some (.ctor _ 0 D' _ 0 0 _) => D' == D
        | _ => false

/-- Decidable check that every `Nat` library entry in `E` has declared parameter count equal to
its primitive's arity. -/
def cellsEntriesDeclaredArityB (src : Src.Program) (E : List Recheck.NatLib.Entry) : Bool :=
  E.all fun ent => Recheck.declaredParams src ent.entry == some ent.op.arity

/-- Decidable check that every `Nat` primitive library entry in `E` is listed in `sc` at its
primitive's arity and canonical first-order result type (`natEntryResTy`). -/
def cellsEntriesShapeOkB (src : Src.Program) (sc : SrcShape.Cert)
    (E : List Recheck.NatLib.Entry) : Bool :=
  E.all fun ent =>
    if Rt.NatCells.natPrims.contains ent.op then
      match IxCC.Correct.natEntryResTy src ent.op with
      | some res => IxCC.Correct.shapeRootB src sc ent.entry ent.op.arity res
      | none => false
    else true

/-- Decidable check that every library entry `E[j]` sits at `src.roots[nUser + j]`. -/
def cellsEntriesRootsOkB (src : Src.Program) (nUser : Nat)
    (E : List Recheck.NatLib.Entry) : Bool :=
  (List.range E.length).all fun j =>
    match E[j]?, src.roots[nUser + j]? with
    | some ent, some (_, c) => c == ent.entry
    | _, _ => false

/-- Decidable check that root 0 (`F.exports[0]?`) is not aliased to any slow `Nat` entry. -/
def cellsNotLib0B (F : Fir.Program) (slow : Rt.NatCells.NatSlow) : Bool :=
  match F.exports[0]? with
  | none => true
  | some root => Rt.NatCells.natPrims.all fun op => slow.entry op != some root

/-! ## Section 4: Self-Contained Grounded Verifier (`verifyCellsExeBytesGrounded`) -/

/-- Typed replay certificate accepted by `verifyCellsExeBytesGrounded`. -/
inductive CellsGroundedCert where
  | unopt (cert : CellsCert)
  | opt (cert : CellsOptCert)

/-- Base front/backend `Recheck.Cert` carried by a `CellsGroundedCert`. -/
def CellsGroundedCert.base : CellsGroundedCert → Recheck.Cert
  | .unopt c => c.base
  | .opt c => c.cells.base

/-- Summary returned by an accepted `verifyCellsExeBytesGrounded` run. -/
structure VerifiedCellsExeGrounded where
  claim : CompileClaim
  abi : IxCC.Correct.Abi
  layout : X86.Exe.Layout
  rootNames : List String
  isOpt : Bool
  isaV3 : Bool
  cert : CellsGroundedCert
  art : CellsArtifact
  input : X86.Exe.Input
  shapeCert : SrcShape.Cert
  isScalarShape : Bool
  coreSize : Nat
  payloadSize : Nat
  objectSize : Nat

private def requireB (cond : Bool) (e : Err) : Except Err Unit :=
  if cond then .ok () else .error e

private def requireSome {α : Type} (e : Err) : Option α → Except Err α
  | some a => .ok a
  | none => .error e

/-- Decode and bound-check the shipped `SrcShape.Cert` bytes. -/
def decodeCellsShape (shapeBytes : ByteArray) : Except Err SrcShape.Cert := do
  let sc ← requireSome
    { stage := .cert, code := "shape.decode",
      message := "the shipped shape certificate does not decode" }
    (Shape.Codec.decode shapeBytes)
  let () ← requireB (decide (sc.insts.length ≤ 4000))
    { stage := .cert, code := "shape.large",
      message := s!"the shipped shape certificate has {sc.insts.length} instances (at most 4000)" }
  pure sc

/-- Replay either unoptimized (`runCells`) or optimized (`runOptCells`) counted-cells certificate
bytes according to `isOpt`. -/
def replayCellsGrounded (isOpt : Bool) (cfg : Recheck.Config) (lib : Recheck.NatLib.Prepared)
    (certBytes : ByteArray) (ll : ListLayout) : Except Err (CellsGroundedCert × CellsArtifact) :=
  if isOpt then do
    let optCert ← decodeCellsOpt certBytes
    let art ← runOptCells cfg lib.input.program optCert lib.entries lib.nUser lib.diags ll
    pure (.opt optCert, art)
  else do
    let cert ← decodeCells certBytes
    let art ← runCells cfg lib.input.program cert lib.entries lib.nUser lib.diags ll
    pure (.unopt cert, art)

/-- Root-0 grounding + trap-free decisions for Mode `0x03`:
* when `isScalarShape = true` (`SrcShape.certOk`), runs scalar `groundCheck` (already trap-free);
* when `isScalarShape = false` (`SrcShape.certOkT`), builds the extended kernel `k'` with
  `IxCC.Correct.arrayLtRecord` and enforces both `groundShapeCheckSrcATB` (array grounding +
  root-0 trap-freedom) and `groundNatEntriesT` (`NatLib` trap-freedom) on `k'`. -/
def checkCellsRootAndTrapFree (lib : Recheck.NatLib.Prepared) (art : CellsArtifact)
    (ann : Src.Relevance.Ann) (root0 : Recheck.Root) (sc : SrcShape.Cert)
    (target : Ixon.Address) (limits : Ix.Kernel.Admission.Limits) (isScalarShape : Bool) :
    Except Err IxCC.Correct.Abi :=
  if isScalarShape then
    (IxCC.Correct.groundCheck lib.input.kernel art.src art.checked ann
        (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) target).mapError fun msg =>
      { stage := .cert, code := "ground.tier1", message := msg }
  else do
    let k' ← (IxCC.Correct.trapFreeKernel lib.input.env lib.input.program
        IxCC.Correct.arrayLtRecord limits).mapError fun msg =>
      { stage := .cert, code := "ground.trapFree", message := msg }
    let abi ← (IxCC.Correct.groundShapeCheckSrcATB lib.input.kernel k' art.src art.checked ann
        (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) sc IxCC.Correct.arrayLtThm
        target).mapError fun msg =>
      { stage := .cert, code := "ground.tier1", message := msg }
    let () ← (IxCC.Correct.groundNatEntriesT k' art.src ann
        (lib.entries.map fun e => (e.op, e.entry, e.thm))
        (IxCC.Correct.ltKeysOf art.src IxCC.Correct.arrayLtThm)).mapError fun msg =>
      { stage := .cert, code := "ground.natlib.trapFree", message := msg }
    pure abi

/-- Enforce Ixon v5 `Definition.asserts` and written ownership contracts on a replayed
counted-cells certificate and artifact. -/
def checkCellsGroundedAsserts (rd : Src.KernelFront.Reading) (cert : CellsGroundedCert)
    (art : CellsArtifact) (ll : ListLayout) : Except Err Unit :=
  match cert with
  | .unopt c => Recheck.DefAsserts.checkCellsWithReading rd art c ll
  | .opt c => Recheck.DefAsserts.checkOptCellsWithReading rd art c ll

/-- **Self-contained grounded verifier for a shipped `.ix.cert` Mode `0x03` counted-cells ELF
image**: requires no external `--closure` or `--equations` when embedded in the trailer, checks
kernel admission (`ingressHints`), `NatLib.prepare`, full `runCells` / `runOptCells` replay,
`CompileClaim.checkSeedClosure` (`KF-4` + committed default role table restriction + `N5` modes),
canonical relevance (`checkCanonicalRelevance`), Ixon v5 `Definition.asserts` and written ownership
contracts (`checkCellsGroundedAsserts`), deterministic `X86.Exe.Cells.writeChecked` re-assembly,
whole-image `checkTrailer`, user-root grounding + trap-freedom (`groundCheck` under scalar
`SrcShape.certOk`, or `trapFreeKernel` + `groundShapeCheckSrcATB` + `groundNatEntriesT` under
`SrcShape.certOkT`), `shapeRootB`, and `NatLib` `groundNatEntries` + shape / arity / `Bool` /
root-index / non-library-root-0 gates. -/
def verifyCellsExeBytesGrounded (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGrounded := do
  let (coreSz, payloadBytes) ← (X86.Exe.Cert.extractTrailer exeBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.trailer", message := e.render }
  let payload ← CellsGroundedPayload.decode payloadBytes
  let () ← requireB (!payload.isStdin)
    { stage := .exe, code := "exe.cert.kind",
      message := "Mode 0x03 payload is a --stdin executable; use verifyCellsExeBytesGroundedBytes" }
  let claim ← requireSome
    { stage := .exe, code := "exe.cert.claim",
      message := "malformed CompileClaim bytes in Mode 0x03 .ix.cert" }
    (CompileClaim.ofClaimBytes payload.claimBytes)
  let () ← requireB (claim.checkWellFormed && decide (claim.policy = .plainRc))
    { stage := .exe, code := "exe.cert.claim",
      message := "CompileClaim failed well-formedness or plainRc policy check" }
  let envBytes ← resolveCellsEnvBytes payload extEnv?
  let eqRaw ← resolveCellsEqBytes payload extEq?
  let hints ← Src.Hints.ofBytes eqRaw
  let selCfg : Recheck.Config := { names := payload.rootNames }
  let roots := CompileClaim.selectTargetRootsH selCfg hints claim.target
  let inp0 ← Recheck.ingressHints envBytes hints roots limits
  let () ← requireB (inp0.env.root == claim.env && inp0.env.bindingAddress == claim.roleTable)
    { stage := .exe, code := "exe.cert.env",
      message := "environment root or roleTable does not match CompileClaim" }
  let lib ← Recheck.NatLib.prepare inp0
  let cfgBase := Recheck.Config.forInput selCfg lib.input
  let cfg : Recheck.Config := {
    cfgBase with
    isa := if payload.isaV3 then some .modern else some .base
    requireIsa := if payload.isaV3 then some .modern else none
  }
  let (cert, art) ← replayCellsGrounded payload.isOpt cfg lib payload.certBytes ll
  let _ ← (CompileClaim.checkSeedClosure lib.input claim.target cert.base.table limits).mapError
    fun e => { stage := .exe, code := "exe.cert.kf4", message := e }
  let () ← requireB
    (Recheck.checkCanonicalRelevance cfg lib.input cert.base.table cert.base.relevance)
    { stage := .exe, code := "exe.cert.relevance", message := "canonical relevance check failed" }
  let () ← checkCellsGroundedAsserts lib.input.kernel.rd cert art ll
  let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
  let input ← art.exeInput layout
  let ce ← (X86.Exe.Cells.writeChecked input).mapError fun e =>
    { stage := .exe, code := "exe.write", message := e.render }
  let () ← requireB
    (coreSz == ce.checked.bytes.size &&
      X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes)
    { stage := .exe, code := "exe.cert.trailer",
      message := X86.Exe.Cert.CertError.trailerMismatch.render }
  let root0 ← requireSome
    { stage := .exe, code := "exe.cert.root", message := "artifact has no root" }
    art.roots.head?
  let () ← requireB
    (root0.params == claim.abiArity && Ixon.Address.blake3Pure art.object == claim.elfHash)
    { stage := .exe, code := "exe.cert.claim",
      message := "replayed counted-cells artifact disagrees with CompileClaim" }
  let sc ← decodeCellsShape payload.shapeBytes
  let isScalarShape := SrcShape.certOk art.src sc
  let () ← requireB (isScalarShape || SrcShape.certOkT art.src sc)
    { stage := .cert, code := "shape.cert",
      message := "the shape certificate does not check" }
  let abi ← checkCellsRootAndTrapFree lib art cert.base.relevance root0 sc claim.target limits
    isScalarShape
  let (_, rootCId) ← requireSome
    { stage := .cert, code := "shape.root", message := "source program has no root" }
    art.src.roots.head?
  let res ← requireSome
    { stage := .cert, code := "shape.root",
      message := "root 0 declared type does not end in a constant" }
    (IxCC.Correct.resTy art.src rootCId)
  let () ← requireB
    (IxCC.Correct.shapeRootB art.src sc rootCId (IxCC.Correct.arityOf art.src rootCId) res)
    { stage := .cert, code := "shape.root",
      message := "shape certificate does not list root 0 at its first-order type" }
  let () ← (IxCC.Correct.groundNatEntries lib.input.kernel art.src cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm))).mapError fun msg =>
    { stage := .cert, code := "ground.natlib", message := msg }
  let () ← requireB (cellsBoolEnumOkB art.src sc)
    { stage := .cert, code := "shape.bool",
      message := "shape certificate Bool enumeration check failed" }
  let () ← requireB (cellsEntriesDeclaredArityB art.src lib.entries)
    { stage := .cert, code := "natlib.arity",
      message := "Nat library entry declared arity mismatch" }
  let () ← requireB (cellsEntriesShapeOkB art.src sc lib.entries)
    { stage := .cert, code := "shape.natlib",
      message := "shape certificate does not cover every Nat library entry" }
  let () ← requireB (cellsEntriesRootsOkB art.src lib.nUser lib.entries)
    { stage := .cert, code := "natlib.roots",
      message := "Nat library entries do not align with source roots" }
  let () ← requireB (cellsNotLib0B art.fir art.slow)
    { stage := .cert, code := "natlib.root0",
      message := "user root 0 aliases a slow Nat library entry" }
  pure {
    claim
    abi
    layout
    rootNames := payload.rootNames
    isOpt := payload.isOpt
    isaV3 := payload.isaV3
    cert
    art
    input
    shapeCert := sc
    isScalarShape
    coreSize := ce.checked.bytes.size
    payloadSize := payloadBytes.size
    objectSize := art.object.size
  }

/-! ## Section 5: Structural Unpacking (`verifyCellsExeBytesGrounded_parts`) -/

private theorem cellsGrounded_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem cellsGrounded_mapError_ok {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {x : Except ε₁ α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

private theorem requireB_ok {cond : Bool} {e : Err} {u : Unit}
    (h : requireB cond e = .ok u) : cond = true := by
  unfold requireB at h
  cases cond with
  | false => cases h
  | true => rfl

private theorem requireSome_ok {α : Type} {e : Err} {o : Option α} {a : α}
    (h : requireSome e o = .ok a) : o = some a := by
  unfold requireSome at h
  cases o with
  | none => cases h
  | some x => cases h; rfl

/-- Unpack `replayCellsGrounded` into either unoptimized `runCells` or optimized `runOptCells`. -/
theorem replayCellsGrounded_parts {isOpt : Bool} {cfg : Recheck.Config}
    {lib : Recheck.NatLib.Prepared} {certBytes : ByteArray} {ll : ListLayout}
    {cert : CellsGroundedCert} {art : CellsArtifact}
    (h : replayCellsGrounded isOpt cfg lib certBytes ll = .ok (cert, art)) :
    (isOpt = false ∧ ∃ c : CellsCert, cert = .unopt c ∧
      decodeCells certBytes = .ok c ∧ encodeCells c = certBytes ∧
      runCells cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok art) ∨
    (isOpt = true ∧ ∃ c : CellsOptCert, cert = .opt c ∧
      decodeCellsOpt certBytes = .ok c ∧ encodeCellsOpt c = certBytes ∧
      runOptCells cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok art) := by
  unfold replayCellsGrounded at h
  cases isOpt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨c, hdec, h⟩ := cellsGrounded_bind_ok h
    obtain ⟨a, hrun, h⟩ := cellsGrounded_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, c, rfl, hdec, CellsCert.ofBytes_eq hdec, hrun⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨c, hdec, h⟩ := cellsGrounded_bind_ok h
    obtain ⟨a, hrun, h⟩ := cellsGrounded_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, c, rfl, hdec, CellsOptCert.ofBytes_eq hdec, hrun⟩

/-- Full structural witness unpacked from an accepted `verifyCellsExeBytesGrounded` run. -/
structure CellsGroundedWitness (exeBytes : ByteArray) (limits : Ix.Kernel.Admission.Limits)
    (ll : ListLayout) (vg : VerifiedCellsExeGrounded) where
  coreSz : Nat
  payloadBytes : ByteArray
  payload : CellsGroundedPayload
  envBytes : ByteArray
  eqRaw : ByteArray
  hints : Src.Hints
  inp0 : Recheck.Input
  lib : Recheck.NatLib.Prepared
  cfg : Recheck.Config
  ce : X86.Exe.Cells.Certified vg.input
  root0 : Recheck.Root
  rootAddr : Ixon.Address
  rootCId : Src.CId
  res : IxCC.Grounding.FoTy
  extract : X86.Exe.Cert.extractTrailer exeBytes = .ok (coreSz, payloadBytes)
  decodePayload : CellsGroundedPayload.decode payloadBytes = .ok payload
  claimDecode : CompileClaim.ofClaimBytes payload.claimBytes = some vg.claim
  claimWf : vg.claim.checkWellFormed = true
  claimPolicy : vg.claim.policy = .plainRc
  ingress : Recheck.ingressHints envBytes hints
    (CompileClaim.selectTargetRootsH { names := payload.rootNames } hints vg.claim.target)
    limits = .ok inp0
  envRoot : inp0.env.root = vg.claim.env
  roleTable : inp0.env.bindingAddress = vg.claim.roleTable
  prepare : Recheck.NatLib.prepare inp0 = .ok lib
  replay :
    (vg.isOpt = false ∧ ∃ c : CellsCert, vg.cert = .unopt c ∧
      decodeCells payload.certBytes = .ok c ∧ encodeCells c = payload.certBytes ∧
      runCells cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok vg.art) ∨
    (vg.isOpt = true ∧ ∃ c : CellsOptCert, vg.cert = .opt c ∧
      decodeCellsOpt payload.certBytes = .ok c ∧ encodeCellsOpt c = payload.certBytes ∧
      runOptCells cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok vg.art)
  seedClosure : CompileClaim.ClosureAccepted lib.input vg.claim.target vg.cert.base.table limits
  seedClosureOk :
    CompileClaim.checkSeedClosure lib.input vg.claim.target vg.cert.base.table limits =
      .ok seedClosure
  canonRel :
    Recheck.checkCanonicalRelevance cfg lib.input vg.cert.base.table vg.cert.base.relevance = true
  defAssertsOk :
    checkCellsGroundedAsserts lib.input.kernel.rd vg.cert vg.art ll = .ok ()
  exeInput : vg.art.exeInput vg.layout = .ok vg.input
  writeChecked : X86.Exe.Cells.writeChecked vg.input = .ok ce
  trailerOk : X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes = true
  rootHead : vg.art.roots.head? = some root0
  shapeOkT : SrcShape.certOkT vg.art.src vg.shapeCert = true
  shapeOkScalar : vg.isScalarShape = true → SrcShape.certOk vg.art.src vg.shapeCert = true
  groundRoot :
    (vg.isScalarShape = true ∧
      IxCC.Correct.groundCheck lib.input.kernel vg.art.src vg.art.checked
        vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0)
        vg.claim.target = .ok vg.abi) ∨
    (vg.isScalarShape = false ∧
      ∃ k' : Src.KernelFront.Kernel,
        IxCC.Correct.trapFreeKernel lib.input.env lib.input.program
          IxCC.Correct.arrayLtRecord limits = .ok k' ∧
        IxCC.Correct.groundShapeCheckSrcATB lib.input.kernel k' vg.art.src vg.art.checked
          vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0)
          vg.shapeCert IxCC.Correct.arrayLtThm vg.claim.target = .ok vg.abi ∧
        IxCC.Correct.groundNatEntriesT k' vg.art.src vg.cert.base.relevance
          (lib.entries.map fun e => (e.op, e.entry, e.thm))
          (IxCC.Correct.ltKeysOf vg.art.src IxCC.Correct.arrayLtThm) = .ok ())
  srcRootHead : vg.art.src.roots.head? = some (rootAddr, rootCId)
  resTyEq : IxCC.Correct.resTy vg.art.src rootCId = some res
  shapeRoot : IxCC.Correct.shapeRootB vg.art.src vg.shapeCert rootCId
    (IxCC.Correct.arityOf vg.art.src rootCId) res = true
  groundNat : IxCC.Correct.groundNatEntries lib.input.kernel vg.art.src vg.cert.base.relevance
    (lib.entries.map fun e => (e.op, e.entry, e.thm)) = .ok ()
  boolEnumOk : cellsBoolEnumOkB vg.art.src vg.shapeCert = true
  entriesArityOk : cellsEntriesDeclaredArityB vg.art.src lib.entries = true
  entriesShapeOk : cellsEntriesShapeOkB vg.art.src vg.shapeCert lib.entries = true
  entriesRootsOk : cellsEntriesRootsOkB vg.art.src lib.nUser lib.entries = true
  notLib0 : cellsNotLib0B vg.art.fir vg.art.slow = true

/-- **Unpack an accepted `verifyCellsExeBytesGrounded` run** into every verified certificate,
ingress, replay, ELF re-assembly, trailer, grounding, and shape witness. -/
theorem verifyCellsExeBytesGrounded_parts {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : ListLayout} {vg : VerifiedCellsExeGrounded}
    (h : verifyCellsExeBytesGrounded exeBytes extEnv? extEq? limits ll = .ok vg) :
    Nonempty (CellsGroundedWitness exeBytes limits ll vg) := by
  unfold verifyCellsExeBytesGrounded at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := cellsGrounded_bind_ok h
  have hext := cellsGrounded_mapError_ok hextM
  obtain ⟨payload, hdec, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, -, h⟩ := cellsGrounded_bind_ok h
  cases u
  obtain ⟨claim, hclM, h⟩ := cellsGrounded_bind_ok h
  have hcl := requireSome_ok hclM
  obtain ⟨u, hwfM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hwfPol := requireB_ok hwfM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfPol
  obtain ⟨hwf, hpol⟩ := hwfPol
  obtain ⟨envBytes, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨eqRaw, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨hints, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨inp0, hing, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, henvRoleM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have henvRole := requireB_ok henvRoleM
  simp only [Bool.and_eq_true, beq_iff_eq] at henvRole
  obtain ⟨henv, hrole⟩ := henvRole
  obtain ⟨lib, hprep, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨⟨cert, art⟩, hrep, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨cl, hclSeedM, h⟩ := cellsGrounded_bind_ok h
  have hclSeed := cellsGrounded_mapError_ok hclSeedM
  obtain ⟨u, hrelM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hrel := requireB_ok hrelM
  obtain ⟨u, hda, h⟩ := cellsGrounded_bind_ok h
  cases u
  obtain ⟨input, hinp, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨ce, hceM, h⟩ := cellsGrounded_bind_ok h
  have hce := cellsGrounded_mapError_ok hceM
  obtain ⟨u, htrM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have htr := requireB_ok htrM
  simp only [Bool.and_eq_true, beq_iff_eq] at htr
  obtain ⟨-, hchk⟩ := htr
  obtain ⟨root0, hr0M, h⟩ := cellsGrounded_bind_ok h
  have hr0 := requireSome_ok hr0M
  obtain ⟨u, -, h⟩ := cellsGrounded_bind_ok h
  cases u
  obtain ⟨sc, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hcertOkM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hcertOk := requireB_ok hcertOkM
  obtain ⟨abi, hgr, h⟩ := cellsGrounded_bind_ok h
  have hgrSplit :
      (SrcShape.certOk art.src sc = true ∧
        IxCC.Correct.groundCheck lib.input.kernel art.src art.checked cert.base.relevance
          (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) claim.target = .ok abi) ∨
      (SrcShape.certOk art.src sc = false ∧
        ∃ k' : Src.KernelFront.Kernel,
          IxCC.Correct.trapFreeKernel lib.input.env lib.input.program
            IxCC.Correct.arrayLtRecord limits = .ok k' ∧
          IxCC.Correct.groundShapeCheckSrcATB lib.input.kernel k' art.src art.checked
            cert.base.relevance (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) sc
            IxCC.Correct.arrayLtThm claim.target = .ok abi ∧
          IxCC.Correct.groundNatEntriesT k' art.src cert.base.relevance
            (lib.entries.map fun e => (e.op, e.entry, e.thm))
            (IxCC.Correct.ltKeysOf art.src IxCC.Correct.arrayLtThm) = .ok ()) := by
    unfold checkCellsRootAndTrapFree at hgr
    cases hsc : SrcShape.certOk art.src sc with
    | true =>
      rw [hsc] at hgr
      simp only [↓reduceIte] at hgr
      exact .inl ⟨rfl, cellsGrounded_mapError_ok hgr⟩
    | false =>
      rw [hsc] at hgr
      simp only [Bool.false_eq_true, ↓reduceIte] at hgr
      obtain ⟨k', hk'M, hgr⟩ := cellsGrounded_bind_ok hgr
      obtain ⟨abi', habiM, hgr⟩ := cellsGrounded_bind_ok hgr
      obtain ⟨u, hgnTM, hgr⟩ := cellsGrounded_bind_ok hgr
      cases u
      simp only [pure, Except.pure, Except.ok.injEq] at hgr
      subst hgr
      exact .inr ⟨rfl, k', cellsGrounded_mapError_ok hk'M, cellsGrounded_mapError_ok habiM,
        cellsGrounded_mapError_ok hgnTM⟩
  obtain ⟨⟨rootAddr, rootCId⟩, hsrM, h⟩ := cellsGrounded_bind_ok h
  have hsr := requireSome_ok hsrM
  obtain ⟨res, hresM, h⟩ := cellsGrounded_bind_ok h
  have hres := requireSome_ok hresM
  obtain ⟨u, hsrBM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hsrB := requireB_ok hsrBM
  obtain ⟨u, hgnM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hgn := cellsGrounded_mapError_ok hgnM
  obtain ⟨u, hboolM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hbool := requireB_ok hboolM
  obtain ⟨u, harEM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have harE := requireB_ok harEM
  obtain ⟨u, hshEM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hshE := requireB_ok hshEM
  obtain ⟨u, hrEM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hrE := requireB_ok hrEM
  obtain ⟨u, hnl0M, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hnl0 := requireB_ok hnl0M
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst vg
  exact ⟨{
    coreSz, payloadBytes, payload, envBytes, eqRaw, hints, inp0, lib
    cfg := { Recheck.Config.forInput { names := payload.rootNames } lib.input with
      isa := if payload.isaV3 then some .modern else some .base
      requireIsa := if payload.isaV3 then some .modern else none }
    ce, root0, rootAddr, rootCId, res
    extract := hext
    decodePayload := hdec
    claimDecode := hcl
    claimWf := hwf
    claimPolicy := hpol
    ingress := hing
    envRoot := henv
    roleTable := hrole
    prepare := hprep
    replay := replayCellsGrounded_parts hrep
    seedClosure := cl
    seedClosureOk := hclSeed
    canonRel := hrel
    defAssertsOk := hda
    exeInput := hinp
    writeChecked := hce
    trailerOk := hchk
    rootHead := hr0
    shapeOkT := match Bool.or_eq_true_iff.mp hcertOk with
      | .inl hs => SrcShape.certOkT_of_certOk hs
      | .inr ht => ht
    shapeOkScalar := fun hsc => hsc
    groundRoot := hgrSplit
    srcRootHead := hsr
    resTyEq := hres
    shapeRoot := hsrB
    groundNat := hgn
    boolEnumOk := hbool
    entriesArityOk := harE
    entriesShapeOk := hshE
    entriesRootsOk := hrE
    notLib0 := hnl0
  }⟩

/-! ## Section 5b: Standard-Input (`--stdin`) Mode `0x03` Builder & Grounded Verifier -/

/-- When an external closure is supplied to `resolveCellsEnvBytes`, an accepted resolution yields
that exact `ByteArray`. -/
theorem resolveCellsEnvBytes_some {p : CellsGroundedPayload} {ext envBytes : ByteArray}
    (h : resolveCellsEnvBytes p (some ext) = .ok envBytes) : envBytes = ext := by
  simp only [resolveCellsEnvBytes] at h
  split at h
  · cases h; rfl
  · cases h

/-- Build a self-contained `.ix.cert` Mode `0x03` standard-input (`--stdin`) counted-cells
executable (`isStdin := true`) backed by `X86.Exe.CellsBytes`. -/
def buildCellsGroundedBytesExe (inp : Recheck.Input) (rootSelection : List String)
    (isOpt isaV3 : Bool) (certBytes : ByteArray) (art : CellsArtifact)
    (layout : X86.Exe.Layout) (envBytes eqBytes shapeBytes : ByteArray) :
    Except Err (ByteArray × CompileClaim) := do
  let some (target, _) := inp.program.roots.head?
    | throw { stage := .exe, code := "exe.cert.root", message := "ingested program has no root" }
  let some root := art.roots.head?
    | throw { stage := .exe, code := "exe.cert.root", message := "artifact has no root" }
  let core ← buildCellsBytesExeBytes art layout
  let claim : CompileClaim := {
    env := inp.env.root
    roleTable := inp.env.bindingAddress
    target
    policy := .plainRc
    abiArity := root.params
    elfHash := Ixon.Address.blake3Pure art.object
  }
  let payload : CellsGroundedPayload := {
    isOpt
    isaV3
    stack := layout.stack
    region := layout.region
    rootNames := rootSelection
    claimBytes := claim.toClaimBytes
    certBytes
    envBytes
    eqBytes
    shapeBytes
    isStdin := true
  }
  let bytes ← attachCellsGroundedTrailer core payload
  pure (bytes, claim)

/-- Replay either unoptimized (`runCellsBytes`) or optimized (`runOptCellsBytes`) counted-cells
`--stdin` certificate bytes according to `isOpt`. -/
def replayCellsBytesGrounded (isOpt : Bool) (cfg : Recheck.Config) (lib : Recheck.NatLib.Prepared)
    (certBytes : ByteArray) (ll : ListLayout) : Except Err (CellsGroundedCert × CellsArtifact) :=
  if isOpt then do
    let optCert ← decodeCellsOpt certBytes
    let art ← runOptCellsBytes cfg lib.input.program optCert lib.entries lib.nUser lib.diags ll
    pure (.opt optCert, art)
  else do
    let cert ← decodeCells certBytes
    let art ← runCellsBytes cfg lib.input.program cert lib.entries lib.nUser lib.diags ll
    pure (.unopt cert, art)

theorem replayCellsBytesGrounded_parts {isOpt : Bool} {cfg : Recheck.Config}
    {lib : Recheck.NatLib.Prepared} {certBytes : ByteArray} {ll : ListLayout}
    {cert : CellsGroundedCert} {art : CellsArtifact}
    (h : replayCellsBytesGrounded isOpt cfg lib certBytes ll = .ok (cert, art)) :
    (isOpt = false ∧ ∃ c : CellsCert, cert = .unopt c ∧
      decodeCells certBytes = .ok c ∧ encodeCells c = certBytes ∧
      runCellsBytes cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok art) ∨
    (isOpt = true ∧ ∃ c : CellsOptCert, cert = .opt c ∧
      decodeCellsOpt certBytes = .ok c ∧ encodeCellsOpt c = certBytes ∧
      runOptCellsBytes cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok art) := by
  unfold replayCellsBytesGrounded at h
  cases isOpt with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨c, hdec, h⟩ := cellsGrounded_bind_ok h
    obtain ⟨a, hrun, h⟩ := cellsGrounded_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, c, rfl, hdec, CellsCert.ofBytes_eq hdec, hrun⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨c, hdec, h⟩ := cellsGrounded_bind_ok h
    obtain ⟨a, hrun, h⟩ := cellsGrounded_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inr ⟨rfl, c, rfl, hdec, CellsOptCert.ofBytes_eq hdec, hrun⟩

/-- Root-0 standard-input grounding and trap-free decision on the extended kernel `k'` carrying
`IxCC.Correct.arrayLtRecord`: runs `groundShapeCheckStdinATB` and `groundNatEntriesT`. -/
def checkCellsBytesRootAndTrapFree (lib : Recheck.NatLib.Prepared) (art : CellsArtifact)
    (ann : Src.Relevance.Ann) (root0 : Recheck.Root) (ids : Exe.ByteArrayIds)
    (sc : SrcShape.Cert) (target : Ixon.Address) (limits : Ix.Kernel.Admission.Limits) :
    Except Err IxCC.Correct.Abi := do
  let k' ← (IxCC.Correct.trapFreeKernel lib.input.env lib.input.program
      IxCC.Correct.arrayLtRecord limits).mapError fun msg =>
    { stage := .cert, code := "ground.trapFree", message := msg }
  let abi ← (IxCC.Correct.groundShapeCheckStdinATB lib.input.kernel k' art.src art.checked ann
      (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) ids sc IxCC.Correct.arrayLtThm
      target).mapError fun msg =>
    { stage := .cert, code := "ground.tier1", message := msg }
  let () ← (IxCC.Correct.groundNatEntriesT k' art.src ann
      (lib.entries.map fun e => (e.op, e.entry, e.thm))
      (IxCC.Correct.ltKeysOf art.src IxCC.Correct.arrayLtThm)).mapError fun msg =>
    { stage := .cert, code := "ground.natlib.trapFree", message := msg }
  pure abi

/-- Summary returned by an accepted `verifyCellsExeBytesGroundedBytes` run. -/
structure VerifiedCellsBytesExeGrounded extends VerifiedCellsExeGrounded where
  ids : Exe.ByteArrayIds

/-- **Self-contained grounded verifier for a shipped `.ix.cert` Mode `0x03` standard-input
(`--stdin`) counted-cells ELF image**: enforces `payload.isStdin = true`, `claim.checkWellFormed`,
`claim.policy = .plainRc`, `ingressHints`, `NatLib.prepare`, `runCellsBytes` / `runOptCellsBytes`,
`CompileClaim.checkSeedClosure` (`KF-4` + role-table restriction + `N5` modes),
`checkCanonicalRelevance`, `checkCellsGroundedAsserts`, `art.exeBytesInput layout` (`ByteArray` ABI
and native-array / cons-list layout), deterministic `X86.Exe.CellsBytes.writeChecked`, whole-image
`checkTrailer`, unconditional trap-freedom via `checkCellsBytesRootAndTrapFree`
(`trapFreeKernel` + `groundShapeCheckStdinATB` + `groundNatEntriesT`), `groundNatEntries`, and
`NatLib` shape / arity / `Bool` / root-index / non-library-root-0 gates. -/
def verifyCellsExeBytesGroundedBytes (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsBytesExeGrounded := do
  let (coreSz, payloadBytes) ← (X86.Exe.Cert.extractTrailer exeBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.trailer", message := e.render }
  let payload ← CellsGroundedPayload.decode payloadBytes
  let () ← requireB payload.isStdin
    { stage := .exe, code := "exe.cert.kind",
      message := "Mode 0x03 payload is not a --stdin executable; use verifyCellsExeBytesGrounded" }
  let claim ← requireSome
    { stage := .exe, code := "exe.cert.claim",
      message := "malformed CompileClaim bytes in Mode 0x03 .ix.cert" }
    (CompileClaim.ofClaimBytes payload.claimBytes)
  let () ← requireB (claim.checkWellFormed && decide (claim.policy = .plainRc))
    { stage := .exe, code := "exe.cert.claim",
      message := "CompileClaim failed well-formedness or plainRc policy check" }
  let envBytes ← resolveCellsEnvBytes payload extEnv?
  let eqRaw ← resolveCellsEqBytes payload extEq?
  let hints ← Src.Hints.ofBytes eqRaw
  let selCfg : Recheck.Config := { names := payload.rootNames }
  let roots := CompileClaim.selectTargetRootsH selCfg hints claim.target
  let inp0 ← Recheck.ingressHints envBytes hints roots limits
  let () ← requireB (inp0.env.root == claim.env && inp0.env.bindingAddress == claim.roleTable)
    { stage := .exe, code := "exe.cert.env",
      message := "environment root or roleTable does not match CompileClaim" }
  let lib ← Recheck.NatLib.prepare inp0
  let cfgBase := Recheck.Config.forInput selCfg lib.input
  let cfg : Recheck.Config := {
    cfgBase with
    isa := if payload.isaV3 then some .modern else some .base
    requireIsa := if payload.isaV3 then some .modern else none
  }
  let (cert, art) ← replayCellsBytesGrounded payload.isOpt cfg lib payload.certBytes ll
  let _ ← (CompileClaim.checkSeedClosure lib.input claim.target cert.base.table limits).mapError
    fun e => { stage := .exe, code := "exe.cert.kf4", message := e }
  let () ← requireB
    (Recheck.checkCanonicalRelevance cfg lib.input cert.base.table cert.base.relevance)
    { stage := .exe, code := "exe.cert.relevance", message := "canonical relevance check failed" }
  let () ← checkCellsGroundedAsserts lib.input.kernel.rd cert art ll
  let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
  let input ← art.exeBytesInput layout
  let ce ← (X86.Exe.CellsBytes.writeChecked input).mapError fun e =>
    { stage := .exe, code := "exe.write", message := e.render }
  let () ← requireB
    (coreSz == ce.checked.bytes.size &&
      X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes)
    { stage := .exe, code := "exe.cert.trailer",
      message := X86.Exe.Cert.CertError.trailerMismatch.render }
  let root0 ← requireSome
    { stage := .exe, code := "exe.cert.root", message := "artifact has no root" }
    art.roots.head?
  let ids ← requireSome
    { stage := .exe, code := "exe.params", message := "root 0 does not take one ByteArray" }
    (Exe.rootByteArrayIds? art.src root0)
  let () ← requireB
    (root0.params == claim.abiArity && Ixon.Address.blake3Pure art.object == claim.elfHash)
    { stage := .exe, code := "exe.cert.claim",
      message := "replayed counted-cells artifact disagrees with CompileClaim" }
  let sc ← decodeCellsShape payload.shapeBytes
  let isScalarShape := SrcShape.certOk art.src sc
  let () ← requireB (isScalarShape || SrcShape.certOkT art.src sc)
    { stage := .cert, code := "shape.cert",
      message := "the shape certificate does not check" }
  let abi ← checkCellsBytesRootAndTrapFree lib art cert.base.relevance root0 ids sc claim.target
    limits
  let () ← (IxCC.Correct.groundNatEntries lib.input.kernel art.src cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm))).mapError fun msg =>
    { stage := .cert, code := "ground.natlib", message := msg }
  let () ← requireB (cellsBoolEnumOkB art.src sc)
    { stage := .cert, code := "shape.bool",
      message := "shape certificate Bool enumeration check failed" }
  let () ← requireB (cellsEntriesDeclaredArityB art.src lib.entries)
    { stage := .cert, code := "natlib.arity",
      message := "Nat library entry declared arity mismatch" }
  let () ← requireB (cellsEntriesShapeOkB art.src sc lib.entries)
    { stage := .cert, code := "shape.natlib",
      message := "shape certificate does not cover every Nat library entry" }
  let () ← requireB (cellsEntriesRootsOkB art.src lib.nUser lib.entries)
    { stage := .cert, code := "natlib.roots",
      message := "Nat library entries do not align with source roots" }
  let () ← requireB (cellsNotLib0B art.fir art.slow)
    { stage := .cert, code := "natlib.root0",
      message := "user root 0 aliases a slow Nat library entry" }
  pure {
    claim
    abi
    layout
    rootNames := payload.rootNames
    isOpt := payload.isOpt
    isaV3 := payload.isaV3
    cert
    art
    input
    shapeCert := sc
    isScalarShape
    coreSize := ce.checked.bytes.size
    payloadSize := payloadBytes.size
    objectSize := art.object.size
    ids
  }

/-- Computational witnesses unpacked from an accepted `verifyCellsExeBytesGroundedBytes` run. -/
structure CellsBytesGroundedData (vg : VerifiedCellsBytesExeGrounded) where
  coreSz : Nat
  payloadBytes : ByteArray
  payload : CellsGroundedPayload
  envBytes : ByteArray
  eqRaw : ByteArray
  hints : Src.Hints
  inp0 : Recheck.Input
  lib : Recheck.NatLib.Prepared
  cfg : Recheck.Config
  root0 : Recheck.Root
  k' : Src.KernelFront.Kernel

/-- Ingress, replay, closure, and ELF-assembly facts for `verifyCellsExeBytesGroundedBytes`. -/
structure CellsBytesGroundedReplay (exeBytes : ByteArray) (extEnv? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout)
    (vg : VerifiedCellsBytesExeGrounded) (d : CellsBytesGroundedData vg) : Prop where
  extract : X86.Exe.Cert.extractTrailer exeBytes = .ok (d.coreSz, d.payloadBytes)
  decodePayload : CellsGroundedPayload.decode d.payloadBytes = .ok d.payload
  payloadStdin : d.payload.isStdin = true
  claimDecode : CompileClaim.ofClaimBytes d.payload.claimBytes = some vg.claim
  claimWf : vg.claim.checkWellFormed = true
  claimPolicy : vg.claim.policy = .plainRc
  resolveEnv : resolveCellsEnvBytes d.payload extEnv? = .ok d.envBytes
  ingress : Recheck.ingressHints d.envBytes d.hints
    (CompileClaim.selectTargetRootsH { names := d.payload.rootNames } d.hints vg.claim.target)
    limits = .ok d.inp0
  envRoot : d.inp0.env.root = vg.claim.env
  roleTable : d.inp0.env.bindingAddress = vg.claim.roleTable
  prepare : Recheck.NatLib.prepare d.inp0 = .ok d.lib
  replay :
    (vg.isOpt = false ∧ ∃ c : CellsCert, vg.cert = .unopt c ∧
      decodeCells d.payload.certBytes = .ok c ∧ encodeCells c = d.payload.certBytes ∧
      runCellsBytes d.cfg d.lib.input.program c d.lib.entries d.lib.nUser d.lib.diags ll = .ok vg.art) ∨
    (vg.isOpt = true ∧ ∃ c : CellsOptCert, vg.cert = .opt c ∧
      decodeCellsOpt d.payload.certBytes = .ok c ∧ encodeCellsOpt c = d.payload.certBytes ∧
      runOptCellsBytes d.cfg d.lib.input.program c d.lib.entries d.lib.nUser d.lib.diags ll = .ok vg.art)
  seedClosureOk :
    ∃ cl : CompileClaim.ClosureAccepted d.lib.input vg.claim.target vg.cert.base.table limits,
      CompileClaim.checkSeedClosure d.lib.input vg.claim.target vg.cert.base.table limits = .ok cl
  canonRel :
    Recheck.checkCanonicalRelevance d.cfg d.lib.input vg.cert.base.table vg.cert.base.relevance = true
  defAssertsOk :
    checkCellsGroundedAsserts d.lib.input.kernel.rd vg.cert vg.art ll = .ok ()
  exeInput : vg.art.exeBytesInput vg.layout = .ok vg.input
  writeChecked : ∃ ce : X86.Exe.CellsBytes.Certified vg.input,
    X86.Exe.CellsBytes.writeChecked vg.input = .ok ce ∧
    X86.Exe.Cert.checkTrailer ce.checked.bytes d.payloadBytes exeBytes = true
  rootHead : vg.art.roots.head? = some d.root0
  rootIds : Exe.rootByteArrayIds? vg.art.src d.root0 = some vg.ids
  rootArity : d.root0.params = vg.claim.abiArity
  elfHash : Ixon.Address.blake3Pure vg.art.object = vg.claim.elfHash

/-- Shape, trap-freedom, and grounding facts for `verifyCellsExeBytesGroundedBytes`. -/
structure CellsBytesGroundedGround (limits : Ix.Kernel.Admission.Limits)
    (vg : VerifiedCellsBytesExeGrounded) (d : CellsBytesGroundedData vg) : Prop where
  shapeOkT : SrcShape.certOkT vg.art.src vg.shapeCert = true
  shapeOkScalar : vg.isScalarShape = true → SrcShape.certOk vg.art.src vg.shapeCert = true
  trapFreeK : IxCC.Correct.trapFreeKernel d.lib.input.env d.lib.input.program
    IxCC.Correct.arrayLtRecord limits = .ok d.k'
  groundStdin : IxCC.Correct.groundShapeCheckStdinATB d.lib.input.kernel d.k' vg.art.src
    vg.art.checked vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => d.root0.ty) 0)
    vg.ids vg.shapeCert IxCC.Correct.arrayLtThm vg.claim.target = .ok vg.abi
  groundNatT : IxCC.Correct.groundNatEntriesT d.k' vg.art.src vg.cert.base.relevance
    (d.lib.entries.map fun e => (e.op, e.entry, e.thm))
    (IxCC.Correct.ltKeysOf vg.art.src IxCC.Correct.arrayLtThm) = .ok ()
  groundNat : IxCC.Correct.groundNatEntries d.lib.input.kernel vg.art.src vg.cert.base.relevance
    (d.lib.entries.map fun e => (e.op, e.entry, e.thm)) = .ok ()
  boolEnumOk : cellsBoolEnumOkB vg.art.src vg.shapeCert = true
  entriesArityOk : cellsEntriesDeclaredArityB vg.art.src d.lib.entries = true
  entriesShapeOk : cellsEntriesShapeOkB vg.art.src vg.shapeCert d.lib.entries = true
  entriesRootsOk : cellsEntriesRootsOkB vg.art.src d.lib.nUser d.lib.entries = true
  notLib0 : cellsNotLib0B vg.art.fir vg.art.slow = true

/-- Full structural witness unpacked from an accepted `verifyCellsExeBytesGroundedBytes` run. -/
structure CellsBytesGroundedWitness (exeBytes : ByteArray) (extEnv? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout)
    (vg : VerifiedCellsBytesExeGrounded) where
  d : CellsBytesGroundedData vg
  rep : CellsBytesGroundedReplay exeBytes extEnv? limits ll vg d
  grd : CellsBytesGroundedGround limits vg d

/-- **Unpack an accepted `verifyCellsExeBytesGroundedBytes` run** into every verified certificate,
ingress, replay, ELF re-assembly, trailer, grounding, trap-freedom, and shape witness. -/
theorem verifyCellsExeBytesGroundedBytes_parts {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : ListLayout} {vg : VerifiedCellsBytesExeGrounded}
    (h : verifyCellsExeBytesGroundedBytes exeBytes extEnv? extEq? limits ll = .ok vg) :
    Nonempty (CellsBytesGroundedWitness exeBytes extEnv? limits ll vg) := by
  unfold verifyCellsExeBytesGroundedBytes at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := cellsGrounded_bind_ok h
  have hext := cellsGrounded_mapError_ok hextM
  obtain ⟨payload, hdec, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hstM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hst := requireB_ok hstM
  obtain ⟨claim, hclM, h⟩ := cellsGrounded_bind_ok h
  have hcl := requireSome_ok hclM
  obtain ⟨u, hwfM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hwfPol := requireB_ok hwfM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfPol
  obtain ⟨hwf, hpol⟩ := hwfPol
  obtain ⟨envBytes, hresEnv, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨eqRaw, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨hints, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨inp0, hing, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, henvRoleM, h⟩ := cellsGrounded_bind_ok h; cases u
  have henvRole := requireB_ok henvRoleM
  simp only [Bool.and_eq_true, beq_iff_eq] at henvRole
  obtain ⟨henv, hrole⟩ := henvRole
  obtain ⟨lib, hprep, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨⟨cert, art⟩, hrep, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨cl, hclSeedM, h⟩ := cellsGrounded_bind_ok h
  have hclSeed := cellsGrounded_mapError_ok hclSeedM
  obtain ⟨u, hrelM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hrel := requireB_ok hrelM
  obtain ⟨u, hda, h⟩ := cellsGrounded_bind_ok h; cases u
  obtain ⟨input, hinp, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨ce, hceM, h⟩ := cellsGrounded_bind_ok h
  have hce := cellsGrounded_mapError_ok hceM
  obtain ⟨u, htrM, h⟩ := cellsGrounded_bind_ok h; cases u
  have htr := requireB_ok htrM
  simp only [Bool.and_eq_true, beq_iff_eq] at htr
  obtain ⟨-, hchk⟩ := htr
  obtain ⟨root0, hr0M, h⟩ := cellsGrounded_bind_ok h
  have hr0 := requireSome_ok hr0M
  obtain ⟨ids, hidsM, h⟩ := cellsGrounded_bind_ok h
  have hids := requireSome_ok hidsM
  obtain ⟨u, hclEqM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hclEq := requireB_ok hclEqM
  simp only [Bool.and_eq_true, beq_iff_eq] at hclEq
  obtain ⟨harEq, hhashEq⟩ := hclEq
  obtain ⟨sc, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hcoM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hcertOk := requireB_ok hcoM
  obtain ⟨abi, hgrM, h⟩ := cellsGrounded_bind_ok h
  unfold checkCellsBytesRootAndTrapFree at hgrM
  obtain ⟨k', hk'M, hgrM⟩ := cellsGrounded_bind_ok hgrM
  have hk' := cellsGrounded_mapError_ok hk'M
  obtain ⟨abi', hstAM, hgrM⟩ := cellsGrounded_bind_ok hgrM
  have hstA := cellsGrounded_mapError_ok hstAM
  obtain ⟨u, hgnTM, hgrM⟩ := cellsGrounded_bind_ok hgrM; cases u
  have hgnT := cellsGrounded_mapError_ok hgnTM
  simp only [pure, Except.pure, Except.ok.injEq] at hgrM; subst abi'
  obtain ⟨u, hgnM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hgn := cellsGrounded_mapError_ok hgnM
  obtain ⟨u, hboolM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hbool := requireB_ok hboolM
  obtain ⟨u, harEM, h⟩ := cellsGrounded_bind_ok h; cases u
  have harE := requireB_ok harEM
  obtain ⟨u, hshEM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hshE := requireB_ok hshEM
  obtain ⟨u, hrEM, h⟩ := cellsGrounded_bind_ok h; cases u
  have hrE := requireB_ok hrEM
  obtain ⟨u, hnl0M, h⟩ := cellsGrounded_bind_ok h; cases u
  have hnl0 := requireB_ok hnl0M
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst vg
  exact ⟨{
    d := {
      coreSz, payloadBytes, payload, envBytes, eqRaw, hints, inp0, lib
      cfg := { Recheck.Config.forInput { names := payload.rootNames } lib.input with
        isa := if payload.isaV3 then some .modern else some .base
        requireIsa := if payload.isaV3 then some .modern else none }
      root0, k'
    }
    rep := {
      extract := hext
      decodePayload := hdec
      payloadStdin := hst
      claimDecode := hcl
      claimWf := hwf
      claimPolicy := hpol
      resolveEnv := hresEnv
      ingress := hing
      envRoot := henv
      roleTable := hrole
      prepare := hprep
      replay := replayCellsBytesGrounded_parts hrep
      seedClosureOk := ⟨cl, hclSeed⟩
      canonRel := hrel
      defAssertsOk := hda
      exeInput := hinp
      writeChecked := ⟨ce, hce, hchk⟩
      rootHead := hr0
      rootIds := hids
      rootArity := harEq
      elfHash := hhashEq
    }
    grd := {
      shapeOkT := match Bool.or_eq_true_iff.mp hcertOk with
        | .inl hs => SrcShape.certOkT_of_certOk hs
        | .inr ht => ht
      shapeOkScalar := fun hsc => hsc
      trapFreeK := hk'
      groundStdin := hstA
      groundNatT := hgnT
      groundNat := hgn
      boolEnumOk := hbool
      entriesArityOk := harE
      entriesShapeOk := hshE
      entriesRootsOk := hrE
      notLib0 := hnl0
    }
  }⟩

/-- Tagged result of `verifyCellsExeBytesGroundedAny`, distinguishing argv-`Nat` and `--stdin`
Mode `0x03` counted-cells executables. -/
inductive VerifiedCellsAny where
  | plain (vg : VerifiedCellsExeGrounded)
  | stdin (vg : VerifiedCellsBytesExeGrounded)

/-- Dispatch a Mode `0x03` counted-cells ELF to `verifyCellsExeBytesGrounded` or
`verifyCellsExeBytesGroundedBytes` according to `payload.isStdin`. -/
def verifyCellsExeBytesGroundedAny (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsAny := do
  let (_, payloadBytes) ← (X86.Exe.Cert.extractTrailer exeBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.trailer", message := e.render }
  let payload ← CellsGroundedPayload.decode payloadBytes
  if payload.isStdin then
    .stdin <$> verifyCellsExeBytesGroundedBytes exeBytes extEnv? extEq? limits ll
  else
    .plain <$> verifyCellsExeBytesGrounded exeBytes extEnv? extEq? limits ll

/-! ## Section 6: Mode-Byte Disjointness & Codec Smoke Guards -/

#guard modeCellsGrounded != X86.Exe.Cert.modeRecheck
#guard modeCellsGrounded != X86.Exe.Cert.modeSuccinct
#guard
  let sample : CellsGroundedPayload := {
    isOpt := true
    isaV3 := false
    stack := 1048576
    region := 4194304
    rootNames := ["Main.entry"]
    claimBytes := ByteArray.mk #[1, 2, 3]
    certBytes := ByteArray.mk #[4, 5]
    envBytes := ByteArray.mk #[6]
    eqBytes := ByteArray.empty
    shapeBytes := ByteArray.mk #[7, 8, 9]
  }
  match CellsGroundedPayload.decode (CellsGroundedPayload.encode sample) with
  | .ok p => p == sample
  | .error _ => false
#guard (CellsGroundedPayload.decode (X86.Exe.Cert.certMagic ++ ByteArray.mk #[0x01])).isOk == false
#guard (CellsGroundedPayload.decode (X86.Exe.Cert.certMagic ++ ByteArray.mk #[0x02])).isOk == false
#guard
  let sample : CellsGroundedPayload := {
    isOpt := false
    isaV3 := false
    stack := 1048576
    region := 4194304
    rootNames := ["Main.entry"]
    claimBytes := ByteArray.mk #[1]
    certBytes := ByteArray.mk #[2]
    envBytes := ByteArray.empty
    eqBytes := ByteArray.empty
    shapeBytes := ByteArray.mk #[3]
    isStdin := true
  }
  match CellsGroundedPayload.decode (CellsGroundedPayload.encode sample) with
  | .ok p => p == sample
  | .error _ => false

end IxCC.Exe.Cert
