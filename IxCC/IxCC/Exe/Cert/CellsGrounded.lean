import IxCC.Exe.Cert.CellsCheck
import IxCC.Exe.Isa
import IxCC.Exe.CertTrapFree
import IxCC.CompileClaim
import IxCC.Recheck.Codec.Hints
import IxCC.Recheck.Rc.CellsAsserts
import IxCC.Recheck.Rc.CellsBytesReplay
import IxCC.Shape.Codec
import IxCC.Shape.Src.CheckTCore
import IxCC.Ground.Pipeline
import IxCC.Recheck.Rc.View
import IxCC.X86.IxMP.CertBlobs

/-! # Self-Contained Grounded Counted-Cells `.ix.cert` Verifier (`IxCC.Exe.Cert.CellsGrounded`)

Pure, total, D17-compliant (zero `Lean.Json`, zero proof/grounding-model imports) codec, builder,
and standalone verifier for self-contained grounded counted-cells (`natCells := true`) ELF64
executables carrying a hardened `.ix.cert` Mode `0x03` trailer:

* `modeCellsGrounded` (`0x03`): disjoint from retired version tags `0x01` and `0x02`,
  and from bare `CellsCertFile` route tags (`4` / `5`).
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

/-- Format version tag `0x03`: self-contained grounded counted-cells `.ix.cert` payload,
following `X86.Exe.Cert.certMagic` so stale `0x01`/`0x02` trailers fail on the first tag byte. -/
def modeCellsGrounded : UInt8 := 0x03

/-- Fixed memory-management policy carried and enforced by Mode `0x03` grounded counted-cells
claims (`CompilePolicy.plainRc`). -/
def cellsGroundedPolicy : CompilePolicy := .plainRc

/-- Structured contents of a self-contained `.ix.cert` Mode `0x03` counted-cells trailer. -/
structure CellsGroundedPayload where
  isOpt : Bool
  isaV3 : Bool
  isStdin : Bool := false
  stack : Nat
  region : Nat
  rootNames : List String
  claimBytes : ByteArray
  certBytes : ByteArray
  envBytes : ByteArray
  eqBytes : ByteArray
  shapeBytes : ByteArray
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
  putBool p.isStdin ++
  putNat p.stack ++
  putNat p.region ++
  putList putString p.rootNames ++
  putBytes p.claimBytes ++
  putBytes p.certBytes ++
  putBytes p.envBytes ++
  putBytes p.eqBytes ++
  putBytes p.shapeBytes

/-- Body decoder for `CellsGroundedPayload`. -/
def getBody : Dec CellsGroundedPayload := fun bs => do
  let (isOpt, bs) ← getBool bs
  let (isaV3, bs) ← getBool bs
  let (isStdin, bs) ← getBool bs
  let (stack, bs) ← getNat bs
  let (region, bs) ← getNat bs
  let (rootNames, bs) ← getList getString bs
  let (claimBytes, bs) ← getBytes bs
  let (certBytes, bs) ← getBytes bs
  let (envBytes, bs) ← getBytes bs
  let (eqBytes, bs) ← getBytes bs
  let (shapeBytes, bs) ← getBytes bs
  pure ({ isOpt, isaV3, isStdin, stack, region, rootNames, claimBytes, certBytes,
          envBytes, eqBytes, shapeBytes }, bs)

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
    policy := cellsGroundedPolicy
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

/-- Extract `(coreSz, payload)` via `X86.Exe.Cert.extractTrailer`, additionally rejecting any
smuggled extra `PT_LOAD` segments: `PT_LOAD[0]` must be strictly RX (`flags = 5`, at `fileBase`,
page-aligned), every remaining `PT_LOAD` must be either a valid page-aligned zero-filled RW
segment (`flags = 6`, `offset = 0`, `fileSize = 0`, `0 < memorySize`, `< 2^47`) or at most one
strictly read-only `.rodata` segment (`flags = 4`, at `rodataBase`, `fileSize = memorySize > 0`,
page-aligned, contained within `[0, coreSz)`), and no two `PT_LOAD` segments may overlap. -/
private def ptLoadsNonOverlapping : List X86.Exe.Read.ProgramHeader → Bool
  | [] => true
  | a :: rest =>
    rest.all (fun b => a.address + a.memorySize ≤ b.address || b.address + b.memorySize ≤ a.address) &&
    ptLoadsNonOverlapping rest

/-- Check that `exeBytes` has no smuggled extra `PT_LOAD` segments beyond the standard
RX file `PT_LOAD[0]`, at most one `PF_R` `.rodata` `PT_LOAD` inside `[0, coreSz)`, and
page-aligned zero-filled RW `PT_LOAD` segments, with zero virtual-address overlaps. -/
def checkStrictPtLoads (exeBytes : ByteArray) (coreSz : Nat) :
    Except X86.Exe.Cert.CertError Unit := do
  let some v := X86.Exe.Read.parse exeBytes
    | throw (.badElf "unreadable ELF64 program headers")
  let ptLoads := v.programs.filter fun ph => ph.kind == 1
  let some ph0 := ptLoads.head? | throw (.badElf "missing PT_LOAD[0]")
  unless ph0.flags == 5 && ph0.offset == 0 && ph0.address == X86.Exe.fileBase &&
      ph0.fileSize == coreSz && ph0.memorySize == coreSz && ph0.alignment == 0x1000 do
    throw (.badElf "PT_LOAD[0] must be RX (flags = 5), page-aligned, mapped at fileBase")
  let restLoads := ptLoads.drop 1
  let rodataLoads := restLoads.filter fun ph => ph.flags == 4 && ph.address == X86.Exe.rodataBase
  let rwLoads := restLoads.filter fun ph => ph.flags == 6 && ph.fileSize == 0 && ph.offset == 0
  unless rodataLoads.length ≤ 1 do
    throw (.badElf s!"smuggled duplicate .rodata PT_LOAD segments ({rodataLoads.length})")
  unless rodataLoads.all (fun ph =>
      ph.fileSize == ph.memorySize && 0 < ph.fileSize && ph.offset % 0x1000 == 0 &&
      ph.offset + ph.fileSize ≤ coreSz && ph.alignment == 0x1000 &&
      X86.Exe.rodataBase + X86.Exe.alignUp ph.memorySize 0x1000 ≤ X86.Exe.dataBase) do
    throw (.badElf "invalid or out-of-core .rodata PT_LOAD segment")
  unless rwLoads.all (fun ph =>
      0 < ph.memorySize && ph.address % 0x1000 == 0 && ph.memorySize % 0x1000 == 0 &&
      ph.address + ph.memorySize ≤ 2 ^ 47 && ph.alignment == 0x1000) do
    throw (.badElf "invalid RW zero-filled PT_LOAD segment")
  unless restLoads.length == rodataLoads.length + rwLoads.length do
    throw (.badElf "smuggled extra or non-standard PT_LOAD segment")
  unless ptLoadsNonOverlapping ptLoads do
    throw (.badElf "PT_LOAD segments overlap in virtual address space")

def extractTrailerStrict (exeBytes : ByteArray) :
    Except X86.Exe.Cert.CertError (Nat × ByteArray) := do
  let (coreSz, payloadBytes) ← X86.Exe.Cert.extractTrailer exeBytes
  let () ← checkStrictPtLoads exeBytes coreSz
  pure (coreSz, payloadBytes)

private theorem cellsGrounded_bind_ok_local {ε α β : Type} {x : Except ε α} {f : α → Except ε β}
    {b : β} (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- Any image accepted by `extractTrailerStrict` is also accepted with the exact same
`(coreSz, payloadBytes)` by `X86.Exe.Cert.extractTrailer`. -/
theorem extractTrailerStrict_extractTrailer {exeBytes : ByteArray} {r : Nat × ByteArray}
    (h : extractTrailerStrict exeBytes = .ok r) :
    X86.Exe.Cert.extractTrailer exeBytes = .ok r := by
  unfold extractTrailerStrict at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hext, h⟩ := cellsGrounded_bind_ok_local h
  obtain ⟨u, _, h⟩ := cellsGrounded_bind_ok_local h
  cases u
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact hext

/-- Extract and canonically decode a Mode `0x03` payload from `exeBytes` (returns `none` for
non-Mode-`0x03` executables or executables with smuggled extra `PT_LOAD` segments). -/
def peekCellsGroundedPayload? (exeBytes : ByteArray) : Option CellsGroundedPayload :=
  match extractTrailerStrict exeBytes with
  | .error _ => none
  | .ok (_, payloadBytes) =>
    match CellsGroundedPayload.decode payloadBytes with
    | .ok p => some p
    | .error _ => none

/-- Build a self-contained `.ix.cert` Mode `0x03` (`isStdin := true`) standard-input
counted-cells executable from an ingested input, replayed `CellsArtifact` (from `runCellsBytes`
or `runOptCellsBytes`), encoded certificate bytes (`CellsCert` or `CellsOptCert`), closure/hint
bytes, and encoded `SrcShape.Cert` bytes. -/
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
    policy := cellsGroundedPolicy
    abiArity := root.params
    elfHash := Ixon.Address.blake3Pure art.object
  }
  let payload : CellsGroundedPayload := {
    isOpt
    isaV3
    isStdin := true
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

/-- Decidable check that every additional user root (`1 ≤ k < nUser`) in a multi-root
counted-cells executable has a grounded result type and passes `shapeRootB` against the
shared shape certificate `sc`. Trivially `true` when `nUser ≤ 1` (single-root builds). -/
def cellsExtraUserRootsOkB (src : Src.Program) (sc : SrcShape.Cert) (nUser : Nat) : Bool :=
  (List.range (nUser - 1)).all fun j =>
    match src.roots[j + 1]? with
    | some (_, rootCId) =>
      match IxCC.Correct.resTy src rootCId with
      | some res => IxCC.Correct.shapeRootB src sc rootCId (IxCC.Correct.arityOf src rootCId) res
      | none => false
    | none => false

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

/-- Enforce Ixon v5 `Definition.asserts` and written ownership contracts on a replayed
counted-cells certificate and artifact. -/
def checkCellsGroundedAsserts (rd : Src.KernelFront.Reading) (cert : CellsGroundedCert)
    (art : CellsArtifact) (ll : ListLayout) : Except Err Unit :=
  match cert with
  | .unopt c => Recheck.DefAsserts.checkCellsWithReading rd art c ll
  | .opt c => Recheck.DefAsserts.checkOptCellsWithReading rd art c ll

/-- Grounding + trap-freedom gate for Mode `0x03` plain-argument counted-cells executables:
* When `isScalarShape = true`, runs scalar `groundCheck` and `groundNatEntries` (already
  trap-free via `ScalarNoTrap`).
* When `isScalarShape = false` (`SrcShape.certOkT` array-using closure), validates the untrusted
  in-range theorem record on a second kernel (`trapFreeKernel`) and runs both
  `groundShapeCheckSrcATB` (array grounding + trap-freedom on user root 0) and
  `groundNatEntriesTB` (`NatLib` grounding + trap-freedom on every `NatLib` entry). -/
def groundCellsPlain (lib : Recheck.NatLib.Prepared) (art : CellsArtifact)
    (cert : CellsGroundedCert) (root0 : Recheck.Root) (sc : SrcShape.Cert)
    (isScalarShape : Bool) (target : Ixon.Address) (limits : Ix.Kernel.Admission.Limits) :
    Except Err IxCC.Correct.Abi :=
  if isScalarShape then do
    let abi ← (IxCC.Correct.groundCheck lib.input.kernel art.src art.checked cert.base.relevance
        (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) target).mapError fun msg =>
      { stage := .cert, code := "ground.tier1", message := msg }
    let () ← (IxCC.Correct.groundNatEntries lib.input.kernel art.src cert.base.relevance
        (lib.entries.map fun e => (e.op, e.entry, e.thm))).mapError fun msg =>
      { stage := .cert, code := "ground.natlib", message := msg }
    pure abi
  else do
    let k' ← (IxCC.Correct.trapFreeKernel lib.input.env lib.input.program
        (IxCC.Correct.arrayLtRecordFor lib.input.program) limits).mapError fun msg =>
      { stage := .cert, code := "ground.trapfree", message := msg }
    let abi ← (IxCC.Correct.groundShapeCheckSrcATB lib.input.kernel k' art.src art.checked
        cert.base.relevance (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) sc
        (IxCC.Correct.arrayLtThmFor lib.input.program) target).mapError fun msg =>
      { stage := .cert, code := "ground.tier1", message := msg }
    let () ← (IxCC.Correct.groundNatEntriesTB lib.input.kernel k' art.src cert.base.relevance
        (lib.entries.map fun e => (e.op, e.entry, e.thm)) (IxCC.Correct.arrayLtThmFor lib.input.program)).mapError fun msg =>
      { stage := .cert, code := "ground.natlib", message := msg }
    pure abi

/-- **Self-contained grounded verifier for a shipped `.ix.cert` Mode `0x03` counted-cells ELF
image**: requires no external `--closure` or `--equations` when embedded in the trailer, checks
kernel admission (`ingressHints`), `NatLib.prepare`, full `runCells` / `runOptCells` replay,
`CompileClaim.checkSeedClosure` (seed-closure admission, committed default role table restriction,
and resource-mode checks), canonical relevance (`checkCanonicalRelevance`), Ixon v5
`Definition.asserts` and written ownership contracts (`checkCellsWithReading` /
`checkOptCellsWithReading`), deterministic `X86.Exe.Cells.writeChecked` re-assembly, whole-image
`checkTrailer`, user-root `groundCheck` + `SrcShape.certOk` / `SrcShape.certOkT` + `shapeRootB`,
and `NatLib` `groundNatEntries` + shape / arity / `Bool` / root-index / non-library-root-0 gates. -/
def verifyCellsExeBytesGrounded (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGrounded := do
  let (coreSz, payloadBytes) ← (extractTrailerStrict exeBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.trailer", message := e.render }
  let payload ← CellsGroundedPayload.decode payloadBytes
  let () ← requireB (!payload.isStdin)
    { stage := .exe, code := "exe.cert.mode",
      message := "Mode 0x03 executable uses --stdin convention; verify with verifyCellsExeBytesGroundedBytes" }
  let claim ← requireSome
    { stage := .exe, code := "exe.cert.claim",
      message := "malformed CompileClaim bytes in Mode 0x03 .ix.cert" }
    (CompileClaim.ofClaimBytes payload.claimBytes)
  let () ← requireB (claim.checkWellFormed && decide (claim.policy = cellsGroundedPolicy) &&
      claim.roleTable.isSome)
    { stage := .exe, code := "exe.cert.claim",
      message := "CompileClaim failed well-formedness, plainRc policy, or roleTable check" }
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
  let abi ← groundCellsPlain lib art cert root0 sc isScalarShape claim.target limits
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
  let () ← requireB (cellsExtraUserRootsOkB art.src sc lib.nUser)
    { stage := .cert, code := "shape.multiroot",
      message := "shape certificate does not cover every additional user root" }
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
structure CellsGroundedWitness (exeBytes : ByteArray) (extEnv? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits)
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
  isStdinFalse : payload.isStdin = false
  claimDecode : CompileClaim.ofClaimBytes payload.claimBytes = some vg.claim
  claimWf : vg.claim.checkWellFormed = true
  claimPolicy : vg.claim.policy = cellsGroundedPolicy
  claimRoleSome : vg.claim.roleTable.isSome = true
  resolveEnv : resolveCellsEnvBytes payload extEnv? = .ok envBytes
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
  groundScalar : vg.isScalarShape = true →
    IxCC.Correct.groundCheck lib.input.kernel vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0)
      vg.claim.target = .ok vg.abi
  groundArray : vg.isScalarShape = false →
    ∃ k', IxCC.Correct.groundShapeCheckSrcATB lib.input.kernel k' vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) vg.shapeCert
      (IxCC.Correct.arrayLtThmFor lib.input.program) vg.claim.target = .ok vg.abi ∧
    IxCC.Correct.groundNatEntriesTB lib.input.kernel k' vg.art.src vg.cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm)) (IxCC.Correct.arrayLtThmFor lib.input.program) = .ok ()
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
  extraUserRootsOk : cellsExtraUserRootsOkB vg.art.src vg.shapeCert lib.nUser = true
  notLib0 : cellsNotLib0B vg.art.fir vg.art.slow = true

/-- Unpack `groundCellsPlain` into scalar/array grounding, trap-freedom, and `groundNatEntries`. -/
theorem groundCellsPlain_parts {lib : Recheck.NatLib.Prepared} {art : CellsArtifact}
    {cert : CellsGroundedCert} {root0 : Recheck.Root} {sc : SrcShape.Cert}
    {isScalarShape : Bool} {target : Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {abi : IxCC.Correct.Abi}
    (h : groundCellsPlain lib art cert root0 sc isScalarShape target limits = .ok abi) :
    (isScalarShape = true →
      IxCC.Correct.groundCheck lib.input.kernel art.src art.checked cert.base.relevance
        (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) target = .ok abi) ∧
    (isScalarShape = false →
      ∃ k', IxCC.Correct.groundShapeCheckSrcATB lib.input.kernel k' art.src art.checked
        cert.base.relevance (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) sc
        (IxCC.Correct.arrayLtThmFor lib.input.program) target = .ok abi ∧
      IxCC.Correct.groundNatEntriesTB lib.input.kernel k' art.src cert.base.relevance
        (lib.entries.map fun e => (e.op, e.entry, e.thm)) (IxCC.Correct.arrayLtThmFor lib.input.program) = .ok ()) ∧
    IxCC.Correct.groundNatEntries lib.input.kernel art.src cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm)) = .ok () := by
  unfold groundCellsPlain at h
  cases isScalarShape with
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨abi', hgrM, h⟩ := cellsGrounded_bind_ok h
    have hgr := cellsGrounded_mapError_ok hgrM
    obtain ⟨u, hgnM, h⟩ := cellsGrounded_bind_ok h
    cases u
    have hgn := cellsGrounded_mapError_ok hgnM
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ => hgr, (fun hc => by cases hc), hgn⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨k', hkM, h⟩ := cellsGrounded_bind_ok h
    obtain ⟨abi', hgrM, h⟩ := cellsGrounded_bind_ok h
    have hgr := cellsGrounded_mapError_ok hgrM
    obtain ⟨u, hgnM, h⟩ := cellsGrounded_bind_ok h
    cases u
    have hgn := cellsGrounded_mapError_ok hgnM
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨(fun hc => by cases hc), fun _ => ⟨k', hgr, hgn⟩,
      (IxCC.Correct.groundNatEntriesTB_natEntries hgn).1⟩

/-- **Unpack an accepted `verifyCellsExeBytesGrounded` run** into every verified certificate,
ingress, replay, ELF re-assembly, trailer, grounding, and shape witness. -/
theorem verifyCellsExeBytesGrounded_parts {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : ListLayout} {vg : VerifiedCellsExeGrounded}
    (h : verifyCellsExeBytesGrounded exeBytes extEnv? extEq? limits ll = .ok vg) :
    Nonempty (CellsGroundedWitness exeBytes extEnv? limits ll vg) := by
  unfold verifyCellsExeBytesGrounded at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := cellsGrounded_bind_ok h
  have hext := extractTrailerStrict_extractTrailer (cellsGrounded_mapError_ok hextM)
  obtain ⟨payload, hdec, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hstdinM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hstdin : payload.isStdin = false := by
    have hnot := requireB_ok hstdinM
    simpa using hnot
  obtain ⟨claim, hclM, h⟩ := cellsGrounded_bind_ok h
  have hcl := requireSome_ok hclM
  obtain ⟨u, hwfM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hwfPol := requireB_ok hwfM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfPol
  obtain ⟨⟨hwf, hpol⟩, hroleSome⟩ := hwfPol
  obtain ⟨envBytes, hresEnv, h⟩ := cellsGrounded_bind_ok h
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
  obtain ⟨abi, hgp, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨hgrScalar, hgrArray, hgn⟩ := groundCellsPlain_parts hgp
  obtain ⟨⟨rootAddr, rootCId⟩, hsrM, h⟩ := cellsGrounded_bind_ok h
  have hsr := requireSome_ok hsrM
  obtain ⟨res, hresM, h⟩ := cellsGrounded_bind_ok h
  have hres := requireSome_ok hresM
  obtain ⟨u, hsrBM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hsrB := requireB_ok hsrBM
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
  obtain ⟨u, hxrtEM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hxrtE := requireB_ok hxrtEM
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
    isStdinFalse := hstdin
    claimDecode := hcl
    claimWf := hwf
    claimPolicy := hpol
    claimRoleSome := hroleSome
    resolveEnv := hresEnv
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
    groundScalar := hgrScalar
    groundArray := hgrArray
    srcRootHead := hsr
    resTyEq := hres
    shapeRoot := hsrB
    groundNat := hgn
    boolEnumOk := hbool
    entriesArityOk := harE
    entriesShapeOk := hshE
    entriesRootsOk := hrE
    extraUserRootsOk := hxrtE
    notLib0 := hnl0
  }⟩

/-! ## Section 6: Unified Mode `0x03` Standard-Input (`--stdin`) Verifier & Unpacking -/

/-- Summary returned by an accepted `verifyCellsExeBytesGroundedBytes` run. -/
structure VerifiedCellsExeGroundedBytes where
  claim : CompileClaim
  abi : IxCC.Correct.Abi
  layout : X86.Exe.Layout
  rootNames : List String
  isOpt : Bool
  isaV3 : Bool
  cert : CellsGroundedCert
  art : CellsArtifact
  input : X86.Exe.Input
  ids : Exe.ByteArrayIds
  shapeCert : SrcShape.Cert
  coreSize : Nat
  payloadSize : Nat
  objectSize : Nat

/-- Replay either unoptimized (`runCellsBytes`) or optimized (`runOptCellsBytes`) standard-input
counted-cells certificate bytes according to `isOpt`. -/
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

/-- Grounding + trap-freedom gate for Mode `0x03` standard-input counted-cells executables:
validates the untrusted in-range theorem record on a second kernel (`trapFreeKernel` at `limits`),
then runs BOTH `groundShapeCheckStdinATB` (stdin grounding + trap-freedom on user root 0) AND
`groundNatEntriesTB` (`NatLib` grounding + trap-freedom on every `NatLib` entry). -/
def groundCellsStdin (lib : Recheck.NatLib.Prepared) (art : CellsArtifact)
    (cert : CellsGroundedCert) (root0 : Recheck.Root) (ids : Exe.ByteArrayIds)
    (sc : SrcShape.Cert) (target : Ixon.Address) (limits : Ix.Kernel.Admission.Limits) :
    Except Err IxCC.Correct.Abi := do
  let k' ← (IxCC.Correct.trapFreeKernel lib.input.env lib.input.program
      (IxCC.Correct.arrayLtRecordFor lib.input.program) limits).mapError fun msg =>
    { stage := .cert, code := "ground.trapfree", message := msg }
  let abi ← (IxCC.Correct.groundShapeCheckStdinATB lib.input.kernel k' art.src art.checked
      cert.base.relevance (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) ids sc
      (IxCC.Correct.arrayLtThmFor lib.input.program) target).mapError fun msg =>
    { stage := .cert, code := "ground.tier1", message := msg }
  let () ← (IxCC.Correct.groundNatEntriesTB lib.input.kernel k' art.src cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm)) (IxCC.Correct.arrayLtThmFor lib.input.program)).mapError fun msg =>
    { stage := .cert, code := "ground.natlib", message := msg }
  pure abi

/-- **Self-contained grounded verifier for a shipped `.ix.cert` Mode `0x03` (`isStdin := true`)
standard-input counted-cells ELF image**: verifies trailer extraction, canonical Mode `0x03`
payload decoding (`isStdin = true`), `CompileClaim` well-formedness / `plainRc` policy /
non-empty `roleTable`, kernel admission (`ingressHints`), `NatLib.prepare`, full
`runCellsBytes` / `runOptCellsBytes` replay, `CompileClaim.checkSeedClosure`, canonical
relevance, Ixon v5 `Definition.asserts` and written ownership contracts, deterministic
`X86.Exe.Bytes.writeChecked` re-assembly, whole-image `checkTrailer`, `SrcShape.certOkT`,
stdin grounding + trap-freedom (`groundShapeCheckStdinATB`), and `NatLib` grounding +
trap-freedom (`groundNatEntriesTB`) + shape / arity / `Bool` / root-index / non-library-root-0
gates. -/
def verifyCellsExeBytesGroundedBytes (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGroundedBytes := do
  let (coreSz, payloadBytes) ← (extractTrailerStrict exeBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.trailer", message := e.render }
  let payload ← CellsGroundedPayload.decode payloadBytes
  let () ← requireB payload.isStdin
    { stage := .exe, code := "exe.cert.mode",
      message := "Mode 0x03 executable uses plain-argv convention; verify with verifyCellsExeBytesGrounded" }
  let claim ← requireSome
    { stage := .exe, code := "exe.cert.claim",
      message := "malformed CompileClaim bytes in Mode 0x03 .ix.cert" }
    (CompileClaim.ofClaimBytes payload.claimBytes)
  let () ← requireB (claim.checkWellFormed && decide (claim.policy = cellsGroundedPolicy) &&
      claim.roleTable.isSome)
    { stage := .exe, code := "exe.cert.claim",
      message := "CompileClaim failed well-formedness, plainRc policy, or roleTable check" }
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
  let input ← art.exeInputBytes layout
  let ce ← (X86.Exe.Bytes.writeChecked input).mapError fun e =>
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
    { stage := .exe, code := "exe.cert.root",
      message := "stdin artifact root 0 does not take a single ByteArray parameter" }
    (Exe.rootByteArrayIds? art.src root0)
  let () ← requireB
    (root0.params == claim.abiArity && Ixon.Address.blake3Pure art.object == claim.elfHash)
    { stage := .exe, code := "exe.cert.claim",
      message := "replayed counted-cells stdin artifact disagrees with CompileClaim" }
  let sc ← decodeCellsShape payload.shapeBytes
  let () ← requireB (SrcShape.certOkT art.src sc)
    { stage := .cert, code := "shape.cert",
      message := "the shape certificate does not check" }
  let abi ← groundCellsStdin lib art cert root0 ids sc claim.target limits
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
  let () ← requireB (cellsExtraUserRootsOkB art.src sc lib.nUser)
    { stage := .cert, code := "shape.multiroot",
      message := "shape certificate does not cover every additional user root" }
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
    ids
    shapeCert := sc
    coreSize := ce.checked.bytes.size
    payloadSize := payloadBytes.size
    objectSize := art.object.size
  }

/-- Unpack `replayCellsBytesGrounded` into either unoptimized `runCellsBytes` or optimized
`runOptCellsBytes`. -/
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

/-- Unpack `groundCellsStdin` into the trap-free stdin grounding and `NatLib` decisions. -/
theorem groundCellsStdin_parts {lib : Recheck.NatLib.Prepared} {art : CellsArtifact}
    {cert : CellsGroundedCert} {root0 : Recheck.Root} {ids : Exe.ByteArrayIds}
    {sc : SrcShape.Cert} {target : Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {abi : IxCC.Correct.Abi}
    (h : groundCellsStdin lib art cert root0 ids sc target limits = .ok abi) :
    ∃ k',
      IxCC.Correct.groundShapeCheckStdinATB lib.input.kernel k' art.src art.checked
        cert.base.relevance (treeViewOf art.anf.ctors (fun _ => root0.ty) 0) ids sc
        (IxCC.Correct.arrayLtThmFor lib.input.program) target = .ok abi ∧
      IxCC.Correct.groundNatEntriesTB lib.input.kernel k' art.src cert.base.relevance
        (lib.entries.map fun e => (e.op, e.entry, e.thm)) (IxCC.Correct.arrayLtThmFor lib.input.program) = .ok () ∧
      IxCC.Correct.groundNatEntries lib.input.kernel art.src cert.base.relevance
        (lib.entries.map fun e => (e.op, e.entry, e.thm)) = .ok () := by
  unfold groundCellsStdin at h
  obtain ⟨k', _, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨abi', hgrM, h⟩ := cellsGrounded_bind_ok h
  have hgr := cellsGrounded_mapError_ok hgrM
  obtain ⟨u, hgnM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hgn := cellsGrounded_mapError_ok hgnM
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨k', hgr, hgn, (IxCC.Correct.groundNatEntriesTB_natEntries hgn).1⟩

/-- Bundled `NatLib` and claim-policy boolean gates checked by `verifyCellsExeBytesGroundedBytes`. -/
structure CellsGroundedBytesGates (vg : VerifiedCellsExeGroundedBytes)
    (lib : Recheck.NatLib.Prepared) : Prop where
  claimWf : vg.claim.checkWellFormed = true
  claimPolicy : vg.claim.policy = cellsGroundedPolicy
  claimRoleSome : vg.claim.roleTable.isSome = true
  shapeOkT : SrcShape.certOkT vg.art.src vg.shapeCert = true
  boolEnumOk : cellsBoolEnumOkB vg.art.src vg.shapeCert = true
  entriesArityOk : cellsEntriesDeclaredArityB vg.art.src lib.entries = true
  entriesShapeOk : cellsEntriesShapeOkB vg.art.src vg.shapeCert lib.entries = true
  entriesRootsOk : cellsEntriesRootsOkB vg.art.src lib.nUser lib.entries = true
  extraUserRootsOk : cellsExtraUserRootsOkB vg.art.src vg.shapeCert lib.nUser = true
  notLib0 : cellsNotLib0B vg.art.fir vg.art.slow = true

/-- Proof obligations established by an accepted `verifyCellsExeBytesGroundedBytes` run. -/
structure CellsGroundedBytesProofs (exeBytes : ByteArray) (extEnv? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout)
    (vg : VerifiedCellsExeGroundedBytes)
    (coreSz : Nat) (payloadBytes : ByteArray) (payload : CellsGroundedPayload)
    (envBytes eqRaw : ByteArray) (hints : Src.Hints) (inp0 : Recheck.Input)
    (lib : Recheck.NatLib.Prepared) (cfg : Recheck.Config)
    (ce : X86.Exe.Bytes.Certified vg.input) (root0 : Recheck.Root)
    (k' : Src.KernelFront.Kernel) : Prop where
  extract : X86.Exe.Cert.extractTrailer exeBytes = .ok (coreSz, payloadBytes)
  decodePayload : CellsGroundedPayload.decode payloadBytes = .ok payload
  isStdinTrue : payload.isStdin = true
  claimDecode : CompileClaim.ofClaimBytes payload.claimBytes = some vg.claim
  resolveEnv : resolveCellsEnvBytes payload extEnv? = .ok envBytes
  ingress : Recheck.ingressHints envBytes hints
    (CompileClaim.selectTargetRootsH { names := payload.rootNames } hints vg.claim.target)
    limits = .ok inp0
  envRoot : inp0.env.root = vg.claim.env
  roleTable : inp0.env.bindingAddress = vg.claim.roleTable
  prepare : Recheck.NatLib.prepare inp0 = .ok lib
  replay :
    (vg.isOpt = false ∧ ∃ c : CellsCert, vg.cert = .unopt c ∧
      decodeCells payload.certBytes = .ok c ∧ encodeCells c = payload.certBytes ∧
      runCellsBytes cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok vg.art) ∨
    (vg.isOpt = true ∧ ∃ c : CellsOptCert, vg.cert = .opt c ∧
      decodeCellsOpt payload.certBytes = .ok c ∧ encodeCellsOpt c = payload.certBytes ∧
      runOptCellsBytes cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok vg.art)
  seedClosure : ∃ cl : CompileClaim.ClosureAccepted lib.input vg.claim.target vg.cert.base.table limits,
    CompileClaim.checkSeedClosure lib.input vg.claim.target vg.cert.base.table limits = .ok cl
  canonRel :
    Recheck.checkCanonicalRelevance cfg lib.input vg.cert.base.table vg.cert.base.relevance = true
  defAssertsOk :
    checkCellsGroundedAsserts lib.input.kernel.rd vg.cert vg.art ll = .ok ()
  exeInputBytes : vg.art.exeInputBytes vg.layout = .ok vg.input
  writeChecked : X86.Exe.Bytes.writeChecked vg.input = .ok ce
  trailerOk : X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes = true
  rootHead : vg.art.roots.head? = some root0
  idsEq : Exe.rootByteArrayIds? vg.art.src root0 = some vg.ids
  groundStdinATB :
    IxCC.Correct.groundShapeCheckStdinATB lib.input.kernel k' vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) vg.ids
      vg.shapeCert (IxCC.Correct.arrayLtThmFor lib.input.program) vg.claim.target = .ok vg.abi
  groundNatTB :
    IxCC.Correct.groundNatEntriesTB lib.input.kernel k' vg.art.src vg.cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm)) (IxCC.Correct.arrayLtThmFor lib.input.program) = .ok ()
  groundNat : IxCC.Correct.groundNatEntries lib.input.kernel vg.art.src vg.cert.base.relevance
    (lib.entries.map fun e => (e.op, e.entry, e.thm)) = .ok ()
  gates : CellsGroundedBytesGates vg lib

/-- **Unpack an accepted `verifyCellsExeBytesGroundedBytes` run** into every verified certificate,
ingress, stdin replay, ELF re-assembly, trailer, grounding, trap-freedom, and shape witness. -/
theorem verifyCellsExeBytesGroundedBytes_parts {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : ListLayout} {vg : VerifiedCellsExeGroundedBytes}
    (h : verifyCellsExeBytesGroundedBytes exeBytes extEnv? extEq? limits ll = .ok vg) :
    ∃ coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k',
      CellsGroundedBytesProofs exeBytes extEnv? limits ll vg
        coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k' := by
  unfold verifyCellsExeBytesGroundedBytes at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := cellsGrounded_bind_ok h
  have hext := extractTrailerStrict_extractTrailer (cellsGrounded_mapError_ok hextM)
  obtain ⟨payload, hdec, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hstdinM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hstdin := requireB_ok hstdinM
  obtain ⟨claim, hclM, h⟩ := cellsGrounded_bind_ok h
  have hcl := requireSome_ok hclM
  obtain ⟨u, hwfM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hwfPol := requireB_ok hwfM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfPol
  obtain ⟨⟨hwf, hpol⟩, hroleSome⟩ := hwfPol
  obtain ⟨envBytes, hresEnv, h⟩ := cellsGrounded_bind_ok h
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
  obtain ⟨ids, hidsM, h⟩ := cellsGrounded_bind_ok h
  have hids := requireSome_ok hidsM
  obtain ⟨u, -, h⟩ := cellsGrounded_bind_ok h
  cases u
  obtain ⟨sc, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hcertOkM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hcertOk := requireB_ok hcertOkM
  obtain ⟨abi, hgs, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨k', hStdinATB, hNatTB, hgn⟩ := groundCellsStdin_parts hgs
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
  obtain ⟨u, hxrtEM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hxrtE := requireB_ok hxrtEM
  obtain ⟨u, hnl0M, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hnl0 := requireB_ok hnl0M
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst vg
  exact ⟨coreSz, payloadBytes, payload, envBytes, eqRaw, hints, inp0, lib,
    { Recheck.Config.forInput { names := payload.rootNames } lib.input with
      isa := if payload.isaV3 then some .modern else some .base
      requireIsa := if payload.isaV3 then some .modern else none },
    ce, root0, k',
    { extract := hext
      decodePayload := hdec
      isStdinTrue := hstdin
      claimDecode := hcl
      resolveEnv := hresEnv
      ingress := hing
      envRoot := henv
      roleTable := hrole
      prepare := hprep
      replay := replayCellsBytesGrounded_parts hrep
      seedClosure := ⟨cl, hclSeed⟩
      canonRel := hrel
      defAssertsOk := hda
      exeInputBytes := hinp
      writeChecked := hce
      trailerOk := hchk
      rootHead := hr0
      idsEq := hids
      groundStdinATB := hStdinATB
      groundNatTB := hNatTB
      groundNat := hgn
      gates := {
        claimWf := hwf
        claimPolicy := hpol
        claimRoleSome := hroleSome
        shapeOkT := hcertOk
        boolEnumOk := hbool
        entriesArityOk := harE
        entriesShapeOk := hshE
        entriesRootsOk := hrE
        extraUserRootsOk := hxrtE
        notLib0 := hnl0
      } }⟩

/-! ## Section 7: Mode `0x04` Self-Contained Grounded Cells Payload (`IsaTarget` + Feature Mask) -/

/-- Format version tag `0x04`: self-contained grounded counted-cells `.ix.cert` payload carrying
structured `Xv.Select.IsaTarget` and exact 32-bit `requiredFeatures` bitmask (supporting
`base`, `modern`, and `avx512` while keeping Mode `0x03` byte-identical for pinned EP1 ELFs). -/
def modeCellsGroundedV4 : UInt8 := 0x04

/-- Encode a `Xv.Select.IsaTarget` canonically as 1 byte (`0 = .base`, `1 = .modern`, `2 = .avx512`). -/
private def putIsaTarget (t : Xv.Select.IsaTarget) : List UInt8 :=
  [t.toUInt8]

/-- Decode a canonical 1-byte `Xv.Select.IsaTarget` tag (rejects values `≥ 0x03`). -/
private def getIsaTarget : Dec Xv.Select.IsaTarget := fun bs =>
  match bs with
  | b :: rest => (Xv.Select.IsaTarget.ofUInt8? b).map fun t => (t, rest)
  | [] => none

private theorem getIsaTarget_putIsaTarget (t : Xv.Select.IsaTarget) (r : List UInt8) :
    getIsaTarget (putIsaTarget t ++ r) = some (t, r) := by
  unfold getIsaTarget putIsaTarget
  simp [Xv.Select.IsaTarget.ofUInt8?_toUInt8]

/-- Encode a `UInt32` canonically as 4 little-endian bytes. -/
private def putUInt32LE (w : UInt32) : List UInt8 :=
  let n := w.toNat
  [UInt8.ofNat (n % 256),
   UInt8.ofNat ((n / 256) % 256),
   UInt8.ofNat ((n / 65536) % 256),
   UInt8.ofNat ((n / 16777216) % 256)]

/-- Decode a fixed-width 4-byte little-endian `UInt32`. -/
private def getUInt32LE : Dec UInt32 := fun bs =>
  match bs with
  | b0 :: b1 :: b2 :: b3 :: rest =>
    let n := b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat
    some (UInt32.ofNat n, rest)
  | _ => none

private theorem getUInt32LE_putUInt32LE (w : UInt32) (r : List UInt8) :
    getUInt32LE (putUInt32LE w ++ r) = some (w, r) := by
  unfold getUInt32LE putUInt32LE
  simp only [List.cons_append, List.nil_append, UInt8.toNat_ofNat', Option.some.injEq,
    Prod.mk.injEq, and_true]
  have hlt : w.toNat < 2 ^ 32 := w.toNat_lt
  have hnat :
      w.toNat % 256 % 256 + 256 * (w.toNat / 256 % 256 % 256) +
        65536 * (w.toNat / 65536 % 256 % 256) +
        16777216 * (w.toNat / 16777216 % 256 % 256) = w.toNat := by
    omega
  rw [hnat, UInt32.ofNat_toNat]

/-- Structured contents of a self-contained `.ix.cert` Mode `0x04` counted-cells trailer. -/
structure CellsGroundedPayloadV4 where
  isOpt : Bool
  isaTarget : Xv.Select.IsaTarget
  requiredFeatures : UInt32
  isStdin : Bool := false
  stack : Nat
  region : Nat
  rootNames : List String
  claimBytes : ByteArray
  certBytes : ByteArray
  envBytes : ByteArray
  eqBytes : ByteArray
  shapeBytes : ByteArray
  deriving BEq, Repr, Inhabited

namespace CellsGroundedPayloadV4

/-- Well-formedness bounds for canonical encoding via `Recheck.Codec` primitives. -/
def WellFormed (p : CellsGroundedPayloadV4) : Prop :=
  p.stack < natBound ∧
  p.region < natBound ∧
  p.rootNames.length < natBound ∧
  (∀ s ∈ p.rootNames, s.toUTF8.size < natBound) ∧
  p.claimBytes.size < natBound ∧
  p.certBytes.size < natBound ∧
  p.envBytes.size < natBound ∧
  p.eqBytes.size < natBound ∧
  p.shapeBytes.size < natBound

/-- Canonical body bytes of `CellsGroundedPayloadV4` after the 9-byte `certMagic ++ [0x04]`
header. -/
def putBody (p : CellsGroundedPayloadV4) : List UInt8 :=
  putBool p.isOpt ++
  putIsaTarget p.isaTarget ++
  putUInt32LE p.requiredFeatures ++
  putBool p.isStdin ++
  putNat p.stack ++
  putNat p.region ++
  putList CellsGroundedPayload.putString p.rootNames ++
  putBytes p.claimBytes ++
  putBytes p.certBytes ++
  putBytes p.envBytes ++
  putBytes p.eqBytes ++
  putBytes p.shapeBytes

/-- Body decoder for `CellsGroundedPayloadV4`. -/
def getBody : Dec CellsGroundedPayloadV4 := fun bs => do
  let (isOpt, bs) ← getBool bs
  let (isaTarget, bs) ← getIsaTarget bs
  let (requiredFeatures, bs) ← getUInt32LE bs
  let (isStdin, bs) ← getBool bs
  let (stack, bs) ← getNat bs
  let (region, bs) ← getNat bs
  let (rootNames, bs) ← getList CellsGroundedPayload.getString bs
  let (claimBytes, bs) ← getBytes bs
  let (certBytes, bs) ← getBytes bs
  let (envBytes, bs) ← getBytes bs
  let (eqBytes, bs) ← getBytes bs
  let (shapeBytes, bs) ← getBytes bs
  pure ({ isOpt, isaTarget, requiredFeatures, isStdin, stack, region, rootNames, claimBytes,
          certBytes, envBytes, eqBytes, shapeBytes }, bs)

/-- Exact 9-byte header: `X86.Exe.Cert.certMagic` (`"IXCERT\0\3"`) followed by
`modeCellsGroundedV4` (`0x04`). -/
def headerBytes : List UInt8 :=
  X86.Exe.Cert.certMagic.data.toList ++ [modeCellsGroundedV4]

/-- Canonically serialize a `CellsGroundedPayloadV4` into `.ix.cert` Mode `0x04` bytes. -/
def encode (p : CellsGroundedPayloadV4) : ByteArray :=
  ⟨(headerBytes ++ putBody p).toArray⟩

/-- Strip the exact 9-byte Mode `0x04` header, returning the payload body bytes. -/
def stripHeader? (bs : ByteArray) : Option (List UInt8) :=
  let l := bs.data.toList
  if l.take headerBytes.length = headerBytes then some (l.drop headerBytes.length)
  else none

/-- Canonical decoder for a `.ix.cert` Mode `0x04` counted-cells payload. -/
def decode (bs : ByteArray) : Except Err CellsGroundedPayloadV4 :=
  match stripHeader? bs with
  | none =>
    .error { stage := .exe, code := "exe.cert.payload",
             message := "not a Mode 0x04 grounded counted-cells .ix.cert payload" }
  | some body =>
    match getBody body with
    | some (p, []) =>
      if p.encode.data = bs.data then .ok p
      else .error { stage := .exe, code := "exe.cert.payload",
                    message := "non-canonical Mode 0x04 grounded counted-cells payload" }
    | _ =>
      .error { stage := .exe, code := "exe.cert.payload",
               message := "malformed Mode 0x04 grounded counted-cells payload body" }

/-- Forget the Mode `0x04` `isaTarget`/`requiredFeatures` metadata to the matching Mode `0x03`
view (used solely for reusing `resolveCellsEnvBytes`/`resolveCellsEqBytes`). -/
def toV3View (p : CellsGroundedPayloadV4) : CellsGroundedPayload := {
  isOpt := p.isOpt
  isaV3 := p.isaTarget != .base
  isStdin := p.isStdin
  stack := p.stack
  region := p.region
  rootNames := p.rootNames
  claimBytes := p.claimBytes
  certBytes := p.certBytes
  envBytes := p.envBytes
  eqBytes := p.eqBytes
  shapeBytes := p.shapeBytes
}

theorem getBody_putBody (p : CellsGroundedPayloadV4) (hwf : p.WellFormed) (r : List UInt8) :
    getBody (putBody p ++ r) = some (p, r) := by
  obtain ⟨hstk, hreg, hrlen, hrutf, hcl, hce, henv, heq, hsh⟩ := hwf
  unfold getBody putBody
  simp only [List.append_assoc, bind, Option.bind_some, pure,
    getBool_putBool, getIsaTarget_putIsaTarget, getUInt32LE_putUInt32LE,
    getNat_putNat _ _ hstk, getNat_putNat _ _ hreg,
    getList_putList p.rootNames _ hrlen (fun s _ => CellsGroundedPayload.putString_ne_nil s)
      (fun s hs r' => CellsGroundedPayload.getString_putString s (hrutf s hs) r'),
    getBytes_putBytes _ hcl, getBytes_putBytes _ hce, getBytes_putBytes _ henv,
    getBytes_putBytes _ heq, getBytes_putBytes _ hsh]

theorem stripHeader?_encode (p : CellsGroundedPayloadV4) :
    stripHeader? p.encode = some (putBody p) := by
  unfold stripHeader? encode
  simp only [List.take_left' rfl, ↓reduceIte, List.drop_left' rfl]

/-- Canonicality: every byte stream accepted by `CellsGroundedPayloadV4.decode` equals `p.encode`. -/
theorem decode_eq {bs : ByteArray} {p : CellsGroundedPayloadV4} (h : decode bs = .ok p) :
    p.encode = bs := by
  unfold decode at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; exact bytes_eq ‹_›
      · cases h
    · cases h

/-- Round-trip: every well-formed `CellsGroundedPayloadV4` decodes back from `p.encode`. -/
theorem decode_encode (p : CellsGroundedPayloadV4) (hwf : p.WellFormed) :
    decode p.encode = .ok p := by
  unfold decode
  rw [stripHeader?_encode]
  have hb := getBody_putBody p hwf []
  rw [List.append_nil] at hb
  simp [hb]

end CellsGroundedPayloadV4

/-- Attach a hardened `.ix.cert` Mode `0x04` trailer carrying `payload` to `coreBytes`. -/
def attachCellsGroundedTrailerV4 (coreBytes : ByteArray) (payload : CellsGroundedPayloadV4) :
    Except Err ByteArray := do
  let payloadBytes := payload.encode
  let bytes ← (X86.Exe.Cert.attachTrailer coreBytes payloadBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.attach", message := e.render }
  unless X86.Exe.Cert.checkTrailer coreBytes payloadBytes bytes do
    throw { stage := .exe, code := "exe.cert.attach",
            message := "Mode 0x04 grounded executable failed trailer self-check" }
  pure bytes

/-- Build a self-contained `.ix.cert` Mode `0x04` plain-argv counted-cells executable recording
`isaTarget` and exact `Xv.Select.IsaTarget.programFeatures art.backend.program`. -/
def buildCellsGroundedExeV4 (inp : Recheck.Input) (rootSelection : List String)
    (isOpt : Bool) (isaTarget : Xv.Select.IsaTarget) (certBytes : ByteArray) (art : CellsArtifact)
    (layout : X86.Exe.Layout) (envBytes eqBytes shapeBytes : ByteArray) :
    Except Err (ByteArray × CompileClaim) := do
  let some (target, _) := inp.program.roots.head?
    | throw { stage := .exe, code := "exe.cert.root", message := "ingested program has no root" }
  let some root := art.roots.head?
    | throw { stage := .exe, code := "exe.cert.root", message := "artifact has no root" }
  let requiredFeatures := Xv.Select.IsaTarget.programFeatures art.backend.program
  unless isaTarget.allowsFeatures requiredFeatures do
    throw { stage := .exe, code := "exe.isa",
            message := s!"artifact uses features 0x{String.ofList (Nat.toDigits 16 requiredFeatures.toNat)} \
              outside {isaTarget.name}" }
  let core ← art.buildExe layout
  let claim : CompileClaim := {
    env := inp.env.root
    roleTable := inp.env.bindingAddress
    target
    policy := cellsGroundedPolicy
    abiArity := root.params
    elfHash := Ixon.Address.blake3Pure art.object
  }
  let payload : CellsGroundedPayloadV4 := {
    isOpt
    isaTarget
    requiredFeatures
    isStdin := false
    stack := layout.stack
    region := layout.region
    rootNames := rootSelection
    claimBytes := claim.toClaimBytes
    certBytes
    envBytes
    eqBytes
    shapeBytes
  }
  let bytes ← attachCellsGroundedTrailerV4 core payload
  pure (bytes, claim)

/-- Build a self-contained `.ix.cert` Mode `0x04` (`isStdin := true`) standard-input
counted-cells executable recording `isaTarget` and exact `requiredFeatures`. -/
def buildCellsGroundedBytesExeV4 (inp : Recheck.Input) (rootSelection : List String)
    (isOpt : Bool) (isaTarget : Xv.Select.IsaTarget) (certBytes : ByteArray) (art : CellsArtifact)
    (layout : X86.Exe.Layout) (envBytes eqBytes shapeBytes : ByteArray) :
    Except Err (ByteArray × CompileClaim) := do
  let some (target, _) := inp.program.roots.head?
    | throw { stage := .exe, code := "exe.cert.root", message := "ingested program has no root" }
  let some root := art.roots.head?
    | throw { stage := .exe, code := "exe.cert.root", message := "artifact has no root" }
  let requiredFeatures := Xv.Select.IsaTarget.programFeatures art.backend.program
  unless isaTarget.allowsFeatures requiredFeatures do
    throw { stage := .exe, code := "exe.isa",
            message := s!"artifact uses features 0x{String.ofList (Nat.toDigits 16 requiredFeatures.toNat)} \
              outside {isaTarget.name}" }
  let core ← buildCellsBytesExeBytes art layout
  let claim : CompileClaim := {
    env := inp.env.root
    roleTable := inp.env.bindingAddress
    target
    policy := cellsGroundedPolicy
    abiArity := root.params
    elfHash := Ixon.Address.blake3Pure art.object
  }
  let payload : CellsGroundedPayloadV4 := {
    isOpt
    isaTarget
    requiredFeatures
    isStdin := true
    stack := layout.stack
    region := layout.region
    rootNames := rootSelection
    claimBytes := claim.toClaimBytes
    certBytes
    envBytes
    eqBytes
    shapeBytes
  }
  let bytes ← attachCellsGroundedTrailerV4 core payload
  pure (bytes, claim)

/-- Extract and canonically decode a Mode `0x04` payload from `exeBytes`. -/
def peekCellsGroundedPayloadV4? (exeBytes : ByteArray) : Option CellsGroundedPayloadV4 :=
  match extractTrailerStrict exeBytes with
  | .error _ => none
  | .ok (_, payloadBytes) =>
    match CellsGroundedPayloadV4.decode payloadBytes with
    | .ok p => some p
    | .error _ => none

/-- Summary returned by an accepted `verifyCellsExeBytesGroundedV4` run. -/
structure VerifiedCellsExeGroundedV4 where
  claim : CompileClaim
  abi : IxCC.Correct.Abi
  layout : X86.Exe.Layout
  rootNames : List String
  isOpt : Bool
  isaTarget : Xv.Select.IsaTarget
  requiredFeatures : UInt32
  cert : CellsGroundedCert
  art : CellsArtifact
  input : X86.Exe.Input
  shapeCert : SrcShape.Cert
  isScalarShape : Bool
  coreSize : Nat
  payloadSize : Nat
  objectSize : Nat

/-- Forget Mode `0x04`-specific `isaTarget`/`requiredFeatures` to the Mode `0x03` summary
(`isaV3 := vg.isaTarget != .base`), preserving every claim, ABI, layout, artifact, input, and
shape-certificate field verbatim. -/
def VerifiedCellsExeGroundedV4.toV3 (vg : VerifiedCellsExeGroundedV4) :
    VerifiedCellsExeGrounded := {
  claim := vg.claim
  abi := vg.abi
  layout := vg.layout
  rootNames := vg.rootNames
  isOpt := vg.isOpt
  isaV3 := vg.isaTarget != .base
  cert := vg.cert
  art := vg.art
  input := vg.input
  shapeCert := vg.shapeCert
  isScalarShape := vg.isScalarShape
  coreSize := vg.coreSize
  payloadSize := vg.payloadSize
  objectSize := vg.objectSize
}

/-- Summary returned by an accepted `verifyCellsExeBytesGroundedBytesV4` run. -/
structure VerifiedCellsExeGroundedBytesV4 where
  claim : CompileClaim
  abi : IxCC.Correct.Abi
  layout : X86.Exe.Layout
  rootNames : List String
  isOpt : Bool
  isaTarget : Xv.Select.IsaTarget
  requiredFeatures : UInt32
  cert : CellsGroundedCert
  art : CellsArtifact
  input : X86.Exe.Input
  ids : Exe.ByteArrayIds
  shapeCert : SrcShape.Cert
  coreSize : Nat
  payloadSize : Nat
  objectSize : Nat

/-- Self-contained grounded verifier for a shipped `.ix.cert` Mode `0x04` plain-argv
counted-cells ELF image (enforces `extractTrailerStrict`, exact `requiredFeatures` match,
`isaTarget.allowsFeatures`, and `requiredIsaOf.within isaTarget` in addition to every Mode `0x03`
replay/claim/assert/shape/grounding gate). -/
def verifyCellsExeBytesGroundedV4 (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGroundedV4 := do
  let (coreSz, payloadBytes) ← (extractTrailerStrict exeBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.trailer", message := e.render }
  let payload ← CellsGroundedPayloadV4.decode payloadBytes
  let () ← requireB (!payload.isStdin)
    { stage := .exe, code := "exe.cert.mode",
      message := "Mode 0x04 executable uses --stdin convention; verify with verifyCellsExeBytesGroundedBytesV4" }
  let () ← requireB (payload.isaTarget.allowsFeatures payload.requiredFeatures)
    { stage := .exe, code := "exe.cert.isa",
      message := "Mode 0x04 requiredFeatures exceeds declared isaTarget profile" }
  let claim ← requireSome
    { stage := .exe, code := "exe.cert.claim",
      message := "malformed CompileClaim bytes in Mode 0x04 .ix.cert" }
    (CompileClaim.ofClaimBytes payload.claimBytes)
  let () ← requireB (claim.checkWellFormed && decide (claim.policy = cellsGroundedPolicy) &&
      claim.roleTable.isSome)
    { stage := .exe, code := "exe.cert.claim",
      message := "CompileClaim failed well-formedness, plainRc policy, or roleTable check" }
  let v3View := payload.toV3View
  let envBytes ← resolveCellsEnvBytes v3View extEnv?
  let eqRaw ← resolveCellsEqBytes v3View extEq?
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
    isa := some payload.isaTarget
    requireIsa := some payload.isaTarget
  }
  let (cert, art) ← replayCellsGrounded payload.isOpt cfg lib payload.certBytes ll
  let actualFeats := Xv.Select.IsaTarget.programFeatures art.backend.program
  let () ← requireB (actualFeats == payload.requiredFeatures &&
      (requiredIsaOf art.backend.program).within payload.isaTarget)
    { stage := .exe, code := "exe.cert.isa",
      message := "replayed program ISA tier or feature bitmask disagrees with Mode 0x04 .ix.cert" }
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
  let abi ← groundCellsPlain lib art cert root0 sc isScalarShape claim.target limits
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
  let () ← requireB (cellsExtraUserRootsOkB art.src sc lib.nUser)
    { stage := .cert, code := "shape.multiroot",
      message := "shape certificate does not cover every additional user root" }
  let () ← requireB (cellsNotLib0B art.fir art.slow)
    { stage := .cert, code := "natlib.root0",
      message := "user root 0 aliases a slow Nat library entry" }
  pure {
    claim
    abi
    layout
    rootNames := payload.rootNames
    isOpt := payload.isOpt
    isaTarget := payload.isaTarget
    requiredFeatures := payload.requiredFeatures
    cert
    art
    input
    shapeCert := sc
    isScalarShape
    coreSize := ce.checked.bytes.size
    payloadSize := payloadBytes.size
    objectSize := art.object.size
  }

/-- Full structural witness unpacked from an accepted `verifyCellsExeBytesGroundedV4` run. -/
structure CellsGroundedWitnessV4 (exeBytes : ByteArray) (extEnv? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout)
    (vg : VerifiedCellsExeGroundedV4) where
  coreSz : Nat
  payloadBytes : ByteArray
  payload : CellsGroundedPayloadV4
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
  decodePayload : CellsGroundedPayloadV4.decode payloadBytes = .ok payload
  isStdinFalse : payload.isStdin = false
  isaAllowsFeats : vg.isaTarget.allowsFeatures vg.requiredFeatures = true
  claimDecode : CompileClaim.ofClaimBytes payload.claimBytes = some vg.claim
  claimWf : vg.claim.checkWellFormed = true
  claimPolicy : vg.claim.policy = cellsGroundedPolicy
  claimRoleSome : vg.claim.roleTable.isSome = true
  resolveEnv : resolveCellsEnvBytes payload.toV3View extEnv? = .ok envBytes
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
  actualFeatsEq : Xv.Select.IsaTarget.programFeatures vg.art.backend.program = vg.requiredFeatures
  requiredIsaWithin : (requiredIsaOf vg.art.backend.program).within vg.isaTarget = true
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
  groundScalar : vg.isScalarShape = true →
    IxCC.Correct.groundCheck lib.input.kernel vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0)
      vg.claim.target = .ok vg.abi
  groundArray : vg.isScalarShape = false →
    ∃ k', IxCC.Correct.groundShapeCheckSrcATB lib.input.kernel k' vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) vg.shapeCert
      (IxCC.Correct.arrayLtThmFor lib.input.program) vg.claim.target = .ok vg.abi ∧
    IxCC.Correct.groundNatEntriesTB lib.input.kernel k' vg.art.src vg.cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm)) (IxCC.Correct.arrayLtThmFor lib.input.program) = .ok ()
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
  extraUserRootsOk : cellsExtraUserRootsOkB vg.art.src vg.shapeCert lib.nUser = true
  notLib0 : cellsNotLib0B vg.art.fir vg.art.slow = true

/-- **Unpack an accepted `verifyCellsExeBytesGroundedV4` run** into every verified certificate,
ISA profile/feature-mask gate, ingress, replay, ELF re-assembly, trailer, grounding, and shape
witness. -/
theorem verifyCellsExeBytesGroundedV4_parts {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : ListLayout} {vg : VerifiedCellsExeGroundedV4}
    (h : verifyCellsExeBytesGroundedV4 exeBytes extEnv? extEq? limits ll = .ok vg) :
    Nonempty (CellsGroundedWitnessV4 exeBytes extEnv? limits ll vg) := by
  unfold verifyCellsExeBytesGroundedV4 at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := cellsGrounded_bind_ok h
  have hext := extractTrailerStrict_extractTrailer (cellsGrounded_mapError_ok hextM)
  obtain ⟨payload, hdec, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hstdinM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hstdin : payload.isStdin = false := by
    have hnot := requireB_ok hstdinM
    simpa using hnot
  obtain ⟨u, hallowM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hallow := requireB_ok hallowM
  obtain ⟨claim, hclM, h⟩ := cellsGrounded_bind_ok h
  have hcl := requireSome_ok hclM
  obtain ⟨u, hwfM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hwfPol := requireB_ok hwfM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfPol
  obtain ⟨⟨hwf, hpol⟩, hroleSome⟩ := hwfPol
  obtain ⟨envBytes, hresEnv, h⟩ := cellsGrounded_bind_ok h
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
  obtain ⟨u, hfeatsM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hfeats := requireB_ok hfeatsM
  simp only [Bool.and_eq_true, beq_iff_eq] at hfeats
  obtain ⟨hfeatsEq, hwithin⟩ := hfeats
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
  obtain ⟨abi, hgp, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨hgrScalar, hgrArray, hgn⟩ := groundCellsPlain_parts hgp
  obtain ⟨⟨rootAddr, rootCId⟩, hsrM, h⟩ := cellsGrounded_bind_ok h
  have hsr := requireSome_ok hsrM
  obtain ⟨res, hresM, h⟩ := cellsGrounded_bind_ok h
  have hres := requireSome_ok hresM
  obtain ⟨u, hsrBM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hsrB := requireB_ok hsrBM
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
  obtain ⟨u, hxrtEM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hxrtE := requireB_ok hxrtEM
  obtain ⟨u, hnl0M, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hnl0 := requireB_ok hnl0M
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst vg
  exact ⟨{
    coreSz, payloadBytes, payload, envBytes, eqRaw, hints, inp0, lib
    cfg := { Recheck.Config.forInput { names := payload.rootNames } lib.input with
      isa := some payload.isaTarget
      requireIsa := some payload.isaTarget }
    ce, root0, rootAddr, rootCId, res
    extract := hext
    decodePayload := hdec
    isStdinFalse := hstdin
    isaAllowsFeats := hallow
    claimDecode := hcl
    claimWf := hwf
    claimPolicy := hpol
    claimRoleSome := hroleSome
    resolveEnv := hresEnv
    ingress := hing
    envRoot := henv
    roleTable := hrole
    prepare := hprep
    replay := replayCellsGrounded_parts hrep
    actualFeatsEq := hfeatsEq
    requiredIsaWithin := hwithin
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
    groundScalar := hgrScalar
    groundArray := hgrArray
    srcRootHead := hsr
    resTyEq := hres
    shapeRoot := hsrB
    groundNat := hgn
    boolEnumOk := hbool
    entriesArityOk := harE
    entriesShapeOk := hshE
    entriesRootsOk := hrE
    extraUserRootsOk := hxrtE
    notLib0 := hnl0
  }⟩

/-- Self-contained grounded verifier for a shipped `.ix.cert` Mode `0x04` (`isStdin := true`)
standard-input counted-cells ELF image. -/
def verifyCellsExeBytesGroundedBytesV4 (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGroundedBytesV4 := do
  let (coreSz, payloadBytes) ← (extractTrailerStrict exeBytes).mapError fun e =>
    { stage := .exe, code := "exe.cert.trailer", message := e.render }
  let payload ← CellsGroundedPayloadV4.decode payloadBytes
  let () ← requireB payload.isStdin
    { stage := .exe, code := "exe.cert.mode",
      message := "Mode 0x04 executable uses plain-argv convention; verify with verifyCellsExeBytesGroundedV4" }
  let () ← requireB (payload.isaTarget.allowsFeatures payload.requiredFeatures)
    { stage := .exe, code := "exe.cert.isa",
      message := "Mode 0x04 requiredFeatures exceeds declared isaTarget profile" }
  let claim ← requireSome
    { stage := .exe, code := "exe.cert.claim",
      message := "malformed CompileClaim bytes in Mode 0x04 .ix.cert" }
    (CompileClaim.ofClaimBytes payload.claimBytes)
  let () ← requireB (claim.checkWellFormed && decide (claim.policy = cellsGroundedPolicy) &&
      claim.roleTable.isSome)
    { stage := .exe, code := "exe.cert.claim",
      message := "CompileClaim failed well-formedness, plainRc policy, or roleTable check" }
  let v3View := payload.toV3View
  let envBytes ← resolveCellsEnvBytes v3View extEnv?
  let eqRaw ← resolveCellsEqBytes v3View extEq?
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
    isa := some payload.isaTarget
    requireIsa := some payload.isaTarget
  }
  let (cert, art) ← replayCellsBytesGrounded payload.isOpt cfg lib payload.certBytes ll
  let actualFeats := Xv.Select.IsaTarget.programFeatures art.backend.program
  let () ← requireB (actualFeats == payload.requiredFeatures &&
      (requiredIsaOf art.backend.program).within payload.isaTarget)
    { stage := .exe, code := "exe.cert.isa",
      message := "replayed program ISA tier or feature bitmask disagrees with Mode 0x04 .ix.cert" }
  let _ ← (CompileClaim.checkSeedClosure lib.input claim.target cert.base.table limits).mapError
    fun e => { stage := .exe, code := "exe.cert.kf4", message := e }
  let () ← requireB
    (Recheck.checkCanonicalRelevance cfg lib.input cert.base.table cert.base.relevance)
    { stage := .exe, code := "exe.cert.relevance", message := "canonical relevance check failed" }
  let () ← checkCellsGroundedAsserts lib.input.kernel.rd cert art ll
  let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
  let input ← art.exeInputBytes layout
  let ce ← (X86.Exe.Bytes.writeChecked input).mapError fun e =>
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
    { stage := .exe, code := "exe.cert.root",
      message := "stdin artifact root 0 does not take a single ByteArray parameter" }
    (Exe.rootByteArrayIds? art.src root0)
  let () ← requireB
    (root0.params == claim.abiArity && Ixon.Address.blake3Pure art.object == claim.elfHash)
    { stage := .exe, code := "exe.cert.claim",
      message := "replayed counted-cells stdin artifact disagrees with CompileClaim" }
  let sc ← decodeCellsShape payload.shapeBytes
  let () ← requireB (SrcShape.certOkT art.src sc)
    { stage := .cert, code := "shape.cert",
      message := "the shape certificate does not check" }
  let abi ← groundCellsStdin lib art cert root0 ids sc claim.target limits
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
  let () ← requireB (cellsExtraUserRootsOkB art.src sc lib.nUser)
    { stage := .cert, code := "shape.multiroot",
      message := "shape certificate does not cover every additional user root" }
  let () ← requireB (cellsNotLib0B art.fir art.slow)
    { stage := .cert, code := "natlib.root0",
      message := "user root 0 aliases a slow Nat library entry" }
  pure {
    claim
    abi
    layout
    rootNames := payload.rootNames
    isOpt := payload.isOpt
    isaTarget := payload.isaTarget
    requiredFeatures := payload.requiredFeatures
    cert
    art
    input
    ids
    shapeCert := sc
    coreSize := ce.checked.bytes.size
    payloadSize := payloadBytes.size
    objectSize := art.object.size
  }

/-- Bundled `NatLib` and claim-policy boolean gates checked by `verifyCellsExeBytesGroundedBytesV4`. -/
structure CellsGroundedBytesGatesV4 (vg : VerifiedCellsExeGroundedBytesV4)
    (lib : Recheck.NatLib.Prepared) : Prop where
  claimWf : vg.claim.checkWellFormed = true
  claimPolicy : vg.claim.policy = cellsGroundedPolicy
  claimRoleSome : vg.claim.roleTable.isSome = true
  isaAllowsFeats : vg.isaTarget.allowsFeatures vg.requiredFeatures = true
  actualFeatsEq : Xv.Select.IsaTarget.programFeatures vg.art.backend.program = vg.requiredFeatures
  requiredIsaWithin : (requiredIsaOf vg.art.backend.program).within vg.isaTarget = true
  shapeOkT : SrcShape.certOkT vg.art.src vg.shapeCert = true
  boolEnumOk : cellsBoolEnumOkB vg.art.src vg.shapeCert = true
  entriesArityOk : cellsEntriesDeclaredArityB vg.art.src lib.entries = true
  entriesShapeOk : cellsEntriesShapeOkB vg.art.src vg.shapeCert lib.entries = true
  entriesRootsOk : cellsEntriesRootsOkB vg.art.src lib.nUser lib.entries = true
  extraUserRootsOk : cellsExtraUserRootsOkB vg.art.src vg.shapeCert lib.nUser = true
  notLib0 : cellsNotLib0B vg.art.fir vg.art.slow = true

/-- Proof obligations established by an accepted `verifyCellsExeBytesGroundedBytesV4` run. -/
structure CellsGroundedBytesProofsV4 (exeBytes : ByteArray) (extEnv? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout)
    (vg : VerifiedCellsExeGroundedBytesV4)
    (coreSz : Nat) (payloadBytes : ByteArray) (payload : CellsGroundedPayloadV4)
    (envBytes eqRaw : ByteArray) (hints : Src.Hints) (inp0 : Recheck.Input)
    (lib : Recheck.NatLib.Prepared) (cfg : Recheck.Config)
    (ce : X86.Exe.Bytes.Certified vg.input) (root0 : Recheck.Root)
    (k' : Src.KernelFront.Kernel) : Prop where
  extract : X86.Exe.Cert.extractTrailer exeBytes = .ok (coreSz, payloadBytes)
  decodePayload : CellsGroundedPayloadV4.decode payloadBytes = .ok payload
  isStdinTrue : payload.isStdin = true
  claimDecode : CompileClaim.ofClaimBytes payload.claimBytes = some vg.claim
  resolveEnv : resolveCellsEnvBytes payload.toV3View extEnv? = .ok envBytes
  ingress : Recheck.ingressHints envBytes hints
    (CompileClaim.selectTargetRootsH { names := payload.rootNames } hints vg.claim.target)
    limits = .ok inp0
  envRoot : inp0.env.root = vg.claim.env
  roleTable : inp0.env.bindingAddress = vg.claim.roleTable
  prepare : Recheck.NatLib.prepare inp0 = .ok lib
  replay :
    (vg.isOpt = false ∧ ∃ c : CellsCert, vg.cert = .unopt c ∧
      decodeCells payload.certBytes = .ok c ∧ encodeCells c = payload.certBytes ∧
      runCellsBytes cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok vg.art) ∨
    (vg.isOpt = true ∧ ∃ c : CellsOptCert, vg.cert = .opt c ∧
      decodeCellsOpt payload.certBytes = .ok c ∧ encodeCellsOpt c = payload.certBytes ∧
      runOptCellsBytes cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok vg.art)
  seedClosure : ∃ cl : CompileClaim.ClosureAccepted lib.input vg.claim.target vg.cert.base.table limits,
    CompileClaim.checkSeedClosure lib.input vg.claim.target vg.cert.base.table limits = .ok cl
  canonRel :
    Recheck.checkCanonicalRelevance cfg lib.input vg.cert.base.table vg.cert.base.relevance = true
  defAssertsOk :
    checkCellsGroundedAsserts lib.input.kernel.rd vg.cert vg.art ll = .ok ()
  exeInputBytes : vg.art.exeInputBytes vg.layout = .ok vg.input
  writeChecked : X86.Exe.Bytes.writeChecked vg.input = .ok ce
  trailerOk : X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes = true
  rootHead : vg.art.roots.head? = some root0
  idsEq : Exe.rootByteArrayIds? vg.art.src root0 = some vg.ids
  groundStdinATB :
    IxCC.Correct.groundShapeCheckStdinATB lib.input.kernel k' vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) vg.ids
      vg.shapeCert (IxCC.Correct.arrayLtThmFor lib.input.program) vg.claim.target = .ok vg.abi
  groundNatTB :
    IxCC.Correct.groundNatEntriesTB lib.input.kernel k' vg.art.src vg.cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm)) (IxCC.Correct.arrayLtThmFor lib.input.program) = .ok ()
  groundNat : IxCC.Correct.groundNatEntries lib.input.kernel vg.art.src vg.cert.base.relevance
    (lib.entries.map fun e => (e.op, e.entry, e.thm)) = .ok ()
  gates : CellsGroundedBytesGatesV4 vg lib

/-- Unpack an accepted `verifyCellsExeBytesGroundedBytesV4` run into every verified witness,
including `isaTarget`, `requiredFeatures`, `extractTrailer`, replay, ELF, trailer, grounding,
trap-freedom, and shape evidence. -/
theorem verifyCellsExeBytesGroundedBytesV4_parts {exeBytes : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : ListLayout} {vg : VerifiedCellsExeGroundedBytesV4}
    (h : verifyCellsExeBytesGroundedBytesV4 exeBytes extEnv? extEq? limits ll = .ok vg) :
    ∃ coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k',
      CellsGroundedBytesProofsV4 exeBytes extEnv? limits ll vg
        coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k' := by
  unfold verifyCellsExeBytesGroundedBytesV4 at h
  obtain ⟨⟨coreSz, payloadBytes⟩, hextM, h⟩ := cellsGrounded_bind_ok h
  have hext := extractTrailerStrict_extractTrailer (cellsGrounded_mapError_ok hextM)
  obtain ⟨payload, hdec, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hstdinM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hstdin := requireB_ok hstdinM
  obtain ⟨u, hallowM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hallow := requireB_ok hallowM
  obtain ⟨claim, hclM, h⟩ := cellsGrounded_bind_ok h
  have hcl := requireSome_ok hclM
  obtain ⟨u, hwfM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hwfPol := requireB_ok hwfM
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwfPol
  obtain ⟨⟨hwf, hpol⟩, hroleSome⟩ := hwfPol
  obtain ⟨envBytes, hresEnv, h⟩ := cellsGrounded_bind_ok h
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
  obtain ⟨u, hfeatsM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hfeats := requireB_ok hfeatsM
  simp only [Bool.and_eq_true, beq_iff_eq] at hfeats
  obtain ⟨hfeatsEq, hwithin⟩ := hfeats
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
  obtain ⟨ids, hidsM, h⟩ := cellsGrounded_bind_ok h
  have hids := requireSome_ok hidsM
  obtain ⟨u, -, h⟩ := cellsGrounded_bind_ok h
  cases u
  obtain ⟨sc, -, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨u, hcertOkM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hcertOk := requireB_ok hcertOkM
  obtain ⟨abi, hgs, h⟩ := cellsGrounded_bind_ok h
  obtain ⟨k', hStdinATB, hNatTB, hgn⟩ := groundCellsStdin_parts hgs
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
  obtain ⟨u, hxrtEM, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hxrtE := requireB_ok hxrtEM
  obtain ⟨u, hnl0M, h⟩ := cellsGrounded_bind_ok h
  cases u
  have hnl0 := requireB_ok hnl0M
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst vg
  exact ⟨coreSz, payloadBytes, payload, envBytes, eqRaw, hints, inp0, lib,
    { Recheck.Config.forInput { names := payload.rootNames } lib.input with
      isa := some payload.isaTarget
      requireIsa := some payload.isaTarget },
    ce, root0, k',
    { extract := hext
      decodePayload := hdec
      isStdinTrue := hstdin
      claimDecode := hcl
      resolveEnv := hresEnv
      ingress := hing
      envRoot := henv
      roleTable := hrole
      prepare := hprep
      replay := replayCellsBytesGrounded_parts hrep
      seedClosure := ⟨cl, hclSeed⟩
      canonRel := hrel
      defAssertsOk := hda
      exeInputBytes := hinp
      writeChecked := hce
      trailerOk := hchk
      rootHead := hr0
      idsEq := hids
      groundStdinATB := hStdinATB
      groundNatTB := hNatTB
      groundNat := hgn
      gates := {
        claimWf := hwf
        claimPolicy := hpol
        claimRoleSome := hroleSome
        isaAllowsFeats := hallow
        actualFeatsEq := hfeatsEq
        requiredIsaWithin := hwithin
        shapeOkT := hcertOk
        boolEnumOk := hbool
        entriesArityOk := harE
        entriesShapeOk := hshE
        entriesRootsOk := hrE
        extraUserRootsOk := hxrtE
        notLib0 := hnl0
      } }⟩

/-! ## Section 8: Argument-Carrying FFI (`@[extern_certified]`) Grounded Verifiers

Sibling verifiers accepting an open `X86.ExternTable` without altering the pinned
zero-extern signatures of `verifyCellsExeBytesGrounded*` consumed by `IxCCCorrect`.

**SECURITY (`P0-1`):**
1. Rejects any unverified external `.ixffi` table fail-closed (`isCertifiedBuiltInTable`).
2. Strips ALL unauthenticated `declNames` and filters strictly via `ExternTable.groundedOnly`
   (64-byte `B2M16` `specConstAddr` content-address matching ONLY; unauthenticated `env.metadata`
   `extractAddrNames` is NEVER consulted on grounded Mode `0x03`/`0x04` routes!).
3. Delegates directly to the formally proved `verifyCellsExeBytesGrounded{,Bytes}{,V4}` whenever
   `externTable.groundedOnly.isEmpty` — and proves exact soundness refinement (`*_refines` and
   `*_parts`) for all four `*WithExterns` verifiers! -/

/-- Replay counted-cells certificate bytes with a grounded `specConstAddr`-only `X86.ExternTable`
(passes empty `addrNames := {}` so unauthenticated `env.metadata` is never consulted). -/
def replayCellsGroundedWithExterns (externTable : X86.ExternTable)
    (_addrNames : Std.HashMap Ixon.Address (List String))
    (isOpt : Bool) (cfg : Recheck.Config) (lib : Recheck.NatLib.Prepared)
    (certBytes : ByteArray) (ll : ListLayout) : Except Err (CellsGroundedCert × CellsArtifact) :=
  let groundedTable := externTable.groundedOnly
  if isOpt then do
    let optCert ← decodeCellsOpt certBytes
    let art ← runOptCellsWithExterns groundedTable {} cfg lib.input.program optCert
      lib.entries lib.nUser lib.diags ll
    pure (.opt optCert, art)
  else do
    let cert ← decodeCells certBytes
    let art ← runCellsWithExterns groundedTable {} cfg lib.input.program cert
      lib.entries lib.nUser lib.diags ll
    pure (.unopt cert, art)

/-- Replay counted-cells `--stdin` certificate bytes with a grounded `specConstAddr`-only
`X86.ExternTable` (passes empty `addrNames := {}`). -/
def replayCellsBytesGroundedWithExterns (externTable : X86.ExternTable)
    (_addrNames : Std.HashMap Ixon.Address (List String))
    (isOpt : Bool) (cfg : Recheck.Config) (lib : Recheck.NatLib.Prepared)
    (certBytes : ByteArray) (ll : ListLayout) : Except Err (CellsGroundedCert × CellsArtifact) :=
  let groundedTable := externTable.groundedOnly
  if isOpt then do
    let optCert ← decodeCellsOpt certBytes
    let art ← runOptCellsBytesWithExterns groundedTable {} cfg lib.input.program optCert
      lib.entries lib.nUser lib.diags ll
    pure (.opt optCert, art)
  else do
    let cert ← decodeCells certBytes
    let art ← runCellsBytesWithExterns groundedTable {} cfg lib.input.program cert
      lib.entries lib.nUser lib.diags ll
    pure (.unopt cert, art)

/-- Mode `0x03` plain-argv grounded verifier with open `@[extern_certified]` table.
Never consults unauthenticated `env.metadata`; only lowers `specConstAddr`-pinned certified
built-in entries and delegates directly to `verifyCellsExeBytesGrounded` when none apply. -/
def verifyCellsExeBytesGroundedWithExterns (externTable : X86.ExternTable)
    (_extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
    (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGrounded := do
  if externTable.isEmpty then
    verifyCellsExeBytesGrounded exeBytes extEnv? extEq? limits ll
  else
    let () ← requireB (X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable)
      { stage := .cert, code := "extern.ffi.unverified_stark",
        message := "grounded Mode 0x03 verification rejects unverified external .ixffi blobs \
          (standalone IxCC does not verify Pure-v7 STARK proofs); verify arbitrary external .ixffi \
          STARK proofs via IxCCArgument.AccFfi.verifyAccFfiProduction" }
    let groundedTable := externTable.groundedOnly
    if groundedTable.isEmpty then
      verifyCellsExeBytesGrounded exeBytes extEnv? extEq? limits ll
    else
      let (coreSz, payloadBytes) ← (extractTrailerStrict exeBytes).mapError fun e =>
        { stage := .exe, code := "exe.cert.trailer", message := e.render }
      let payload ← CellsGroundedPayload.decode payloadBytes
      let () ← requireB (!payload.isStdin)
        { stage := .exe, code := "exe.cert.mode",
          message := "Mode 0x03 executable uses --stdin convention; verify with verifyCellsExeBytesGroundedBytes" }
      let claim ← requireSome
        { stage := .exe, code := "exe.cert.claim",
          message := "malformed CompileClaim bytes in Mode 0x03 .ix.cert" }
        (CompileClaim.ofClaimBytes payload.claimBytes)
      let () ← requireB (claim.checkWellFormed && decide (claim.policy = cellsGroundedPolicy) &&
          claim.roleTable.isSome)
        { stage := .exe, code := "exe.cert.claim",
          message := "CompileClaim failed well-formedness, plainRc policy, or roleTable check" }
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
      let (cert, art) ← replayCellsGroundedWithExterns groundedTable {} payload.isOpt cfg lib
        payload.certBytes ll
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
      let abi ← groundCellsPlain lib art cert root0 sc isScalarShape claim.target limits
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
      let () ← requireB (cellsExtraUserRootsOkB art.src sc lib.nUser)
        { stage := .cert, code := "shape.multiroot",
          message := "shape certificate does not cover every additional user root" }
      let () ← requireB (cellsNotLib0B art.fir art.slow)
        { stage := .cert, code := "natlib.root0",
          message := "user root 0 aliases a slow Nat library entry" }
      pure {
        claim, abi, layout, rootNames := payload.rootNames, isOpt := payload.isOpt,
        isaV3 := payload.isaV3, cert, art, input, shapeCert := sc, isScalarShape,
        coreSize := ce.checked.bytes.size, payloadSize := payloadBytes.size,
        objectSize := art.object.size
      }

/-- Mode `0x03` `--stdin` grounded verifier with open `@[extern_certified]` table.
Never consults unauthenticated `env.metadata`; only lowers `specConstAddr`-pinned certified
built-in entries and delegates directly to `verifyCellsExeBytesGroundedBytes` when none apply. -/
def verifyCellsExeBytesGroundedBytesWithExterns (externTable : X86.ExternTable)
    (_extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
    (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGroundedBytes := do
  if externTable.isEmpty then
    verifyCellsExeBytesGroundedBytes exeBytes extEnv? extEq? limits ll
  else
    let () ← requireB (X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable)
      { stage := .cert, code := "extern.ffi.unverified_stark",
        message := "grounded Mode 0x03 verification rejects unverified external .ixffi blobs \
          (standalone IxCC does not verify Pure-v7 STARK proofs); verify arbitrary external .ixffi \
          STARK proofs via IxCCArgument.AccFfi.verifyAccFfiProduction" }
    let groundedTable := externTable.groundedOnly
    if groundedTable.isEmpty then
      verifyCellsExeBytesGroundedBytes exeBytes extEnv? extEq? limits ll
    else
      let (coreSz, payloadBytes) ← (extractTrailerStrict exeBytes).mapError fun e =>
        { stage := .exe, code := "exe.cert.trailer", message := e.render }
      let payload ← CellsGroundedPayload.decode payloadBytes
      let () ← requireB payload.isStdin
        { stage := .exe, code := "exe.cert.mode",
          message := "Mode 0x03 executable uses plain-argv convention; verify with verifyCellsExeBytesGrounded" }
      let claim ← requireSome
        { stage := .exe, code := "exe.cert.claim",
          message := "malformed CompileClaim bytes in Mode 0x03 .ix.cert" }
        (CompileClaim.ofClaimBytes payload.claimBytes)
      let () ← requireB (claim.checkWellFormed && decide (claim.policy = cellsGroundedPolicy) &&
          claim.roleTable.isSome)
        { stage := .exe, code := "exe.cert.claim",
          message := "CompileClaim failed well-formedness, plainRc policy, or roleTable check" }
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
      let (cert, art) ← replayCellsBytesGroundedWithExterns groundedTable {} payload.isOpt cfg lib
        payload.certBytes ll
      let _ ← (CompileClaim.checkSeedClosure lib.input claim.target cert.base.table limits).mapError
        fun e => { stage := .exe, code := "exe.cert.kf4", message := e }
      let () ← requireB
        (Recheck.checkCanonicalRelevance cfg lib.input cert.base.table cert.base.relevance)
        { stage := .exe, code := "exe.cert.relevance", message := "canonical relevance check failed" }
      let () ← checkCellsGroundedAsserts lib.input.kernel.rd cert art ll
      let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
      let input ← art.exeInputBytes layout
      let ce ← (X86.Exe.Bytes.writeChecked input).mapError fun e =>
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
        { stage := .exe, code := "exe.cert.root",
          message := "stdin artifact root 0 does not take a single ByteArray parameter" }
        (Exe.rootByteArrayIds? art.src root0)
      let () ← requireB
        (root0.params == claim.abiArity && Ixon.Address.blake3Pure art.object == claim.elfHash)
        { stage := .exe, code := "exe.cert.claim",
          message := "replayed counted-cells stdin artifact disagrees with CompileClaim" }
      let sc ← decodeCellsShape payload.shapeBytes
      let () ← requireB (SrcShape.certOkT art.src sc)
        { stage := .cert, code := "shape.cert",
          message := "the shape certificate does not check" }
      let abi ← groundCellsStdin lib art cert root0 ids sc claim.target limits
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
      let () ← requireB (cellsExtraUserRootsOkB art.src sc lib.nUser)
        { stage := .cert, code := "shape.multiroot",
          message := "shape certificate does not cover every additional user root" }
      let () ← requireB (cellsNotLib0B art.fir art.slow)
        { stage := .cert, code := "natlib.root0",
          message := "user root 0 aliases a slow Nat library entry" }
      pure {
        claim, abi, layout, rootNames := payload.rootNames, isOpt := payload.isOpt,
        isaV3 := payload.isaV3, cert, art, input, ids, shapeCert := sc,
        coreSize := ce.checked.bytes.size, payloadSize := payloadBytes.size,
        objectSize := art.object.size
      }

/-- Mode `0x04` plain-argv grounded verifier with open `@[extern_certified]` table.
Never consults unauthenticated `env.metadata`; only lowers `specConstAddr`-pinned certified
built-in entries and delegates directly to `verifyCellsExeBytesGroundedV4` when none apply. -/
def verifyCellsExeBytesGroundedV4WithExterns (externTable : X86.ExternTable)
    (_extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
    (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGroundedV4 := do
  if externTable.isEmpty then
    verifyCellsExeBytesGroundedV4 exeBytes extEnv? extEq? limits ll
  else
    let () ← requireB (X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable)
      { stage := .cert, code := "extern.ffi.unverified_stark",
        message := "grounded Mode 0x04 verification rejects unverified external .ixffi blobs \
          (standalone IxCC does not verify Pure-v7 STARK proofs); verify arbitrary external .ixffi \
          STARK proofs via IxCCArgument.AccFfi.verifyAccFfiProduction" }
    let groundedTable := externTable.groundedOnly
    if groundedTable.isEmpty then
      verifyCellsExeBytesGroundedV4 exeBytes extEnv? extEq? limits ll
    else
      let (coreSz, payloadBytes) ← (extractTrailerStrict exeBytes).mapError fun e =>
        { stage := .exe, code := "exe.cert.trailer", message := e.render }
      let payload ← CellsGroundedPayloadV4.decode payloadBytes
      let () ← requireB (!payload.isStdin)
        { stage := .exe, code := "exe.cert.mode",
          message := "Mode 0x04 executable uses --stdin convention; verify with verifyCellsExeBytesGroundedBytesV4" }
      let () ← requireB (payload.isaTarget.allowsFeatures payload.requiredFeatures)
        { stage := .exe, code := "exe.cert.isa",
          message := "Mode 0x04 requiredFeatures exceeds declared isaTarget profile" }
      let claim ← requireSome
        { stage := .exe, code := "exe.cert.claim",
          message := "malformed CompileClaim bytes in Mode 0x04 .ix.cert" }
        (CompileClaim.ofClaimBytes payload.claimBytes)
      let () ← requireB (claim.checkWellFormed && decide (claim.policy = cellsGroundedPolicy) &&
          claim.roleTable.isSome)
        { stage := .exe, code := "exe.cert.claim",
          message := "CompileClaim failed well-formedness, plainRc policy, or roleTable check" }
      let v3View := payload.toV3View
      let envBytes ← resolveCellsEnvBytes v3View extEnv?
      let eqRaw ← resolveCellsEqBytes v3View extEq?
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
        isa := some payload.isaTarget
        requireIsa := some payload.isaTarget
      }
      let (cert, art) ← replayCellsGroundedWithExterns groundedTable {} payload.isOpt cfg lib
        payload.certBytes ll
      let actualFeats := Xv.Select.IsaTarget.programFeatures art.backend.program
      let () ← requireB (actualFeats == payload.requiredFeatures &&
          (requiredIsaOf art.backend.program).within payload.isaTarget)
        { stage := .exe, code := "exe.cert.isa",
          message := "replayed program ISA tier or feature bitmask disagrees with Mode 0x04 .ix.cert" }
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
      let abi ← groundCellsPlain lib art cert root0 sc isScalarShape claim.target limits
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
      let () ← requireB (cellsExtraUserRootsOkB art.src sc lib.nUser)
        { stage := .cert, code := "shape.multiroot",
          message := "shape certificate does not cover every additional user root" }
      let () ← requireB (cellsNotLib0B art.fir art.slow)
        { stage := .cert, code := "natlib.root0",
          message := "user root 0 aliases a slow Nat library entry" }
      pure {
        claim, abi, layout, rootNames := payload.rootNames, isOpt := payload.isOpt,
        isaTarget := payload.isaTarget, requiredFeatures := payload.requiredFeatures,
        cert, art, input, shapeCert := sc, isScalarShape,
        coreSize := ce.checked.bytes.size, payloadSize := payloadBytes.size,
        objectSize := art.object.size
      }

/-- Mode `0x04` `--stdin` grounded verifier with open `@[extern_certified]` table.
Never consults unauthenticated `env.metadata`; only lowers `specConstAddr`-pinned certified
built-in entries and delegates directly to `verifyCellsExeBytesGroundedBytesV4` when none apply. -/
def verifyCellsExeBytesGroundedBytesV4WithExterns (externTable : X86.ExternTable)
    (_extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
    (exeBytes : ByteArray)
    (extEnv? : Option ByteArray := none)
    (extEq? : Option ByteArray := none)
    (limits : Ix.Kernel.Admission.Limits := Src.KernelFront.defaultLimits)
    (ll : ListLayout := {}) : Except Err VerifiedCellsExeGroundedBytesV4 := do
  if externTable.isEmpty then
    verifyCellsExeBytesGroundedBytesV4 exeBytes extEnv? extEq? limits ll
  else
    let () ← requireB (X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable)
      { stage := .cert, code := "extern.ffi.unverified_stark",
        message := "grounded Mode 0x04 verification rejects unverified external .ixffi blobs \
          (standalone IxCC does not verify Pure-v7 STARK proofs); verify arbitrary external .ixffi \
          STARK proofs via IxCCArgument.AccFfi.verifyAccFfiProduction" }
    let groundedTable := externTable.groundedOnly
    if groundedTable.isEmpty then
      verifyCellsExeBytesGroundedBytesV4 exeBytes extEnv? extEq? limits ll
    else
      let (coreSz, payloadBytes) ← (extractTrailerStrict exeBytes).mapError fun e =>
        { stage := .exe, code := "exe.cert.trailer", message := e.render }
      let payload ← CellsGroundedPayloadV4.decode payloadBytes
      let () ← requireB payload.isStdin
        { stage := .exe, code := "exe.cert.mode",
          message := "Mode 0x04 executable uses plain-argv convention; verify with verifyCellsExeBytesGroundedV4" }
      let () ← requireB (payload.isaTarget.allowsFeatures payload.requiredFeatures)
        { stage := .exe, code := "exe.cert.isa",
          message := "Mode 0x04 requiredFeatures exceeds declared isaTarget profile" }
      let claim ← requireSome
        { stage := .exe, code := "exe.cert.claim",
          message := "malformed CompileClaim bytes in Mode 0x04 .ix.cert" }
        (CompileClaim.ofClaimBytes payload.claimBytes)
      let () ← requireB (claim.checkWellFormed && decide (claim.policy = cellsGroundedPolicy) &&
          claim.roleTable.isSome)
        { stage := .exe, code := "exe.cert.claim",
          message := "CompileClaim failed well-formedness, plainRc policy, or roleTable check" }
      let v3View := payload.toV3View
      let envBytes ← resolveCellsEnvBytes v3View extEnv?
      let eqRaw ← resolveCellsEqBytes v3View extEq?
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
        isa := some payload.isaTarget
        requireIsa := some payload.isaTarget
      }
      let (cert, art) ← replayCellsBytesGroundedWithExterns groundedTable {} payload.isOpt cfg lib
        payload.certBytes ll
      let actualFeats := Xv.Select.IsaTarget.programFeatures art.backend.program
      let () ← requireB (actualFeats == payload.requiredFeatures &&
          (requiredIsaOf art.backend.program).within payload.isaTarget)
        { stage := .exe, code := "exe.cert.isa",
          message := "replayed program ISA tier or feature bitmask disagrees with Mode 0x04 .ix.cert" }
      let _ ← (CompileClaim.checkSeedClosure lib.input claim.target cert.base.table limits).mapError
        fun e => { stage := .exe, code := "exe.cert.kf4", message := e }
      let () ← requireB
        (Recheck.checkCanonicalRelevance cfg lib.input cert.base.table cert.base.relevance)
        { stage := .exe, code := "exe.cert.relevance", message := "canonical relevance check failed" }
      let () ← checkCellsGroundedAsserts lib.input.kernel.rd cert art ll
      let layout : X86.Exe.Layout := { stack := payload.stack, region := payload.region }
      let input ← art.exeInputBytes layout
      let ce ← (X86.Exe.Bytes.writeChecked input).mapError fun e =>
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
        { stage := .exe, code := "exe.cert.root",
          message := "stdin artifact root 0 does not take a single ByteArray parameter" }
        (Exe.rootByteArrayIds? art.src root0)
      let () ← requireB
        (root0.params == claim.abiArity && Ixon.Address.blake3Pure art.object == claim.elfHash)
        { stage := .exe, code := "exe.cert.claim",
          message := "replayed counted-cells stdin artifact disagrees with CompileClaim" }
      let sc ← decodeCellsShape payload.shapeBytes
      let () ← requireB (SrcShape.certOkT art.src sc)
        { stage := .cert, code := "shape.cert",
          message := "the shape certificate does not check" }
      let abi ← groundCellsStdin lib art cert root0 ids sc claim.target limits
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
      let () ← requireB (cellsExtraUserRootsOkB art.src sc lib.nUser)
        { stage := .cert, code := "shape.multiroot",
          message := "shape certificate does not cover every additional user root" }
      let () ← requireB (cellsNotLib0B art.fir art.slow)
        { stage := .cert, code := "natlib.root0",
          message := "user root 0 aliases a slow Nat library entry" }
      pure {
        claim, abi, layout, rootNames := payload.rootNames, isOpt := payload.isOpt,
        isaTarget := payload.isaTarget, requiredFeatures := payload.requiredFeatures,
        cert, art, input, ids, shapeCert := sc,
        coreSize := ce.checked.bytes.size, payloadSize := payloadBytes.size,
        objectSize := art.object.size
      }

/-! ### Soundness Refinement & `*_parts` Theorems for `verifyCellsExeBytesGrounded*WithExterns` (`P0-1`) -/

/-- Soundness refinement (`P0-1`): whenever `verifyCellsExeBytesGroundedWithExterns` accepts,
the pinned zero-extern `verifyCellsExeBytesGrounded` accepts the exact same witness `vg`
(inheriting all `IxCCCorrect.CellsGroundedSound` theorems unconditionally!). -/
theorem verifyCellsExeBytesGroundedWithExterns_refines
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : ListLayout}
    {vg : VerifiedCellsExeGrounded}
    (h : verifyCellsExeBytesGroundedWithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll = .ok vg) :
    verifyCellsExeBytesGrounded exeBytes extEnv? extEq? limits ll = .ok vg := by
  unfold verifyCellsExeBytesGroundedWithExterns at h
  cases hemp : externTable.isEmpty with
  | true =>
      simpa [hemp] using h
  | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, hreq, h⟩ := cellsGrounded_bind_ok h
      cases u
      have hbuilt : X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable = true :=
        requireB_ok hreq
      have hgEmpty : externTable.groundedOnly.isEmpty = true :=
        X86.IxMP.CertBlobs.isCertifiedBuiltInTable_groundedOnly_empty hbuilt
      simpa [hgEmpty] using h

/-- Full `CellsGroundedWitness` extraction for `verifyCellsExeBytesGroundedWithExterns`. -/
theorem verifyCellsExeBytesGroundedWithExterns_parts
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : ListLayout}
    {vg : VerifiedCellsExeGrounded}
    (h : verifyCellsExeBytesGroundedWithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll = .ok vg) :
    Nonempty (CellsGroundedWitness exeBytes extEnv? limits ll vg) :=
  verifyCellsExeBytesGrounded_parts (verifyCellsExeBytesGroundedWithExterns_refines h)

/-- Soundness refinement (`P0-1`): whenever `verifyCellsExeBytesGroundedBytesWithExterns` accepts,
`verifyCellsExeBytesGroundedBytes` accepts the exact same witness `vg`. -/
theorem verifyCellsExeBytesGroundedBytesWithExterns_refines
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : ListLayout}
    {vg : VerifiedCellsExeGroundedBytes}
    (h : verifyCellsExeBytesGroundedBytesWithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll = .ok vg) :
    verifyCellsExeBytesGroundedBytes exeBytes extEnv? extEq? limits ll = .ok vg := by
  unfold verifyCellsExeBytesGroundedBytesWithExterns at h
  cases hemp : externTable.isEmpty with
  | true =>
      simpa [hemp] using h
  | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, hreq, h⟩ := cellsGrounded_bind_ok h
      cases u
      have hbuilt : X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable = true :=
        requireB_ok hreq
      have hgEmpty : externTable.groundedOnly.isEmpty = true :=
        X86.IxMP.CertBlobs.isCertifiedBuiltInTable_groundedOnly_empty hbuilt
      simpa [hgEmpty] using h

/-- Full `CellsGroundedBytesProofs` extraction for `verifyCellsExeBytesGroundedBytesWithExterns`. -/
theorem verifyCellsExeBytesGroundedBytesWithExterns_parts
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : ListLayout}
    {vg : VerifiedCellsExeGroundedBytes}
    (h : verifyCellsExeBytesGroundedBytesWithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll = .ok vg) :
    ∃ coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k',
      CellsGroundedBytesProofs exeBytes extEnv? limits ll vg
        coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k' :=
  verifyCellsExeBytesGroundedBytes_parts (verifyCellsExeBytesGroundedBytesWithExterns_refines h)

/-- Soundness refinement (`P0-1`): whenever `verifyCellsExeBytesGroundedV4WithExterns` accepts,
`verifyCellsExeBytesGroundedV4` accepts the exact same witness `vg`. -/
theorem verifyCellsExeBytesGroundedV4WithExterns_refines
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : ListLayout}
    {vg : VerifiedCellsExeGroundedV4}
    (h : verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll = .ok vg) :
    verifyCellsExeBytesGroundedV4 exeBytes extEnv? extEq? limits ll = .ok vg := by
  unfold verifyCellsExeBytesGroundedV4WithExterns at h
  cases hemp : externTable.isEmpty with
  | true =>
      simpa [hemp] using h
  | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, hreq, h⟩ := cellsGrounded_bind_ok h
      cases u
      have hbuilt : X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable = true :=
        requireB_ok hreq
      have hgEmpty : externTable.groundedOnly.isEmpty = true :=
        X86.IxMP.CertBlobs.isCertifiedBuiltInTable_groundedOnly_empty hbuilt
      simpa [hgEmpty] using h

/-- Full `CellsGroundedWitnessV4` extraction for `verifyCellsExeBytesGroundedV4WithExterns`. -/
theorem verifyCellsExeBytesGroundedV4WithExterns_parts
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : ListLayout}
    {vg : VerifiedCellsExeGroundedV4}
    (h : verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll = .ok vg) :
    Nonempty (CellsGroundedWitnessV4 exeBytes extEnv? limits ll vg) :=
  verifyCellsExeBytesGroundedV4_parts (verifyCellsExeBytesGroundedV4WithExterns_refines h)

/-- Exact equivalence for Mode `0x03` on any certified built-in `ExternTable`. -/
theorem verifyCellsExeBytesGroundedWithExterns_eq_of_builtIn
    {externTable : X86.ExternTable}
    (hbuilt : X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable = true)
    (extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
    (exeBytes : ByteArray) (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout) :
    verifyCellsExeBytesGroundedWithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll =
    verifyCellsExeBytesGrounded exeBytes extEnv? extEq? limits ll := by
  unfold verifyCellsExeBytesGroundedWithExterns
  cases hemp : externTable.isEmpty with
  | true => simp
  | false =>
    have hgEmpty := X86.IxMP.CertBlobs.isCertifiedBuiltInTable_groundedOnly_empty hbuilt
    simp [hbuilt, hgEmpty, requireB, bind, Except.bind]

/-- Fail-closed rejection for Mode `0x03` on any non-empty unverified `ExternTable`. -/
theorem verifyCellsExeBytesGroundedWithExterns_err_of_unverified
    {externTable : X86.ExternTable}
    (hne : externTable.isEmpty = false)
    (hunv : X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable = false)
    (extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
    (exeBytes : ByteArray) (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout) :
    (verifyCellsExeBytesGroundedWithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll).isOk = false := by
  unfold verifyCellsExeBytesGroundedWithExterns
  simp [hne, hunv, requireB, bind, Except.bind, Except.isOk, Except.toBool]

/-- Exact equivalence for Mode `0x04` on any certified built-in `ExternTable`. -/
theorem verifyCellsExeBytesGroundedV4WithExterns_eq_of_builtIn
    {externTable : X86.ExternTable}
    (hbuilt : X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable = true)
    (extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
    (exeBytes : ByteArray) (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout) :
    verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll =
    verifyCellsExeBytesGroundedV4 exeBytes extEnv? extEq? limits ll := by
  unfold verifyCellsExeBytesGroundedV4WithExterns
  cases hemp : externTable.isEmpty with
  | true => simp
  | false =>
    have hgEmpty := X86.IxMP.CertBlobs.isCertifiedBuiltInTable_groundedOnly_empty hbuilt
    simp [hbuilt, hgEmpty, requireB, bind, Except.bind]

/-- Fail-closed rejection for Mode `0x04` on any non-empty unverified `ExternTable`. -/
theorem verifyCellsExeBytesGroundedV4WithExterns_err_of_unverified
    {externTable : X86.ExternTable}
    (hne : externTable.isEmpty = false)
    (hunv : X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable = false)
    (extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
    (exeBytes : ByteArray) (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : ListLayout) :
    (verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll).isOk = false := by
  unfold verifyCellsExeBytesGroundedV4WithExterns
  simp [hne, hunv, requireB, bind, Except.bind, Except.isOk, Except.toBool]

/-- Soundness refinement (`P0-1`): whenever `verifyCellsExeBytesGroundedBytesV4WithExterns` accepts,
`verifyCellsExeBytesGroundedBytesV4` accepts the exact same witness `vg`. -/
theorem verifyCellsExeBytesGroundedBytesV4WithExterns_refines
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : ListLayout}
    {vg : VerifiedCellsExeGroundedBytesV4}
    (h : verifyCellsExeBytesGroundedBytesV4WithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll = .ok vg) :
    verifyCellsExeBytesGroundedBytesV4 exeBytes extEnv? extEq? limits ll = .ok vg := by
  unfold verifyCellsExeBytesGroundedBytesV4WithExterns at h
  cases hemp : externTable.isEmpty with
  | true =>
      simpa [hemp] using h
  | false =>
      simp only [hemp, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨u, hreq, h⟩ := cellsGrounded_bind_ok h
      cases u
      have hbuilt : X86.IxMP.CertBlobs.isCertifiedBuiltInTable externTable = true :=
        requireB_ok hreq
      have hgEmpty : externTable.groundedOnly.isEmpty = true :=
        X86.IxMP.CertBlobs.isCertifiedBuiltInTable_groundedOnly_empty hbuilt
      simpa [hgEmpty] using h

/-- Full `CellsGroundedBytesProofsV4` extraction for `verifyCellsExeBytesGroundedBytesV4WithExterns`. -/
theorem verifyCellsExeBytesGroundedBytesV4WithExterns_parts
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exeBytes : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : ListLayout}
    {vg : VerifiedCellsExeGroundedBytesV4}
    (h : verifyCellsExeBytesGroundedBytesV4WithExterns externTable extractAddrNames
      exeBytes extEnv? extEq? limits ll = .ok vg) :
    ∃ coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k',
      CellsGroundedBytesProofsV4 exeBytes extEnv? limits ll vg
        coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k' :=
  verifyCellsExeBytesGroundedBytesV4_parts (verifyCellsExeBytesGroundedBytesV4WithExterns_refines h)

/-! ## Section 9: Mode-Byte Disjointness & Codec Smoke Guards

Moved to `IxCCTests.ProdGuards` (`tests-guards`). -/

end IxCC.Exe.Cert
