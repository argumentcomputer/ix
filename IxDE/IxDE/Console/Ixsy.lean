import Ix.Address
import Ix.Claim
import Ix.TagRegistry
import Ix.Version
import Ix.Cert.V7.WhirEnvelope
import IxDE.AgentM.Wire
import IxDE.PreIxon.Core
import IxDE.IxonData
import IxDE.Elab.PreIxonBridge
import IxDE.TraceCert.Kernel

/-!
# `IxDE.Console.Ixsy` — Direct `IxON v6` Object Viewer (Ontology Rule R1)

Implements the **IxDE 0.7 Gate G5** `Ixsy` direct `IxON v6` object viewer obeying
`Cybernet.ix` Ontology Rule **R1 (Value ≠ Rendering)**:
- Every rendered view carries an explicit `RenderContext`:
  `(printerVersion, envRoot, ixnsRoot, metadataDigest)` together with its canonical `64 B`
  `B2M16` `contextDigest`, ensuring surface text is never conflated with primary object identity.
- Prints closed `PreDecl` (`E9 1D`), `IxDE.IxonData` typed values, `ElabClaimV2` (`E8 0B`),
  `Ix.ClaimV1` (`E3`/`E4`/`E5`/`E8`), `HostAdmissionReceipt` (`F8 03`), `WhirEnvelopeHeader`
  (`F9 04`/`F9 05`), and arbitrary `TagRegistry`-framed wire objects — failing closed on
  `0xFF.*` dev versions, test-only `F9 11`, or deprecated migration-only tags!
- Pure, total, zero `partial`, zero `unsafe`, zero JSON, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Console.Ixsy

open Ix.TagRegistry
open Ix.Cert.V7
open IxDE.AgentM.Wire
open IxDE.PreIxon
open IxDE.IxonData
open IxDE.TraceCert
open _root_.Ix.Frontend.VerifyElabV2

/-! ## 1. Explicit Rule R1 `RenderContext` -/

/-- Explicit surface rendering context mandated by Ontology Rule R1 (`Value ≠ Rendering`). -/
structure RenderContext where
  printerVersion : String := "ixsy-0.7.0"
  envRoot        : Address
  ixnsRoot       : Address
  metadataDigest : Address
  deriving BEq, DecidableEq, Repr, Inhabited

namespace RenderContext

/-- Canonical `64 B` `B2M16` digest of this rendering context. -/
def digest (ctx : RenderContext) : Address :=
  let payload : List UInt8 :=
    "IXDE-IXSY-RENDER-CTX-V6:".toUTF8.data.toList ++
    IxDE.AgentM.Wire.encString ctx.printerVersion ++
    IxDE.AgentM.Wire.encAddr64 ctx.envRoot ++
    IxDE.AgentM.Wire.encAddr64 ctx.ixnsRoot ++
    IxDE.AgentM.Wire.encAddr64 ctx.metadataDigest
  Address.b2m16Pure (ByteArray.mk payload.toArray)

/-- Format the explicit Rule R1 context header included at the top of every `Ixsy` rendering. -/
def formatHeader (ctx : RenderContext) : String :=
  s!"-- ixsy renderContext:\n" ++
  s!"--   printerVersion := \"{ctx.printerVersion}\"\n" ++
  s!"--   envRoot        := #{hex128OfAddr ctx.envRoot}\n" ++
  s!"--   ixnsRoot       := #{hex128OfAddr ctx.ixnsRoot}\n" ++
  s!"--   metadataDigest := #{hex128OfAddr ctx.metadataDigest}\n" ++
  s!"--   contextDigest  := #{hex128OfAddr ctx.digest}\n"

end RenderContext

/-! ## 2. Closed `IxON v6` Objects Supported by `Ixsy` -/

/-- Closed `IxON v6` objects viewable directly by `Ixsy` (ZERO JSON). -/
inductive IxsyObject where
  | preDecl (decl : PreDecl)
  | ixonData (env : SchemaEnv) (ty : DataType) (val : DataVal)
  | elabClaim (claim : ElabClaimV2)
  | claimV1 (claim : _root_.Ix.ClaimV1.ClaimV1)
  | hostReceipt (receipt : HostAdmissionReceipt)
  | whirEnvelope (hdr : WhirEnvelopeHeader)
  | wireBytes (raw : ByteArray)

/-- Deterministic Rule R1 rendering output pairing surface text with its explicit context & address. -/
structure IxsyRendering where
  context       : RenderContext
  contextDigest : Address
  objectAddr    : Address
  tagLabel      : String
  text          : String
  deriving BEq, DecidableEq, Repr, Inhabited

/-! ## 3. Pure Total Surface Printers (Zero `partial`, Zero JSON) -/

private def ppPreDecl (d : PreDecl) : String :=
  printPreModule { imports := [], decls := [d] }

private def ppClaimV1 (c : _root_.Ix.ClaimV1.ClaimV1) : String × String :=
  match c with
  | .checkEnv ctx root assump? =>
    ("E5:checkEnvClaim",
     s!"claim checkEnv \{\n" ++
     s!"  spec           := #{hex128OfAddr ctx.spec},\n" ++
     s!"  binding        := #{hex128OfAddr ctx.binding},\n" ++
     s!"  root           := #{hex128OfAddr root},\n" ++
     s!"  bindingAssumed := {ctx.bindingAssumed},\n" ++
     s!"  extraAxioms    := {ctx.axioms.isSome},\n" ++
     s!"  assumptions    := {assump?.isSome}\n}")
  | .check ctx constAddr assump? =>
    ("E4:checkClaim",
     s!"claim check \{\n" ++
     s!"  spec        := #{hex128OfAddr ctx.spec},\n" ++
     s!"  binding     := #{hex128OfAddr ctx.binding},\n" ++
     s!"  constAddr   := #{hex128OfAddr constAddr},\n" ++
     s!"  assumptions := {assump?.isSome}\n}")
  | .eval ctx inp out assump? =>
    ("E3:evalClaim",
     s!"claim eval \{\n" ++
     s!"  spec        := #{hex128OfAddr ctx.spec},\n" ++
     s!"  input       := #{hex128OfAddr inp},\n" ++
     s!"  output      := #{hex128OfAddr out},\n" ++
     s!"  assumptions := {assump?.isSome}\n}")
  | .binding spec bind =>
    ("E8 02:bindingClaim",
     s!"claim binding \{\n  spec    := #{hex128OfAddr spec},\n  binding := #{hex128OfAddr bind}\n}")
  | .contains tree cAddr =>
    ("E7:containsClaim",
     s!"claim contains \{\n  tree      := #{hex128OfAddr tree},\n  constAddr := #{hex128OfAddr cAddr}\n}")
  | .catalog members =>
    ("E8 00:catalogClaim", s!"claim catalog \{ members := #{hex128OfAddr members} }")
  | .reveal comm _ _ =>
    ("E6:revealClaim", s!"claim reveal \{ comm := #{hex128OfAddr comm} }")
  | .compile _ =>
    ("E8 05:compileClaim", "claim compile { ... }")
  | .elab _ =>
    ("E8 0B:elabClaimV1", "claim elabV1 { ... }")

private def bankLabel : TagBank → String
  | .eRung1 => "0xE-rung1"
  | .e8     => "0xE8"
  | .e9     => "0xE9"
  | .ea     => "0xEA"
  | .fRung1 => "0xF-rung1"
  | .f8     => "0xF8"
  | .f9     => "0xF9"

/-- Render any closed `IxON v6` `IxsyObject` under explicit Rule R1 `RenderContext`.
    Fails closed on invalid `IxonData`, invalid `WhirEnvelopeHeader`, or raw wire bytes with
    dev (`0xFF.*`), test-only (`F9 11`), or unrecognized `TagRegistry` headers! -/
def renderIxsy (ctx : RenderContext) (obj : IxsyObject) : Except String IxsyRendering := do
  let hdr := ctx.formatHeader
  let ctxDig := ctx.digest
  match obj with
  | .preDecl decl =>
    let addr := hashPreDecl decl
    let body := s!"-- object: E9 1D preIxon #{hex128OfAddr addr}\n" ++ ppPreDecl decl
    return { context := ctx, contextDigest := ctxDig, objectAddr := addr,
             tagLabel := "E9 1D:preIxon", text := hdr ++ body }
  | .ixonData env ty val =>
    let compiled ← match compileData env ty val with
      | .ok c => pure c
      | .error e => throw s!"ixsy: invalid IxonData value: {e}"
    let printed := printDocument env ty val { includeSchemaHeader := true, omitDefaults := false }
    let body := s!"-- object: IxonData #{hex128OfAddr compiled.address}\n" ++ printed
    return { context := ctx, contextDigest := ctxDig, objectAddr := compiled.address,
             tagLabel := s!"IxonData:{ty.render}", text := hdr ++ body }
  | .elabClaim claim =>
    let dig := claim.commitV2
    let impStr := match claim.base.importsAddr with
      | some a => s!"some #{hex128OfAddr a}"
      | none   => "none"
    let witStr := match claim.proofWitness? with
      | some a => s!"some #{hex128OfAddr a}"
      | none   => "none"
    let body :=
      s!"-- object: E8 0B elabClaimV2 #{hex128OfAddr dig}\n" ++
      s!"claim elabV2 \{\n" ++
      s!"  moduleName    := \"{claim.moduleName}\",\n" ++
      s!"  seedPrelude   := {claim.base.seedPrelude},\n" ++
      s!"  sourceAddr    := #{hex128OfAddr claim.base.sourceAddr},\n" ++
      s!"  outputAddr    := #{hex128OfAddr claim.base.outputAddr},\n" ++
      s!"  importsAddr   := {impStr},\n" ++
      s!"  proofWitness  := {witStr}\n}"
    return { context := ctx, contextDigest := ctxDig, objectAddr := dig,
             tagLabel := "E8 0B:elabClaimV2", text := hdr ++ body }
  | .claimV1 claim =>
    let raw := _root_.Ix.ClaimV1.ser claim
    let addr := Address.b2m16Pure raw
    let (tagLabel, rendered) := ppClaimV1 claim
    let body := s!"-- object: {tagLabel} #{hex128OfAddr addr}\n" ++ rendered
    return { context := ctx, contextDigest := ctxDig, objectAddr := addr,
             tagLabel, text := hdr ++ body }
  | .hostReceipt r =>
    let addr := r.address
    let body :=
      s!"-- object: F8 03 hostAdmissionReceipt #{hex128OfAddr addr}\n" ++
      s!"receipt hostAdmission \{\n" ++
      s!"  hostSpecDigest    := #{hex128OfAddr r.hostSpecDigest},\n" ++
      s!"  bindingHash       := #{hex128OfAddr r.bindingHash},\n" ++
      s!"  contentRoot       := #{hex128OfAddr r.contentRoot},\n" ++
      s!"  eventsLogAddr     := #{hex128OfAddr r.eventsLogAddr},\n" ++
      s!"  planAddr          := #{hex128OfAddr r.planAddr},\n" ++
      s!"  grantAddr         := #{hex128OfAddr r.grantAddr},\n" ++
      s!"  eventCount        := {r.eventCount},\n" ++
      s!"  cloudCents        := {r.meterTotal.cloudCents},\n" ++
      s!"  whirClaimDigest64 := #{hex128OfAddr r.whirClaimDigest64}\n}"
    return { context := ctx, contextDigest := ctxDig, objectAddr := addr,
             tagLabel := "F8 03:hostAdmissionReceipt", text := hdr ++ body }
  | .whirEnvelope wh =>
    let hdrBytes ← match wh.encode true with
      | .ok bs => pure bs
      | .error e => throw s!"ixsy: invalid CertiWHIR envelope header: {repr e}"
    let addr := Address.b2m16Pure hdrBytes
    let tagLabel := if wh.zk then "F9 05:certiWhirV7_128Zk" else "F9 04:certiWhirV7_128"
    let body :=
      s!"-- object: {tagLabel} #{hex128OfAddr addr}\n" ++
      s!"envelope certiWhir \{\n" ++
      s!"  zk              := {wh.zk},\n" ++
      s!"  preset          := \"{wh.preset.name}\",\n" ++
      s!"  logN            := {wh.logN},\n" ++
      s!"  numCols         := {wh.numCols},\n" ++
      s!"  queryPowBits    := {wh.queryPowBits},\n" ++
      s!"  fixedOuterShape := {wh.fixedOuterShape},\n" ++
      s!"  saltBytes       := {wh.saltBytes},\n" ++
      s!"  innerVkDigest64 := #{wh.innerVkDigest64.toHex},\n" ++
      s!"  claimDigest64   := #{wh.claimDigest64.toHex}\n}"
    return { context := ctx, contextDigest := ctxDig, objectAddr := addr,
             tagLabel, text := hdr ++ body }
  | .wireBytes raw =>
    match Ix.TagRegistry.peekHeader raw (allowTestOnly := false) with
    | .error e => throw s!"ixsy: rejected wire object header: {repr e}"
    | .ok h =>
      let addr := Address.b2m16Pure raw
      let verStr := match h.version? with
        | some v => s!"{v.major}.{v.minor}"
        | none   => "unversioned"
      let secStr := match h.securityLevel? with
        | some sl => s!"{repr sl}"
        | none    => "n/a"
      let tagLabel := s!"{bankLabel h.tag.bank}:{repr h.tag}"
      let body :=
        s!"-- object: {tagLabel} #{hex128OfAddr addr}\n" ++
        s!"wireObject \{\n" ++
        s!"  tag           := \"{repr h.tag}\",\n" ++
        s!"  bank          := \"{bankLabel h.tag.bank}\",\n" ++
        s!"  version       := \"{verStr}\",\n" ++
        s!"  securityLevel := \"{secStr}\",\n" ++
        s!"  byteSize      := {raw.size},\n" ++
        s!"  payloadOffset := {h.payloadOffset}\n}"
      return { context := ctx, contextDigest := ctxDig, objectAddr := addr,
               tagLabel, text := hdr ++ body }

/-! ## 4. Machine-Checked Rule R1 Theorems (Standard Axioms Only) -/

/-- **Rule R1 Binding Theorem**: every successful `renderIxsy` preserves the exact
    `RenderContext` and its canonical `64 B` `B2M16` `contextDigest`. -/
theorem renderIxsy_binds_renderContext {ctx : RenderContext} {obj : IxsyObject}
    {out : IxsyRendering} (h : renderIxsy ctx obj = .ok out) :
    out.context = ctx ∧ out.contextDigest = ctx.digest := by
  cases obj with
  | preDecl _ | elabClaim _ | claimV1 _ | hostReceipt _ =>
    simp only [renderIxsy, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]; exact ⟨rfl, rfl⟩
  | ixonData env ty val =>
    unfold renderIxsy at h
    cases hc : compileData env ty val with
    | error e => simp [hc, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | ok c =>
      simp only [hc, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact ⟨rfl, rfl⟩
  | whirEnvelope wh =>
    unfold renderIxsy at h
    cases he : wh.encode true with
    | error e => simp [he, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
    | ok bs =>
      simp only [he, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact ⟨rfl, rfl⟩
  | wireBytes raw =>
    unfold renderIxsy at h
    cases hp : Ix.TagRegistry.peekHeader raw (allowTestOnly := false) with
    | error e => simp [hp, throw, throwThe, MonadExceptOf.throw] at h
    | ok hdr =>
      simp only [hp, pure, Except.pure, Except.ok.injEq] at h
      rw [← h]; exact ⟨rfl, rfl⟩

/-- `renderIxsy` fails closed on banned test-only `F9 11` (`legacyAkitaCat1`) wire bytes! -/
theorem renderIxsy_rejects_legacyAkita (ctx : RenderContext) :
    (renderIxsy ctx (.wireBytes (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]))).isOk = false := by
  unfold renderIxsy
  have hbad : (Ix.TagRegistry.peekHeader (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]) false).isOk = false := by
    decide
  cases hp : Ix.TagRegistry.peekHeader (ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]) false with
  | error e => rfl
  | ok _ => simp [hp, Except.isOk, Except.toBool] at hbad

end IxDE.Console.Ixsy
