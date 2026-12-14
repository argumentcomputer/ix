import IxCC.Recheck
import IxCC.Recheck.Rc.Replay
import IxCC.Recheck.Rc.Produce
import IxCC.Lir.Opt.Producer
import IxCC.Lir.Opt.TraceCodec
import IxCC.Lir.Gc

/-!
# Certified `--opt` Replay Core and Certificate Container (`Recheck.OptReplay`)

Executable definitions, the certificate container (`"ixcc/opt-cert/4"` and
`"ixcc/rc-opt-cert/4"`, binary trace), certified replay entry points (`runOpt`,
`runOptWithContracts`, `runOptRc`), `DefAsserts` checkers, and untrusted
producers (`produceOpt`, `produceOptWith`, `produceOptRc`, `produceOptRcWith`)
for validated `Lir` SSA optimization.

Separated from the simulation and soundness proofs in `IxCC.Recheck.OptReplay`
so production binaries (`ixcc`, `Exe.Cert`, `CompileClaim`) do not import proof
modules. Every parser function here is total (structural or fuel-bounded, zero
`partial` / `unsafe` / `implemented_by`) to satisfy the `Audit.lean` runtime
closure check.
-/

set_option autoImplicit false

namespace IxCC.Recheck.OptReplay

/-! ## Certificates and Lir SSA optimization certificate validation -/

/-- Certified `--opt` replay certificate for the zero-RC / immortal route:
front-half and post-opt backend decisions (`base`) and the optimisation trace (`trace`) that
`Lir.Opt.replayTrace` checks against the lowered program. -/
structure OptReplayCert where
  base : Recheck.Cert
  trace : Lir.Opt.Trace
  deriving Inhabited

/-- Certified `--opt` replay certificate for the plain-RC route. -/
structure RcOptReplayCert where
  rc : RcReplay.Cert
  trace : Lir.Opt.Trace

/-- The optimisation stage of every `--opt` replay: check trace `t` on the lowered program `p` under
the copy gate `deny` (`optDeny`). -/
def optStage (deny : Lir.Opt.CopyDeny) (p : Lir.Program) (t : Lir.Opt.Trace) : Except Err Lir.Program :=
  (Lir.Opt.replayTrace deny p t).mapError fun message => { stage := .select, code := "lir.opt", message }

/-! ## Certificate container (`"ixcc/opt-cert/4"`, `"ixcc/rc-opt-cert/4"`)

A certificate is lines: the format tag, the backend certificate's JSON (`CertJson.cert`), for the
plain-RC route the ownership proposal's JSON, and the optimisation trace's binary encoding
(`Lir.Opt.TraceCodec`) as lower-case hex. The checker reads the trace only through
`TraceCodec.decode`. -/

/-- Format tag for certified zero-RC / immortal `--opt` certificates. -/
def optCertFormat : String := "ixcc/opt-cert/4"

/-- Format tag for certified plain-RC `--opt` certificates. -/
def rcOptCertFormat : String := "ixcc/rc-opt-cert/4"

/-- Certificate formats this replay no longer reads (the JSON trace envelopes); refused by name. -/
def retiredOptCertFormats : List String :=
  ["ixcc/opt-cert/1", "ixcc/rc-opt-cert/1", "ixcc/opt-cert/2", "ixcc/rc-opt-cert/2",
   "ixcc/opt-cert/3", "ixcc/rc-opt-cert/3"]

def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat) else Char.ofNat (87 + n.toNat)

def toHexN (bs : ByteArray) : Nat → Nat → String → String
  | 0, _, s => s
  | n + 1, i, s =>
    let b := bs[i]?.getD 0
    toHexN bs n (i + 1) ((s.push (hexDigit (b >>> 4))).push (hexDigit (b &&& 15)))

def toHex (bs : ByteArray) : String := toHexN bs bs.size 0 ""

def hexValue (c : UInt8) : Option UInt8 :=
  if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else if 97 ≤ c ∧ c ≤ 102 then some (c - 87) else none

def ofHexN (s : ByteArray) : Nat → Nat → ByteArray → Option ByteArray
  | 0, _, acc => some acc
  | n + 1, i, acc => do
    let hi ← hexValue (← s[i]?)
    let lo ← hexValue (← s[i + 1]?)
    ofHexN s n (i + 2) (acc.push ((hi <<< 4) ||| lo))

/-- Lower-case hex digits, two per byte; `none` on any other character or an odd length. -/
def ofHex (s : String) : Option ByteArray :=
  let u := s.toUTF8
  if u.size % 2 = 0 then ofHexN u (u.size / 2) 0 (ByteArray.emptyWithCapacity (u.size / 2))
  else none

/-- The refusal of a certificate whose first line `first` is not format `expected`, naming a
retired JSON format. -/
def formatError (what expected first : String) : String :=
  let named := if first.startsWith "[\"" then (first.splitOn "\"").getD 1 "" else first
  if retiredOptCertFormats.contains named then
    s!"{what}: certificate format {named} is retired; recompile to produce {expected}"
  else s!"{what}: unsupported format {(named.take 40).toString}"

/-- `Src.Hints.checkJsonText`'s token checks without its size limit. A backend certificate grows
with the program it certifies, so parsing need only be linear in the text. -/
def checkCertTokens (text : String) : Except String Unit :=
  let s := Src.Hints.scanJson text
  if s.maxDepth > Src.Hints.maxJsonDepth then
    .error s!"JSON nesting depth {s.maxDepth} exceeds maximum {Src.Hints.maxJsonDepth}"
  else if s.maxDigits > Src.Hints.maxJsonDigits then
    .error s!"JSON number token of {s.maxDigits} digits exceeds maximum {Src.Hints.maxJsonDigits}"
  else if s.expOrFrac then .error "scientific or fractional number"
  else .ok ()

def jsonOfText (text : String) : Except String Lean.Json := do
  checkCertTokens text
  Lean.Json.parse text

def traceOfHex (what hex : String) : Except String Lir.Opt.Trace :=
  match ofHex hex with
  | none => .error s!"{what}: trace is not lower-case hex"
  | some bs =>
    match Lir.Opt.TraceCodec.decode bs with
    | some t => .ok t
    | none => .error s!"{what}: malformed {Lir.Opt.TraceCodec.formatTag} trace"

/-- Whether `text` names an `"ixcc/opt-cert/…"` format, binary-trace or retired JSON. -/
def isOptCertText (text : String) : Bool :=
  let t := text.trimAscii.toString
  t.startsWith "ixcc/opt-cert/" || t.startsWith "[\"ixcc/opt-cert/"

/-- Whether `text` names an `"ixcc/rc-opt-cert/…"` format. -/
def isRcOptCertText (text : String) : Bool :=
  let t := text.trimAscii.toString
  t.startsWith "ixcc/rc-opt-cert/" || t.startsWith "[\"ixcc/rc-opt-cert/"

def OptReplayCert.toText (c : OptReplayCert) : String :=
  s!"{optCertFormat}\n{(CertJson.cert c.base).compress}\n{toHex (Lir.Opt.TraceCodec.encode c.trace)}"

def OptReplayCert.ofText (text : String) : Except String OptReplayCert :=
  match text.trimAscii.toString.splitOn "\n" with
  | [f, base, trace] =>
    if f == optCertFormat then do
      return { base := ← CertJson.cert? (← jsonOfText base), trace := ← traceOfHex "opt.cert" trace }
    else .error (formatError "opt.cert" optCertFormat f)
  | f :: _ => .error (formatError "opt.cert" optCertFormat f)
  | [] => .error "opt.cert: empty certificate"

def OptReplayCert.parse (text : String) : Except Err OptReplayCert :=
  (OptReplayCert.ofText text).mapError fun message =>
    { stage := .cert, code := "cert.parse", message }

def OptReplayCert.toFile (c : OptReplayCert) : String := c.toText ++ "\n"

def RcOptReplayCert.toText (c : RcOptReplayCert) : String :=
  s!"{rcOptCertFormat}\n{(CertJson.cert c.rc.base).compress}\n{c.rc.own.toJson.compress}\n\
    {toHex (Lir.Opt.TraceCodec.encode c.trace)}"

def RcOptReplayCert.ofText (text : String) : Except String RcOptReplayCert :=
  match text.trimAscii.toString.splitOn "\n" with
  | [f, base, own, trace] =>
    if f == rcOptCertFormat then do
      return { rc := { base := ← CertJson.cert? (← jsonOfText base),
                       own := ← Own.Plain.Certificate.Proposal.ofJson (← jsonOfText own) },
               trace := ← traceOfHex "rc.opt.cert" trace }
    else .error (formatError "rc.opt.cert" rcOptCertFormat f)
  | f :: _ => .error (formatError "rc.opt.cert" rcOptCertFormat f)
  | [] => .error "rc.opt.cert: empty certificate"

def RcOptReplayCert.parse (text : String) : Except Err RcOptReplayCert :=
  (RcOptReplayCert.ofText text).mapError fun message =>
    { stage := .cert, code := "cert.parse", message }

def RcOptReplayCert.toFile (c : RcOptReplayCert) : String := c.toText ++ "\n"


/-! ## Zero-RC / Immortal Certified `--opt` Replay -/

/-- Artifact produced by certified `--opt` replay (`runOpt`). -/
structure OptArtifact where
  front : Recheck.Front
  optLir : Lir.Program
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Recheck.Root

def OptArtifact.object (a : OptArtifact) : ByteArray := a.backend.object
def OptArtifact.bytes (a : OptArtifact) : List UInt8 := a.object.data.toList
abbrev OptArtifact.blocks (a : OptArtifact) : Nat := a.backend.stacked.program.blocks.size

/-- Project an `OptArtifact` to `Recheck.Artifact` for CLI reporting, `DefAsserts`,
and standalone executable building (`Exe.build` / `Exe.buildMachine`). -/
def OptArtifact.toRecheckArtifact (a : OptArtifact) : Recheck.Artifact :=
  { src := a.front.src
    checked := a.front.checked
    lam := a.front.lam
    anf := a.front.anf
    fir := a.front.fir
    own := a.front.own
    cfg := a.front.cfg
    lowered := { a.front.lowered with program := a.optLir }
    xv := a.xv
    xl := a.xl
    backend := a.backend
    roots := a.roots }

/-- Certified `--opt` provenance for zero-RC (lowering 1, pass policy 2, covered). -/
def optProvenance (cfg : Config) (f : Recheck.Front) : X86.ELF.Provenance :=
  cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 1 Recheck.optPassPolicy)

/-- Pull back an `Xv.Xl.Env` clobber table across a `Lir.Gc` compaction map,
preserving `allowRbp` and using the conservative SysV caller-saved fallback. -/
def remapXlEnv (gcMap : Array (Option Lir.FunId)) (env : Xv.Xl.Env) : Xv.Xl.Env :=
  { clobbers := Lir.Gc.remapEnv gcMap X86.SysV.callerSaved.toList env.clobbers
    allowRbp := env.allowRbp }

/-- Backend configuration for certified `--opt` replay. -/
def optBackendConfig (cfg : Config) (f : Recheck.Front) (c : Recheck.Cert) : Backend.Config :=
  { f.lowered.config (optProvenance cfg f) with
    layouts := some c.frames, order := some c.order, env := Recheck.replayEnv cfg c }

/-- Backend configuration for certified `--opt` replay after `Lir.Gc.compactExports`. -/
def optCompactBackendConfig (cfg : Config) (f : Recheck.Front) (c : Recheck.Cert)
    (gcMap : Array (Option Lir.FunId)) : Backend.Config :=
  let base := optBackendConfig cfg f c
  { base with
    reps := Lir.Gc.remapReps gcMap base.reps
    env := remapXlEnv gcMap base.env }

/-- The copy gate of the optimisation trace of a Lir program `p` lowered from Cfg program `C`: the
assertions of `cfg.copyGate` (`DefAsserts.lirCopyDeny`). Under it `optStage` refuses every
cross-function inlining step that would put an asserted function's code into a function whose
assertions do not subsume its own, and the producer (`Lir.Opt.runTraced`) emits none. -/
abbrev optDeny (cfg : Config) (C : Cfg.Program) (p : Lir.Program) : Lir.Opt.CopyDeny :=
  DefAsserts.lirCopyDeny cfg.copyGate C p.funcs.size

/-- **Certified `--opt` replay (zero-RC / immortal)**: replays `Recheck.runLir`,
checks the certificate's optimisation trace with `optStage` (`Lir.Opt.replayTrace`: proved site
transforms at the shipped sites and validated replacements under their shipped plans; no search),
compacts unreachable functions via `Lir.Gc.compactExports`, selects Xv, validates and applies the
post-opt allocation certificate, and emits the checked ELF64 object. -/
def runOpt (cfg : Config) (P : Src.Program) (cert : OptReplayCert) : Except Err OptArtifact := do
  let f ← Recheck.runLir cfg P cert.base
  let optLir ← optStage (optDeny cfg f.cfg f.lowered.program) f.lowered.program cert.trace
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let bcfg := optCompactBackendConfig cfg f cert.base gcMap
  let xv ← (Xv.Select.selectFor cfg.isa compactLir).mapError Err.ofSelect
  (Xv.Validate.program bcfg.env xv cert.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (optProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

/-- Run `runOpt` and verify contract-aware `Own.Plain` canonical acceptance
(mirroring `Recheck.runWithContracts` for the `.zeroRc` policy). -/
def runOptWithContracts (cfg : Config) (P : Src.Program) (cert : OptReplayCert)
    (params : Nat := Anf.maxParamTotal) : Except Err OptArtifact := do
  let a ← runOpt cfg P cert
  (Own.Plain.Certificate.checkParamTotal params a.front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  if a.toRecheckArtifact.checkContractOwn then
    pure a
  else
    throw { stage := .cert, code := "own.plain", message := "contract ownership domain check failed" }

/-- Enforce decoded Ixon v5 `Definition.asserts` on an optimized zero-RC / immortal
`OptArtifact` against both pre-`Lir.Opt` `art.front.lowered.program` and post-`Lir.Opt`
`art.optLir` (lifting post-GC `cert.base.frames` back to pre-GC indices via `gcMap`). -/
def checkOptWithReading (rd : Src.KernelFront.Reading) (art : OptArtifact)
    (cert : OptReplayCert) (witness? : Option DefAsserts.StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.front.src
  DefAsserts.checkMidNoUnsafeInline asserts art.front.src art.front.lam cert.base.mid
  let wFir := Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir
  let wOrigins := DefAsserts.writtenContractOrigins art.front.src
  let gcMap := (Lir.Gc.compactExports art.optLir).2
  let preGcFrames := Lir.Gc.unmapList gcMap default cert.base.frames
  let preCtx : DefAsserts.CheckCtx :=
    { cfg := art.front.cfg, lir := art.front.lowered.program,
      frames := preGcFrames, lam := some art.front.lam,
      writtenFir := some wFir, writtenOrigins := wOrigins }
  DefAsserts.check preCtx asserts none
  let postCtx : DefAsserts.CheckCtx :=
    { cfg := art.front.cfg, lir := art.optLir,
      frames := preGcFrames, lam := some art.front.lam,
      writtenFir := some wFir, writtenOrigins := wOrigins }
  DefAsserts.check postCtx asserts witness?

/-- **Verifier-side zero-RC written-contract guarantee for `OptReplay.checkOptWithReading`**:
any `ixcc/opt-cert/3` accepted by `checkOptWithReading` carries no enforced written
`@borrowed`/`@unique` contract in its contract-enriched FIR. -/
theorem checkOptWithReading_writtenHonoured_zeroRc {rd : Src.KernelFront.Reading}
    {art : OptArtifact} {cert : OptReplayCert} {witness? : Option DefAsserts.StackWitness}
    (h : checkOptWithReading rd art cert witness? = .ok ()) :
    Own.Plain.writtenHonoured
      (Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir)
      .leaf .leaf = true := by
  unfold checkOptWithReading at h
  simp only [bind, Except.bind] at h
  cases hm : DefAsserts.checkMidNoUnsafeInline (rd.assertsMap art.front.src)
      art.front.src art.front.lam cert.base.mid with
  | error e => simp [hm] at h
  | ok u =>
    cases u
    simp only [hm] at h
    cases hp : DefAsserts.check
        { cfg := art.front.cfg, lir := art.front.lowered.program,
          frames := Lir.Gc.unmapList (Lir.Gc.compactExports art.optLir).2 default cert.base.frames,
          lam := some art.front.lam,
          writtenFir := some (Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir),
          writtenOrigins := DefAsserts.writtenContractOrigins art.front.src }
        (rd.assertsMap art.front.src) none with
    | error e => simp [hp] at h
    | ok u2 =>
      cases u2
      exact DefAsserts.check_writtenHonoured_zeroRc hp rfl rfl

/-! ## Plain-RC Certified `--opt` Replay -/

/-- Artifact produced by plain-RC certified `--opt` replay (`runOptRc`). -/
structure RcOptArtifact where
  front : RcReplay.Front
  optLir : Lir.Program
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Recheck.Root

def RcOptArtifact.object (a : RcOptArtifact) : ByteArray := a.backend.object
def RcOptArtifact.bytes (a : RcOptArtifact) : List UInt8 := a.object.data.toList
abbrev RcOptArtifact.blocks (a : RcOptArtifact) : Nat := a.backend.stacked.program.blocks.size

/-- Project an `RcOptArtifact` to `Recheck.Artifact` for CLI reporting and executable building. -/
def RcOptArtifact.toRecheckArtifact (a : RcOptArtifact) : Recheck.Artifact :=
  { src := a.front.src
    checked := a.front.checked
    lam := a.front.lam
    anf := a.front.anf
    fir := a.front.fir
    own := Own.immortal a.front.fir
    cfg := a.front.cfg.base
    lowered := { a.front.lowered with program := a.optLir }
    xv := a.xv
    xl := a.xl
    backend := a.backend
    roots := a.roots }

/-- Plain-RC unified clobber environment applying `c.allowRbp` (`envUnified`: tight per-proc
`layout.arrEnv` on array-using programs, `layout.env` on array-free programs). -/
def rcOptEnv (cfg : Config) (f : RcReplay.Front) (c : Recheck.Cert) : Xv.Xl.Env :=
  { f.envUnified cfg.env with allowRbp := c.allowRbp }

/-- Certified `--opt` provenance for plain-RC (lowering 3, pass policy 2, covered). -/
def rcOptProvenance (cfg : Config) (f : RcReplay.Front) : X86.ELF.Provenance :=
  cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)

/-- Backend configuration for plain-RC certified `--opt` replay. -/
def rcOptBackendConfig (cfg : Config) (f : RcReplay.Front) (c : Recheck.Cert) : Backend.Config :=
  { f.lowered.config (rcOptProvenance cfg f) with
    layouts := some c.frames, order := some c.order, reps := f.reps, env := rcOptEnv cfg f c }

/-- Backend configuration for plain-RC certified `--opt` replay after `Lir.Gc.compactExports`. -/
def rcOptCompactBackendConfig (cfg : Config) (f : RcReplay.Front) (c : Recheck.Cert)
    (gcMap : Array (Option Lir.FunId)) : Backend.Config :=
  let base := rcOptBackendConfig cfg f c
  { base with
    reps := Lir.Gc.remapReps gcMap base.reps
    env := remapXlEnv gcMap base.env }

/-- **Certified `--opt` replay (plain-RC, unified 12/12 array semantics)**: replays
`RcReplay.runFrontUnified`, checks the certificate's optimisation trace with `optStage`, compacts
unreachable functions via `Lir.Gc.compactExports`, selects Xv, validates and applies
the post-opt allocation certificate under the remapped `rcOptEnv`, and emits the
checked ELF64 object. -/
def runOptRc (cfg : Config) (P : Src.Program) (cert : RcOptReplayCert) :
    Except Err RcOptArtifact := do
  let f ← RcReplay.runFrontUnified cfg P cert.rc
  let optLir ← optStage (optDeny cfg f.cfg.base f.lowered.program) f.lowered.program cert.trace
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let bcfg := rcOptCompactBackendConfig cfg f cert.rc.base gcMap
  let xv ← (Xv.Select.selectFor cfg.isa compactLir).mapError Err.ofSelect
  (Xv.Validate.program bcfg.env xv cert.rc.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.rc.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (rcOptProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

/-- Enforce decoded Ixon v5 `Definition.asserts` on an optimized plain-RC
`RcOptArtifact` against **both** pre-`Lir.Opt` `art.front.lowered.program`
(preserving pre-inlining `Cfg` call-graph reachability so an inlined helper
cannot erase a call edge) **and** post-`Lir.Opt` `art.optLir` (lifting post-GC
frame layouts back to pre-GC indices via `gcMap`), using `DefAsserts.ctxOfRcFront`
so array-using programs resolve exact `Cfg.Rc.ArrayNative` RC/allocation `FunId`s. -/
def checkRcOptWithReading (rd : Src.KernelFront.Reading) (art : RcOptArtifact)
    (cert : RcOptReplayCert) (witness? : Option DefAsserts.StackWitness := none) : Except Err Unit := do
  let asserts := rd.assertsMap art.front.src
  DefAsserts.checkMidNoUnsafeInline asserts art.front.src art.front.lam cert.rc.base.mid
  let gcMap := (Lir.Gc.compactExports art.optLir).2
  let preGcFrames := Lir.Gc.unmapList gcMap default cert.rc.base.frames
  let preCtx := DefAsserts.ctxOfRcFront art.front art.front.lowered.program preGcFrames
  DefAsserts.check preCtx asserts none
  let postCtx := DefAsserts.ctxOfRcFront art.front art.optLir preGcFrames
  DefAsserts.check postCtx asserts witness?

/-! ## Untrusted Producers (`produceOpt`, `produceOptWith`, `produceOptRc`, `produceOptRcWith`) -/

/-- What `produceOptWith` / `finishZeroRcOptCert` produced beside the certificate. -/
structure ProducedOpt where
  cert : OptReplayCert
  text : String
  alloc : List Xv.Alloc.Outcome
  wordHints : Array Src.Diag

/-- What `produceOptRcWith` produced beside the certificate. -/
structure ProducedOptRc where
  cert : RcOptReplayCert
  text : String
  front : RcReplay.ProducedFir
  alloc : List Xv.Alloc.Outcome

/-- Finish a zero-RC / immortal certified `--opt` certificate from an already-produced
`RcReplay.ProducedFir` (using `front.rawFir`, matching `RcReplay.finishZeroRcCert`),
refusing fail-closed (`assert.contract.written`) whenever `front` carries enforced written
`@borrowed`/`@unique` contracts. -/
def finishZeroRcOptCert (cfg : Config) (front : RcReplay.ProducedFir) :
    Except Err ProducedOpt := do
  RcReplay.verifyWrittenContractsForZeroRc front
  let C := Cfg.lower (Own.immortal front.rawFir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the immortal Rt.lower path" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let (optLir, optTrace) := Lir.Opt.runTraced lowered.program (optDeny cfg C lowered.program)
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let compactEnv := remapXlEnv gcMap cfg.env
  let compactReps := Lir.Gc.remapReps gcMap lowered.reps
  let (xv, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer compactEnv xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts compactReps compactEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let cert : OptReplayCert := { base := built, trace := optTrace }
  pure { cert, text := cert.toFile, alloc := r.outcomes, wordHints := front.wordHints }

/-- Untrusted producer for zero-RC / immortal certified `--opt` replay, returning
the certificate file text, outcomes, and word hints for the CLI. -/
def produceOptWith (cfg : Config) (inp : Recheck.Input) :
    Except Err ProducedOpt := do
  let cfg := cfg.forInput inp
  let ps ← Recheck.produceSource cfg inp
  let (lam, _) ← (Lam.erase ps.src ps.checked).mapError Err.ofErase
  let trace ← Recheck.produceAnf (Recheck.withAssertedNoInline inp.kernel.rd ps.src cfg.budgets) lam
  let (anf, _) ← Recheck.produceClosures ps.src trace
  let fir ← (Fir.lower anf).mapError Err.ofFir
  let C := Cfg.lower (Own.immortal fir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the immortal Rt.lower path" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let (optLir, optTrace) := Lir.Opt.runTraced lowered.program (optDeny cfg C lowered.program)
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let compactEnv := remapXlEnv gcMap cfg.env
  let compactReps := Lir.Gc.remapReps gcMap lowered.reps
  let (xv, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer compactEnv xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts compactReps compactEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert :=
    { table := Src.Table.TableCert.ofTable ps.table, relevance := ps.ann, mid := trace.cert,
      alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let cert : OptReplayCert := { base := built, trace := optTrace }
  pure { cert, text := cert.toFile, alloc := r.outcomes, wordHints := ps.wordHints }

/-- Untrusted producer for zero-RC / immortal certified `--opt` replay.
Runs the front end, lowers to `Lir`, runs the traced optimiser `Lir.Opt.runTraced`
(local SSA opt + all 6 structural passes), allocates registers under `cfg.env`
(using 14 GPRs when `cfg.env.allowRbp`), computes frame layouts and block order,
and returns the `OptReplayCert`. -/
def produceOpt (cfg : Config) (inp : Recheck.Input) :
    Except Err OptReplayCert :=
  (·.cert) <$> produceOptWith cfg inp

/-- Produce and replay a zero-RC certified `--opt` artifact. -/
def compileOpt (cfg : Config) (inp : Recheck.Input) :
    Except Err (OptReplayCert × OptArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produceOpt cfg inp
  let art ← runOpt cfg inp.program cert
  pure (cert, art)

private def finishPlainRcOptWith (cfg : Config) (front : RcReplay.ProducedFir)
    (own : Own.Plain.Program) (encoded? : Option Lean.Json) :
    Except Err ProducedOptRc := do
  let ownJson := encoded?.getD (Own.Plain.Certificate.encodeWith own.bodies own.borrows)
  let ownP ← RcReplay.ownProposal ownJson
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownP).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  (Own.Plain.writtenHonouredE front.enrichedFir admittedOwn.borrows admittedOwn.uniqs).mapError
    fun message => { stage := .cert, code := "assert.contract.written", message }
  let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  unless Cfg.Rc.checkScopedProgramAuto front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the plain-RC path" }
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } front.fir admittedOwn.bodies
      candidate admittedOwn.borrows admittedOwn.uniqs).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  let (optLir, optTrace) := Lir.Opt.runTraced lowered.runtime.program
    (optDeny cfg candidate.base lowered.runtime.program)
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let reps : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
    Lir.Gc.remapReps gcMap (⟨lowered.runtime, lowered.drop⟩ : Cfg.Rc.Public.Lowered).reps
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv0 : Xv.Xl.Env := { layout.arrEnv cfg.env with allowRbp := cfg.env.allowRbp }
  let rcEnv := remapXlEnv gcMap rcEnv0
  let (xv, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let cert : RcOptReplayCert := { rc := { base, own := ownP }, trace := optTrace }
  pure { cert, text := cert.toFile, front, alloc := allocated.outcomes }

/-- Finish a plain-RC certified `--opt` certificate from an already-produced `ProducedFir`
(unified 12/12 array-aware dispatch, sharing `RcReplay.withPlainRcProposal`). -/
def finishPlainRcOptCert (cfg : Config) (front : RcReplay.ProducedFir) :
    Except Err ProducedOptRc :=
  RcReplay.withPlainRcProposal front fun own ownJson =>
    finishPlainRcOptWith cfg front own (some ownJson)

/-- Untrusted producer for plain-RC certified `--opt` replay, returning the
certificate text, front-end witness, and allocation outcomes. -/
def produceOptRcWith (cfg : Config) (inp : Recheck.Input) :
    Except Err ProducedOptRc := do
  let cfg := cfg.forInput inp
  let front ← RcReplay.produceFir cfg inp (nativeArrays := true)
  finishPlainRcOptCert cfg front

/-- Produce and replay a plain-RC certified `--opt` certificate from `front`, checking
decoded `Definition.asserts` (used by `--rc auto --opt`), from `RcReplay.plainFront`. -/
def produceOptPlain (cfg : Config) (inp : Recheck.Input) (front : RcReplay.ProducedFir)
    : Except Err (ProducedOptRc × RcOptArtifact) := do
  let front ← RcReplay.plainFront cfg inp front
  let p ← finishPlainRcOptCert cfg front
  let a ← runOptRc cfg inp.program p.cert
  checkRcOptWithReading inp.kernel.rd a p.cert
  pure (p, a)

/-- Untrusted producer for plain-RC certified `--opt` replay. -/
def produceOptRc (cfg : Config) (inp : Recheck.Input) :
    Except Err RcOptReplayCert :=
  (·.cert) <$> produceOptRcWith cfg inp

/-- Produce and replay a plain-RC certified `--opt` artifact. -/
def compileOptRc (cfg : Config) (inp : Recheck.Input) :
    Except Err (RcOptReplayCert × RcOptArtifact) := do
  let cfg := cfg.forInput inp
  let cert ← produceOptRc cfg inp
  let art ← runOptRc cfg inp.program cert
  pure (cert, art)

/-! ## Codec self-checks -/

#guard
  let p : Lir.Program := {
    main := 0
    funcs := #[{
      name := "f", params := [0, 1], results := 1, conv := .sysvExport "cx_f"
      blocks := #[{
        params := [2]
        body := #[
          .assign 3 (.bin .add .w64 (.v 0) (.imm 42)),
          .assign 4 (.load .w64 .zero { base := some .ctx, index := some (1, .eight), disp := -16 }),
          .limb 5 6 (.mulWide64 (.v 3) (.v 4)),
          .store .w32 { base := some (.v 0), disp := 8 } (.v 5),
          .call [7] 0 [.v 6]
        ]
        term := .br .ult .w64 (.v 7) (.imm 10) { target := 0, args := [.v 7] } { target := 1 }
        cold := false
      }, {
        term := .ret [.v 2]
        cold := true
      }]
    }]
  }
  let plan : Lir.Opt.ProgPlan := {
    funcs := #[some {
      blocks := #[some {
        target := 0
        entryInv := {
          srcDef := [0, 1]
          tgtOf := [(0, .reg 0), (1, .bin .add .w64 (.reg 1) (.imm 1))]
          srcEq := [(2, .ctx)]
          facts := [{ cond := .ne, width := .w64, lhs := .reg 0, rhs := .imm 0, result := true }]
        }
        afterCalls := [{ srcDef := [7], tgtOf := [(7, .reg 7)] }]
      }, none]
      extra := [(1, {
        target := 2
        entryInv := {
          srcDef := [0]
          tgtOf := [(0, .reg 0)]
          facts := [{ cond := .ult, width := .w64, lhs := .reg 0, rhs := .imm 16, result := true }]
        }
      })]
    }]
  }
  let F := p.funcs[0]!
  let pt := Lir.Opt.FuncPatch.diff F { F with blocks := F.blocks.push { term := .ret [.v 0] } }
  let fp := plan.funcs[0]!.get!
  let trace : Lir.Opt.Trace :=
    [.inlineCall 0 1 2, .inlineTail 0 3, .versionOddFunc 0 [1, 2], .versionOddLoop 0 1 [0] [3],
     .ifConv 0 4 [{ runs := [.lit 0] }, { parent := some 0, runs := [.copy 0 1, .lit 2] }],
     .unroll 0 1 3, .stripMine 0 1 2 3 4 5, .mergeJump 0 1 2, .splitEdges 0,
     .sinkLoad 0 1 2 3 .w32 .zero { base := some (.v 0), disp := 8 } 4 #[true, false] (some (5, 6))
       #[false], .check 0 pt (Lir.Opt.PlanCode.literal fp)]
  let cert : OptReplayCert := { base := {}, trace }
  match OptReplayCert.ofText cert.toText with
  | .ok c => c.trace == trace
  | .error _ => false

#guard
  match OptReplayCert.ofText "[\"ixcc/opt-cert/1\",{},[],null]" with
  | .error e => (e.splitOn "retired").length == 2
  | .ok _ => false

#guard
  match OptReplayCert.ofText "[\"ixcc/opt-cert/3\",{},[]]" with
  | .error e => (e.splitOn "ixcc/opt-cert/3 is retired").length == 2
  | .ok _ => false

#guard
  match RcOptReplayCert.ofText "[\"ixcc/rc-opt-cert/3\",{},null,[]]" with
  | .error e => (e.splitOn "ixcc/rc-opt-cert/3 is retired").length == 2
  | .ok _ => false

#guard (ofHex (toHex ⟨#[0, 15, 16, 255]⟩)).map (·.data) == some #[0, 15, 16, 255]
#guard (ofHex "0F").isNone && (ofHex "abc").isNone && (ofHex "").map (·.size) == some 0

end IxCC.Recheck.OptReplay
