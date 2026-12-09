import IxCC.Recheck.Bytes
import IxCC.Recheck.Rc.Produce
import IxCC.Recheck.OptReplayCore

/-! # Plain-RC and `--opt` Standard-Input (`--stdin`) Replay & Producers (`IxCC.Recheck.Rc.BytesReplay`)

Extends standard-input (`--stdin`, `X86.Exe.Bytes` shell) replay and untrusted certificate
production across all four certified replay paths:

1. **`RcReplay.runUnifiedBytes`** & **`RcReplay.runRawFullBytes`** (plain-RC `--stdin`):
   Reuses `X86.Exe.Bytes.layList` verbatim (zero shell reproof) by appending one tiny SysV
   entry wrapper (`wrapBytesProgram`) at `entryFn := f.lowered.program.funcs.size` (demoting
   root 0's `.sysvExport` to `.internal` so export symbols stay unique) with
   `reps entryFn = some [.word]`:
   * **Array-using (`f.fir.hasArrPrim = true`)**: `bytesArrEntry` calls the already-verified
     `Rt.Rc.Array.wrapOfList` (`arrOpWrapperId layout 10`) to materialize a fresh dynamic
     `.boxed` `ArrCell` (`refs = 1`, or `1` when empty) from `layList`'s `List UInt8`, then
     calls root 0 on that boxed array.
   * **Array-free (`f.fir.hasArrPrim = false`)**: `bytesListEntry` re-stamps each `List.cons`
     cell's 64-bit header word in-place from `Rt.immortalHeader 2 1` to
     `Rt.Rc.dynamicHeader 2 3 1 1` (`scan = 2, cls = 3, tag = 1, refs = 1`), then calls root 0
     on the live dynamic `List UInt8`.
2. **`OptReplay.runOptBytes`** & **`OptReplay.runOptWithContractsBytes`** (immortal/zero-RC
   `--opt --stdin`): `OptReplay.runOpt` with `f.lowered.repsBytes`.
3. **`OptReplay.runOptRcBytes`** & **`OptReplay.runOptRcRawBytes`** (plain-RC `--opt --stdin`):
   runs `Lir.Opt.run` + `checkOptCert` on `wrapBytesProgram f`, preserving `entryFn` and its
   exact Lir semantics through `checkOptCert_run_sim_at`.
4. **Algebraic-to-JSON bridges** (`runRawFullBytes_to_runUnifiedBytes`,
   `runOptRcRawBytes_to_runOptRcBytes`) and untrusted producers for CLI `--stdin --rc on` /
   `--stdin --opt`.

Production module: imports no proof modules beyond `RawReplay`/`RawOptReplay`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Rt.Rc.Array (ListLayout)

/-! ## Entry wrappers bridging `X86.Exe.Bytes.layList` to plain-RC roots -/

/-- Plain-RC array-using (`hasArrPrim = true`) `--stdin` entry wrapper: converts the
`List UInt8` laid out by `X86.Exe.Bytes.layList` into a fresh dynamic `.boxed` array via
`Rt.Rc.Array.wrapOfList` (`wrapOfListFn`), then invokes `rootFn`. -/
def bytesArrEntry (sym : String) (wrapOfListFn rootFn : Lir.FunId) : Lir.Func where
  name := sym
  params := [0]
  results := 1
  conv := .sysvExport sym
  blocks := #[{
    body := #[.call [1] wrapOfListFn [.v 0]]
    term := .tail rootFn [.v 1]
  }]

/-- Plain-RC array-free (`hasArrPrim = false`) `--stdin` entry wrapper: walks the `List.cons`
chain laid out by `X86.Exe.Bytes.layList`, re-stamping each cell's 64-bit header in-place from
`Rt.immortalHeader 2 1` to `Rt.Rc.dynamicHeader 2 3 1 1` (`scan = 2, cls = 3, tag = 1, refs = 1`),
then tail-calls `rootFn`. Zero allocation, zero critical edges. -/
def bytesListEntry (sym : String) (rootFn : Lir.FunId) : Lir.Func where
  name := sym
  params := [0]
  results := 1
  conv := .sysvExport sym
  blocks := #[
    { term := .jump { target := 1, args := [.v 0] } },
    { params := [1]
      term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } },
    { body := #[
        .store .w64 { base := some (.v 1), disp := 0 } (.imm (Rt.Rc.dynamicHeader 2 3 1 1)),
        .assign 2 (.load .w64 .zero { base := some (.v 1), disp := 16 })
      ]
      term := .jump { target := 1, args := [.v 2] } },
    { term := .tail rootFn [.v 0] }]

/-- Wrap `f.lowered.program` for `--stdin`: demotes root 0's `.sysvExport` to `.internal` and
appends the appropriate `bytesArrEntry` / `bytesListEntry` wrapper at `entryFn = funcs.size`,
verifying `Lir.Program.check`. Pure `Option` (zero `String`) so both JSON and algebraic replays
share the exact same definition. -/
def wrapBytesProgram (f : Front) : Option (Lir.Program × Lir.FunId) :=
  match f.lowered.roots[0]? with
  | none => none
  | some (rootFn, sym) =>
    if rootFn == f.lowered.init || rootFn == f.drop then none
    else
      match f.lowered.program.funcs[rootFn]? with
      | none => none
      | some rf =>
        if rf.params.length == 1 && rf.results == 1 then
          let entryFn := f.lowered.program.funcs.size
          let entryFunc :=
            if f.fir.hasArrPrim then
              bytesArrEntry sym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
            else
              bytesListEntry sym rootFn
          let funcs' := (f.lowered.program.funcs.set! rootFn { rf with conv := .internal }).push entryFunc
          let prog' : Lir.Program := { f.lowered.program with main := entryFn, funcs := funcs' }
          match prog'.check with
          | .ok () => some (prog', entryFn)
          | .error _ => none
        else none

/-- Export argument representations for a wrapped plain-RC `--stdin` program: `entryFn` takes
one raw word (`ArgRep.word`), while `cx_init`, `cx_drop`, and any other roots keep `f.reps`. -/
def Front.repsBytes (f : Front) (entryFn : Lir.FunId) : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
  fun fn => if fn == entryFn then some [.word] else f.reps fn

/-- Plain-RC `--stdin` unified replay (`runUnified` with `wrapBytesProgram` + `repsBytes`). -/
def runUnifiedBytes (cfg : Config) (P : Src.Program) (c : Cert)
    (ll : ListLayout := {}) : Except Err Artifact := do
  let f ← runFrontUnified cfg P c ll
  let some (prog', entryFn) := wrapBytesProgram f |
    throw { stage := .rt, code := "rc.stdin",
            message := "plain-RC stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg := { cfg with provenance := some provenance }
  let rcEnv := f.envUnified (Recheck.replayEnv cfg c.base)
  let xv ← (Xv.Select.select prog').mapError Err.ofSelect
  (Xv.Validate.program rcEnv xv c.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.base.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  let backendCfg :=
    { Recheck.backendConfig cfg f.lowered root c.base with
      reps := f.repsBytes entryFn, env := rcEnv }
  let (stacked, program, exports) ← (Backend.lay xl backendCfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports provenance).mapError Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  return { front := f, backend, roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows }

/-- Project a plain-RC `--stdin` `Artifact` to `Recheck.Artifact` (selecting/applying on the
wrapped `prog'`). -/
def Artifact.toRecheckArtifactBytes (c : Cert) (a : Artifact) : Except Err Recheck.Artifact := do
  let some (prog', _) := wrapBytesProgram a.front |
    throw { stage := .rt, code := "rc.stdin",
            message := "plain-RC stdin entry wrapper declined" }
  let xv ← (Xv.Select.select prog').mapError Err.ofSelect
  let xl ← (Xv.Alloc.applyProgram xv c.base.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  return {
    src := a.front.src
    checked := a.front.checked
    lam := a.front.lam
    anf := a.front.anf
    fir := a.front.fir
    own := Own.immortal a.front.fir
    cfg := a.front.cfg.base
    lowered := { a.front.lowered with program := prog' }
    xv
    xl
    backend := a.backend
    roots := a.roots }

/-! ## Untrusted plain-RC `--stdin` producers -/

private def finishPlainRcBytesWith (cfg : Config) (front : ProducedFir) (own : Own.Plain.Program)
    (encoded? : Option Lean.Json := none) (ll : ListLayout := {}) : Except Err Produced := do
  let ownJson := encoded?.getD (Own.Plain.Certificate.encodeWith own.bodies own.borrows)
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownJson).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := if front.fir.hasArrPrim then candidate₀ else Cfg.Rc.Raw.withLayout front.fir candidate₀
  unless Cfg.Rc.checkScopedProgramAuto front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the plain-RC path" }
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } front.fir admittedOwn.bodies
      candidate admittedOwn.borrows admittedOwn.uniqs ll).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  let f : Front := {
    src := front.src, checked := front.checked, lam := front.lam, anf := front.anf,
    fir := front.fir, own := admittedOwn, cfg := candidate,
    lowered := lowered.runtime, drop := lowered.drop }
  let some (prog', entryFn) := wrapBytesProgram f |
    throw { stage := .rt, code := "rc.stdin",
            message := "plain-RC stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
  let rcEnv := f.envUnified cfg.env
  let (xv, _) ← (Xv.Select.run prog').mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames (f.repsBytes entryFn) rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← Cert.readBack { base, own := ownJson }
  pure { cert, text, read, front, own, alloc := allocated.outcomes }

/-- Finish a plain-RC (`ixcc/rc-cert/2`) certificate for `--stdin` from `front` (unified
array-using / array-free dispatch). -/
def finishPlainRcCertBytes (cfg : Config) (front : ProducedFir)
    (ll : ListLayout := {}) : Except Err Produced := do
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  unless Own.Plain.programDomain front.fir && Own.Plain.checkBoolPins front.fir do
    throw { stage := .cert, code := "own.plain",
            message := "own.cert.check: ownership proposal or source domain refused" }
  let enriched := Own.Plain.enrichFirContracts front.src front.fir
  if front.fir.hasArrPrim then
    let (arrBodies, arrBorrows, arrUniqs) := Own.Plain.Live.liveMapArr front.fir
    let fullOwn : Own.Plain.Program :=
      { source := enriched, bodies := arrBodies, borrows := arrBorrows, uniqs := arrUniqs }
    let fullJson := Own.Plain.Certificate.encodeFull front.fir arrBodies arrBorrows arrUniqs
    match finishPlainRcBytesWith cfg front fullOwn (some fullJson) ll with
    | .ok p => pure p
    | .error _ =>
      let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArr front.fir
      let borrowOwn : Own.Plain.Program := { source := enriched, bodies := bBodies, borrows := bBorrows }
      let borrowJson := Own.Plain.Certificate.encodeWith bBodies bBorrows
      match finishPlainRcBytesWith cfg front borrowOwn (some borrowJson) ll with
      | .ok p => pure p
      | .error _ =>
        let bodies := ArrLive.placeArrMap front.fir
        let arrOwn : Own.Plain.Program := { source := enriched, bodies }
        finishPlainRcBytesWith cfg front arrOwn (some (Own.Plain.Certificate.encode bodies)) ll
  else
    let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapFull front.fir
    let fbipOwn : Own.Plain.Program :=
      { source := enriched, bodies := fbipBodies, borrows := fbipBorrows, uniqs := fbipUniqs }
    let fbipAttempt : Except Err Produced := do
      (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) fbipOwn.bodies).mapError fun message =>
        { stage := .cert, code := "own.plain", message }
      let ownJson := Own.Plain.Certificate.encodeFull front.fir fbipOwn.bodies fbipOwn.borrows fbipOwn.uniqs
      unless ownJsonFitsLimits ownJson do
        throw { stage := .cert, code := "cert.parse",
                message := "FBIP ownership exceeds certificate text/depth limits" }
      finishPlainRcBytesWith cfg front fbipOwn (some ownJson) ll
    match fbipAttempt with
    | .ok p => pure p
    | .error _ =>
      let (borrowBodies, borrows) := Own.Plain.Live.liveMapWith front.fir
      let borrowOwn : Own.Plain.Program := { source := enriched, bodies := borrowBodies, borrows }
      let borrowAttempt : Except Err Produced := do
        (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) borrowOwn.bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encodeWith borrowOwn.bodies borrowOwn.borrows
        unless ownJsonFitsLimits ownJson do
          throw { stage := .cert, code := "cert.parse",
                  message := "borrowed liveness ownership exceeds certificate text/depth limits" }
        finishPlainRcBytesWith cfg front borrowOwn (some ownJson) ll
      match borrowAttempt with
      | .ok p => pure p
      | .error _ =>
        let liveOwn : Own.Plain.Program :=
          { source := enriched, bodies := Own.Plain.Live.liveMap front.fir }
        let liveAttempt : Except Err Produced := do
          (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) liveOwn.bodies).mapError fun message =>
            { stage := .cert, code := "own.plain", message }
          let ownJson := Own.Plain.Certificate.encode liveOwn.bodies
          unless ownJsonFitsLimits ownJson do
            throw { stage := .cert, code := "cert.parse",
                    message := "liveness ownership exceeds certificate text/depth limits" }
          finishPlainRcBytesWith cfg front liveOwn (some ownJson) ll
        match liveAttempt with
        | .ok p => pure p
        | .error _ =>
          let canonicalOwn : Own.Plain.Program :=
            { source := enriched
              bodies := enriched.funs.map fun fd => Own.Plain.lowerCode (fd.params.map (·.1)) [] fd.body }
          (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) canonicalOwn.bodies).mapError fun message =>
            { stage := .cert, code := "own.plain", message }
          let ownJson := Own.Plain.Certificate.encode canonicalOwn.bodies
          unless ownJsonFitsLimits ownJson do
            throw { stage := .cert, code := "cert.parse",
                    message := "canonical ownership exceeds certificate text/depth limits" }
          finishPlainRcBytesWith cfg front canonicalOwn (some ownJson) ll

/-- Single-pass plain-RC `--stdin` producer. -/
def produceWithBytes (cfg : Config) (input : Recheck.Input) : Except Err Produced := do
  let cfg := cfg.forInput input
  let front ← produceFir cfg input
  finishPlainRcCertBytes cfg front

end IxCC.Recheck.RcReplay

namespace IxCC.Recheck.OptReplay

open IxCC.Recheck.RcReplay (wrapBytesProgram)

/-! ## Certified `--opt --stdin` replay (immortal / zero-RC) -/

/-- Backend configuration for zero-RC / immortal certified `--opt --stdin` replay. -/
def optBackendConfigBytes (cfg : Config) (f : Recheck.Front) (c : Recheck.Cert) : Backend.Config :=
  { optBackendConfig cfg f c with reps := f.lowered.repsBytes }

/-- Certified `--opt` replay for standard-input executables (zero-RC / immortal): identical to
`OptReplay.runOpt` except root 0's SysV export wrapper takes its `ByteArray` list word untagged
(`f.lowered.repsBytes`). -/
def runOptBytes (cfg : Config) (P : Src.Program) (cert : OptReplayCert) : Except Err OptArtifact := do
  let f ← Recheck.runLir cfg P cert.base
  let structLir := Lir.Opt.run f.lowered.program
  let optLir ← checkOptCert structLir cert.optLir cert.optPlan
  let xv ← (Xv.Select.select optLir).mapError Err.ofSelect
  (Xv.Validate.program (Recheck.replayEnv cfg cert.base) xv cert.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv cert.base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let bcfg := optBackendConfigBytes cfg f cert.base
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (optProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

/-- `runOptBytes` with contract-aware `Own.Plain` canonical acceptance (`.zeroRc` policy). -/
def runOptWithContractsBytes (cfg : Config) (P : Src.Program) (cert : OptReplayCert)
    (params : Nat := Anf.maxParamTotal) : Except Err OptArtifact := do
  let a ← runOptBytes cfg P cert
  (Own.Plain.Certificate.checkParamTotal params a.front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  if a.toRecheckArtifact.checkContractOwn then
    pure a
  else
    throw { stage := .cert, code := "own.plain", message := "contract ownership domain check failed" }

/-! ## Certified `--opt --stdin` replay (plain-RC, JSON and algebraic) -/

/-- Backend configuration for plain-RC certified `--opt --stdin` replay. -/
def rcOptBackendConfigBytes (cfg : Config) (f : RcReplay.Front) (entryFn : Lir.FunId)
    (c : Recheck.Cert) : Backend.Config :=
  { rcOptBackendConfig cfg f c with reps := f.repsBytes entryFn }

/-- Back half of plain-RC `--opt --stdin` replay from a checked `RcReplay.Front`. -/
def runOptRcBytesFrom (cfg : Config) (f : RcReplay.Front) (base : Recheck.Cert)
    (lir : Lir.Program) (plan : Option Lir.Opt.ProgPlan) : Except Err RcOptArtifact := do
  let some (prog', entryFn) := wrapBytesProgram f |
    throw { stage := .rt, code := "rc.stdin",
            message := "plain-RC stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
  let structLir := Lir.Opt.run prog'
  let optLir ← checkOptCert structLir lir plan
  let rcEnv := rcOptEnv cfg f base
  let xv ← (Xv.Select.select optLir).mapError Err.ofSelect
  (Xv.Validate.program rcEnv xv base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv base.alloc).mapError fun msg =>
    { stage := .alloc, code := "alloc.apply", message := msg }
  let bcfg := rcOptBackendConfigBytes cfg f entryFn base
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ← (Backend.finish xl.main stacked program exports (rcOptProvenance cfg f)).mapError
    Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.roots))
  let roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered rows
  pure { front := f, optLir, xv, xl, backend, roots }

/-- **Certified `--opt --stdin` replay (plain-RC, JSON envelope)**: replays
`RcReplay.runFrontUnified`, wraps root 0 via `wrapBytesProgram`, applies `Lir.Opt.run`,
validates `cert.optLir` via `checkOptCert`, and emits the ELF64 object. -/
def runOptRcBytes (cfg : Config) (P : Src.Program) (cert : RcOptReplayCert) :
    Except Err RcOptArtifact :=
  RcReplay.runFrontUnified cfg P cert.rc >>= fun f =>
    runOptRcBytesFrom cfg f cert.rc.base cert.optLir cert.optPlan

/-! ## Untrusted `--opt --stdin` producers -/

private def readBackOptCertBytes (base : Recheck.Cert) (optLir : Lir.Program)
    (optPlan : Option Lir.Opt.ProgPlan) : Except Err OptReplayCert.Read :=
  match OptReplayCert.readBack { base, optLir, optPlan } with
  | .ok r => .ok r
  | .error e =>
    if optPlan.isSome then OptReplayCert.readBack { base, optLir, optPlan := none }
    else .error e

private def readBackRcOptCertBytes (rc : RcReplay.Cert) (optLir : Lir.Program)
    (optPlan : Option Lir.Opt.ProgPlan) : Except Err RcOptReplayCert.Read :=
  match RcOptReplayCert.readBack { rc, optLir, optPlan } with
  | .ok r => .ok r
  | .error e =>
    if optPlan.isSome then RcOptReplayCert.readBack { rc, optLir, optPlan := none }
    else .error e

/-- Finish a zero-RC / immortal certified `--opt --stdin` certificate from `front`. -/
def finishZeroRcOptCertBytes (cfg : Config) (front : RcReplay.ProducedFir)
    (withPlan : Bool := true) : Except Err ProducedOpt := do
  let C := Cfg.lower (Own.immortal front.rawFir)
  Recheck.checkParams cfg C (C.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs C).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the immortal Rt.lower path" }
  let lowered ← (Rt.lower { names := cfg.names } C).mapError Err.ofRt
  let structLir := Lir.Opt.run lowered.program
  let optLir := structLir
  let optPlan := if withPlan then some (Lir.Opt.inferProgPlan structLir optLir) else none
  let _ ← checkOptCert structLir optLir optPlan
  let (xv, _) ← (Xv.Select.run optLir).mapError Err.ofSelect
  let r ← (Xv.Alloc.runProducer cfg.env xv).mapError fun m =>
    { stage := .alloc, code := "alloc.fallback", message := m }
  let layouts := Xv.Stacking.produce r.program
  let stacked ← (Xv.Stacking.run r.program layouts lowered.repsBytes cfg.env).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let built : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := r.outs, frames := layouts, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← readBackOptCertBytes built optLir optPlan
  pure { cert, text, read, alloc := r.outcomes, wordHints := front.wordHints }

/-- Untrusted producer for zero-RC / immortal `--opt --stdin`. -/
def produceOptWithBytes (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err ProducedOpt := do
  let cfg := cfg.forInput inp
  let front ← RcReplay.produceFir cfg inp
  finishZeroRcOptCertBytes cfg front withPlan

private def finishPlainRcOptBytesWith (cfg : Config) (front : RcReplay.ProducedFir)
    (own : Own.Plain.Program) (encoded? : Option Lean.Json) (withPlan : Bool) :
    Except Err ProducedOptRc := do
  let ownJson := encoded?.getD (Own.Plain.Certificate.encodeWith own.bodies own.borrows)
  let admittedOwn ← (Own.Plain.Certificate.admit front.fir ownJson).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate₀ := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate := if front.fir.hasArrPrim then candidate₀ else Cfg.Rc.Raw.withLayout front.fir candidate₀
  unless Cfg.Rc.checkScopedProgramAuto front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  Recheck.checkParams cfg candidate.base (candidate.base.exports.zipIdx.map fun (f, i) => (i, f))
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the plain-RC path" }
  let lowered ← (Cfg.Rc.Public.lowerUnifiedAuto { names := cfg.names } front.fir admittedOwn.bodies
      candidate admittedOwn.borrows admittedOwn.uniqs).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  let f : RcReplay.Front := {
    src := front.src, checked := front.checked, lam := front.lam, anf := front.anf,
    fir := front.fir, own := admittedOwn, cfg := candidate,
    lowered := lowered.runtime, drop := lowered.drop }
  let some (prog', entryFn) := wrapBytesProgram f |
    throw { stage := .rt, code := "rc.stdin",
            message := "plain-RC stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
  let structLir := Lir.Opt.run prog'
  let optLir := structLir
  let optPlan := if withPlan then some (Lir.Opt.inferProgPlan structLir optLir) else none
  let _ ← checkOptCert structLir optLir optPlan
  let rcEnv : Xv.Xl.Env := { f.envUnified cfg.env with allowRbp := cfg.env.allowRbp }
  let (xv, _) ← (Xv.Select.run optLir).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames (f.repsBytes entryFn) rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let ⟨text, cert, read⟩ ← readBackRcOptCertBytes { base, own := ownJson } optLir optPlan
  pure { cert, text, read, front, alloc := allocated.outcomes }

/-- Finish a plain-RC certified `--opt --stdin` certificate from `front`. -/
def finishPlainRcOptCertBytes (cfg : Config) (front : RcReplay.ProducedFir)
    (withPlan : Bool := true) : Except Err ProducedOptRc := do
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  unless Own.Plain.programDomain front.fir && Own.Plain.checkBoolPins front.fir do
    throw { stage := .cert, code := "own.plain",
            message := "own.cert.check: ownership proposal or source domain refused" }
  let enriched := Own.Plain.enrichFirContracts front.src front.fir
  if front.fir.hasArrPrim then
    let (bodies, borrows, uniqs, ownJson) := RcReplay.ArrLive.proposeArrOwn front.fir
    let arrOwn : Own.Plain.Program := { source := enriched, bodies, borrows, uniqs }
    (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) bodies).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    unless RcReplay.ownJsonFitsLimits ownJson do
      throw { stage := .cert, code := "cert.parse",
              message := "array ownership exceeds certificate text/depth limits" }
    finishPlainRcOptBytesWith cfg front arrOwn (some ownJson) withPlan
  else
    let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapFull front.fir
    let fbipOwn : Own.Plain.Program :=
      { source := enriched, bodies := fbipBodies, borrows := fbipBorrows, uniqs := fbipUniqs }
    let fbipAttempt : Except Err ProducedOptRc := do
      (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) fbipOwn.bodies).mapError fun message =>
        { stage := .cert, code := "own.plain", message }
      let ownJson := Own.Plain.Certificate.encodeFull front.fir fbipOwn.bodies fbipOwn.borrows fbipOwn.uniqs
      unless RcReplay.ownJsonFitsLimits ownJson do
        throw { stage := .cert, code := "cert.parse",
                message := "FBIP ownership exceeds certificate text/depth limits" }
      finishPlainRcOptBytesWith cfg front fbipOwn (some ownJson) withPlan
    match fbipAttempt with
    | .ok p => pure p
    | .error _ =>
      let (borrowBodies, borrows) := Own.Plain.Live.liveMapWith front.fir
      let borrowOwn : Own.Plain.Program := { source := enriched, bodies := borrowBodies, borrows }
      let borrowAttempt : Except Err ProducedOptRc := do
        (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) borrowOwn.bodies).mapError fun message =>
          { stage := .cert, code := "own.plain", message }
        let ownJson := Own.Plain.Certificate.encodeWith borrowOwn.bodies borrowOwn.borrows
        unless RcReplay.ownJsonFitsLimits ownJson do
          throw { stage := .cert, code := "cert.parse",
                  message := "borrowed liveness ownership exceeds certificate text/depth limits" }
        finishPlainRcOptBytesWith cfg front borrowOwn (some ownJson) withPlan
      match borrowAttempt with
      | .ok p => pure p
      | .error _ =>
        let liveOwn : Own.Plain.Program :=
          { source := enriched, bodies := Own.Plain.Live.liveMap front.fir }
        let liveAttempt : Except Err ProducedOptRc := do
          (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) liveOwn.bodies).mapError fun message =>
            { stage := .cert, code := "own.plain", message }
          let ownJson := Own.Plain.Certificate.encode liveOwn.bodies
          unless RcReplay.ownJsonFitsLimits ownJson do
            throw { stage := .cert, code := "cert.parse",
                    message := "liveness ownership exceeds certificate text/depth limits" }
          finishPlainRcOptBytesWith cfg front liveOwn (some ownJson) withPlan
        match liveAttempt with
        | .ok p => pure p
        | .error _ =>
          let canonicalOwn : Own.Plain.Program :=
            { source := enriched
              bodies := enriched.funs.map fun fd => Own.Plain.lowerCode (fd.params.map (·.1)) [] fd.body }
          (Own.Plain.Certificate.checkBudget (Own.Plain.Certificate.capturedBudget front.fir) canonicalOwn.bodies).mapError fun message =>
            { stage := .cert, code := "own.plain", message }
          let ownJson := Own.Plain.Certificate.encode canonicalOwn.bodies
          unless RcReplay.ownJsonFitsLimits ownJson do
            throw { stage := .cert, code := "cert.parse",
                    message := "canonical ownership exceeds certificate text/depth limits" }
          finishPlainRcOptBytesWith cfg front canonicalOwn (some ownJson) withPlan

/-- Untrusted producer for plain-RC certified `--opt --stdin`. -/
def produceOptRcWithBytes (cfg : Config) (inp : Recheck.Input) (withPlan : Bool := true) :
    Except Err ProducedOptRc := do
  let cfg := cfg.forInput inp
  let front ← RcReplay.produceFir cfg inp
  finishPlainRcOptCertBytes cfg front withPlan

end IxCC.Recheck.OptReplay
