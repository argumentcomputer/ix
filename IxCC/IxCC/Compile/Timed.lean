import IxCC.Compile

/-! # Stage timings of the certified compile (`IXCC_STAGE_TIMES`)

`ixcc compile` on the default path is `Compile.check` then `Compile.build`, one pure
function. With the environment variable `IXCC_STAGE_TIMES` set, the command line runs
`Timed.check` in place of `Compile.check`: the same steps in the same order, on the same
functions, with each stage's wall time written to standard error as it ends
(`stage <ms> ms <label>`), so a compile that does not finish still says where it is.

* The plain-RC producer is the production code itself: `RcReplay.produceWithM` and its
  finishers are written over a stage runner (`RcReplay.Stages`); the pure producer is the
  same code under `Stages.pure`, and here it runs under `timedStages`.
* Every other step (ingress, the zero-RC producer, the replays, the seed-closure check) is
  one stage calling the function `Compile.check` calls.
* `IXCC_STAGE_TIMES=2` also writes a line as each stage starts, and before the plain-RC
  replay runs the replay's steps once more one by one (`replayBreakdown`, diagnosis only:
  it doubles the replay's cost and changes nothing it returns).

What is written to standard output and to files is unchanged: the mirror returns what
`Compile.check` returns (`IxCCTests.Compile` compares the two). -/

set_option autoImplicit false

namespace IxCC.Compile.Timed

open IxCC.Recheck

/-- Evaluate a pure stage now, out of line, so that the clock reads around the call see its
whole cost. -/
@[noinline] def evalStage {α : Type} (x : Unit → Except Err α) : BaseIO (Except Err α) :=
  pure (x ())

/-- Milliseconds with one decimal from nanoseconds. -/
def msText (ns : Nat) : String :=
  s!"{ns / 1000000}.{ns / 100000 % 10}"

/-- Write one line to standard error and flush it. -/
def line (s : String) : IO Unit := do
  let e ← IO.getStderr
  e.putStrLn s
  e.flush

/-- The timed stage runner writing its lines with `emit`: each stage's wall time (and its
refusal, if any) as it ends; with `verbose`, a line as it starts. -/
def stagesWith (emit : String → IO Unit) (verbose : Bool) : RcReplay.Stages (ExceptT Err IO) where
  run label x := do
    if verbose then emit s!"stage ... {label}"
    let t0 ← IO.monoNanosNow
    let r ← evalStage x
    let t1 ← IO.monoNanosNow
    match r with
    | .ok a =>
      emit s!"stage {msText (t1 - t0)} ms {label}"
      pure a
    | .error e =>
      emit s!"stage {msText (t1 - t0)} ms {label} (refused: {e.render})"
      throw e
  note s := emit s!"note {s ()}"

/-- The timed stage runner of the command line: its lines on standard error. -/
def timedStages (verbose : Bool) : RcReplay.Stages (ExceptT Err IO) := stagesWith line verbose

/-- The level `IXCC_STAGE_TIMES` asks for: `none` when unset or empty or `0`, `some true`
for `2` and above (start lines and the replay breakdown), `some false` otherwise. -/
def level? : IO (Option Bool) := do
  match ← IO.getEnv "IXCC_STAGE_TIMES" with
  | none => pure none
  | some s =>
    if s.isEmpty || s == "0" then pure none
    else pure (some ((s.toNat?.getD 1) ≥ 2))

/-! ## The plain-RC replay, step by step (diagnosis only) -/

/-- `RcReplay.run`'s steps (`runFront`, `backTyped`, `Backend.lay` and `Backend.finish`),
each a stage. Diagnosis only: its result is discarded, and a refusal here is reported and
then left to the replay itself. -/
def replayBreakdown (S : RcReplay.Stages (ExceptT Err IO)) (cfg : Config) (P : Src.Program)
    (c : RcReplay.Cert) : ExceptT Err IO Unit := do
  let (src, checked) ← S.run "replay*: front" fun _ => Recheck.front cfg P c.base
  let (lam, _) ← S.run "replay*: erase" fun _ => (Lam.erase src checked).mapError Err.ofErase
  let anf ← S.run "replay*: anf" fun _ => Recheck.anfOf c.base src lam
  let rawFir ← S.run "replay*: fir.lower" fun _ => (Fir.lower anf).mapError Err.ofFir
  let fir ← S.run "replay*: sink" fun _ => .ok (Own.Plain.Sink.run rawFir)
  let own ← S.run "replay*: own.admit" fun _ => (Own.Plain.Certificate.admit fir c.own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let candidate₀ ← S.run "replay*: rc.generate" fun _ => match Cfg.Rc.generate fir own.bodies with
    | some c => .ok c
    | none => .error { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  let candidate ← S.run "replay*: rc.raw" fun _ => .ok (Cfg.Rc.Raw.withLayout fir candidate₀)
  S.run "replay*: rc.scope" fun _ =>
    if Cfg.Rc.checkScopedProgram fir own.bodies candidate own.borrows own.uniqs then .ok ()
    else .error { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  let lowered ← S.run "replay*: rc.lower" fun _ =>
    (Cfg.Rc.Public.lower { names := cfg.names } fir own.bodies candidate own.borrows own.uniqs).mapError
      fun message => { stage := .rt, code := "rc.lower", message }
  let f : RcReplay.Front :=
    { src, checked, lam, anf, fir, own, cfg := candidate, lowered := lowered.runtime, drop := lowered.drop }
  let root := (f.src.roots.head?.map (·.1)).getD default
  let provenance := cfg.provenance.getD (.ixir1Policy root 3 1)
  let cfg := { cfg with provenance := some provenance }
  let xv ← S.run "replay*: select" fun _ => (Xv.Select.select f.lowered.program).mapError Err.ofSelect
  S.run "replay*: alloc.validate" fun _ =>
    (Xv.Validate.program (f.env cfg.env) xv c.base.alloc).mapError Err.ofValidate
  let xl ← S.run "replay*: alloc.apply" fun _ => (Xv.Alloc.applyProgram xv c.base.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  let bcfg := { Recheck.backendConfig cfg f.lowered root c.base with reps := f.reps, env := f.env cfg.env }
  let stacked ← S.run "replay*: stacking.run" fun _ =>
    (Xv.Stacking.run xl c.base.frames bcfg.reps bcfg.env).mapError (Err.ofBackend ∘ .stacking)
  let tunnelled ← S.run "replay*: tunnel" fun _ => .ok (X86.Layout.tunnel stacked.program)
  let (program, pos) ← S.run "replay*: layout.run" fun _ =>
    (X86.Layout.run tunnelled stacked.shape c.base.order).mapError (Err.ofBackend ∘ .layout)
  let exports := stacked.exports.map fun e => (e.symbol, UInt32.ofNat ((pos.get? e.block).getD e.block))
  let checkedP ← S.run "replay*: x86.checkK" fun _ => program.checkK.mapError (Err.ofBackend ∘ .check)
  let stream ← S.run "replay*: x86.encodeK" fun _ =>
    (X86.Stream.encodeK checkedP).mapError (Err.ofBackend ∘ .stream)
  S.note fun _ => s!"text: {stream.output.text.size} bytes, {program.blocks.size} x86 blocks"
  let some entry := stacked.exports.find? (·.fn == xl.main) | pure ()
  let _ ← S.run "replay*: elf.writeCheckedK" fun _ =>
    (X86.ELF.writeCheckedK
      { encoded := stream.output, entryBlock := program.entry, exportName := entry.symbol,
        exports := exports.filter (·.1 != entry.symbol), provenance }).mapError (Err.ofBackend ∘ .elf)
  pure ()

/-! ## `Compile.check`, timed -/

/-- `Compile.checkPlain`, its three steps timed (and, with `deep`, the replay's steps first
by `replayBreakdown`). -/
def checkPlain (S : RcReplay.Stages (ExceptT Err IO)) (deep : Bool) (cfg : Config) (inp : Input)
    (cert : RcReplay.Cert) : ExceptT Err IO (RcReplay.Artifact × Recheck.Artifact) := do
  S.run "check: relevance" fun _ =>
    require (checkCanonicalRelevance cfg inp cert.base.table cert.base.relevance) relevanceErr
  if deep then
    tryCatch (replayBreakdown S cfg inp.program cert) fun _ => pure ()
  let rc ← S.run "check: replay (RcReplay.run, definition assertions)" fun _ =>
    DefAsserts.runRcWithReading cfg inp.program inp.kernel.rd cert
  let a ← S.run "check: artifact" fun _ => rc.toRecheckArtifact cert
  pure (rc, a)

/-- `Compile.certify`, timed: the plain-RC producer stage by stage, every other step one
stage. -/
def certify (S : RcReplay.Stages (ExceptT Err IO)) (deep : Bool) (rc : Rc) (cfg : Config) (inp : Input) :
    ExceptT Err IO Certified :=
  match rc with
  | .off => do
    let p ← S.run "produce (zero RC)" fun _ => Recheck.produceWith cfg inp
    S.run "check (zero RC)" fun _ => certifyZero cfg inp p none
  | .on => do
    let p ← RcReplay.produceWithM S cfg inp
    let (rc, a) ← checkPlain S deep cfg inp p.cert
    pure { cfg, policy := .plainRc, cert := p.text, replay := .plain p.cert rc a, alloc := p.alloc
           wordHints := p.front.wordHints }
  | .auto => do
    let front ← RcReplay.produceFirM S cfg inp
    let pol ← S.run "auto: policy" fun _ => .ok (Own.Plain.selectRcPolicyForSrc front.src front.fir)
    match pol with
    | .zeroRc =>
      let p ← S.run "produce (zero RC)" fun _ => RcReplay.finishZeroRcCert cfg front
      S.run "check (zero RC)" fun _ => certifyZero cfg inp p none
    | .plainRc =>
      let plain : ExceptT Err IO (RcReplay.Produced × RcReplay.Artifact) := do
        let p ← RcReplay.finishPlainRcCertM S cfg front
        let rc ← S.run "check: replay (RcReplay.run, definition assertions)" fun _ =>
          DefAsserts.runRcWithReading cfg inp.program inp.kernel.rd p.cert
        pure (p, rc)
      let r : Except Err (RcReplay.Produced × RcReplay.Artifact) ← plain.run
      match r with
      | Except.ok (p, rc) => S.run "check: certifyPlain" fun _ => certifyPlain cfg inp p rc
      | Except.error reason =>
        if reason.code.startsWith "assert." then throw reason
        let p ← S.run "produce (zero RC)" fun _ => RcReplay.finishZeroRcCert cfg front
        S.run "check (zero RC)" fun _ => certifyZero cfg inp p
          (some s!"immortal (plain RC refused: {reason.stage.name}: {reason.code}: {reason.message})")

/-- `Compile.withRetry` in `ExceptT Err IO`. -/
def withRetry {α : Type} (cfg : Config) (attempt : Config → ExceptT Err IO α) : ExceptT Err IO α :=
  if cfg.budgets.retryInline then
    tryCatch (attempt cfg) fun _ => do
      line "stage: retrying without the middle end's inline-round retry"
      attempt cfg.noRetry
  else attempt cfg

/-- **`Compile.check`, timed**: the same steps on the same functions, each stage's time on
standard error. -/
def check (S : RcReplay.Stages (ExceptT Err IO)) (deep : Bool) (envBytes : ByteArray)
    (target : Ixon.Address) (opts : Options) : ExceptT Err IO Checked := do
  let inp ← S.run "ingress (decode, kernel acceptance, hints, reading)" fun _ =>
    ingressAs envBytes target opts.name opts.kernelLimits
  S.run "ingress: target" fun _ =>
    require (targetIsRoot inp target) (ingressErr "roots" "the ingested program's first root is not the target")
  let roleTable ← S.run "ingress: role table" fun _ =>
    orRefuse (ingressErr "kernel" "the environment is not role-bound") inp.env.bindingAddress
  let cfg := Config.forInput {} inp
  S.run "ingress: function parameters" fun _ => checkFnParams cfg.names inp.program
  let c ← withRetry cfg fun cfg => certify S deep opts.rc cfg inp
  S.run "seed closure" fun _ => seedClosure inp target c.replay.table opts.kernelLimits
  pure { c with inp, roleTable }

end IxCC.Compile.Timed
