import IxCCTests.Corpus.Manifest
import IxCCTests.Corpus.Budget
import IxCCTests.Pipeline.Levels
import IxCCTests.Recheck.RootShape
import IxCC.Anf.Print
import IxCC.Lir.Print
import IxCC.Xv.Print
import IxCCTests.Exe.Support
import IxCC.CompileClaim

/-! The corpus suite: every root of every registered corpus family,
against its frozen cases (`ixcc/corpus/1`).

For each root the compiler (`Recheck.ingress`, `produce`, `run`) either

* **declines** it, and then the manifest must record exactly that
  `stage: code` (an unexpected decline fails, so a decline is always a
  reviewed fact of the manifest; a root the manifest expects declined must
  not compile); or
* **compiles** it, and then every case runs at every level the pipeline suite
  checks (`IxCCTests.Pipeline.Levels.runLevel`): SrcEval on the checked
  program, Lam, Anf after P1 and after each certificate step, Fir, Own
  (immortal) and Cfg, then Lir, Xv and Xl from `cx_init`'s memory, the typed
  x86 machine and ByteEval on the object's `.text` (only on the cases the
  manifest marks `machine`, since they step one instruction at a time),
  natively (with `--native`) as a test executable IxCC writes
  (`IxCCTests.Rt.Native`), and (with `--exe`) as a standalone executable
  (`ixcc compile --exe`), which must also agree with SrcEval, with ByteEval
  where the case fixes the layout both use, and with the test executable when
  it ran; a root outside the executables' fragment
  must be refused with `exe.params` or `exe.result`.

The expected observations come from Lean 4.34's interpreter (recorded in the
manifest by `corpus rebuild`) and, where given, an independent constant:

* the source levels (SrcEval to Cfg) have unbounded `Nat`, so they must give
  `ok` and the interpreter's value;
* the word levels (Lir onwards, and native code) must give that value when
  the arguments and the result are below `2⁶³`, and `natOverflow` (status 3)
  when the result is not; a case may `allow` reviewed resource failures
  (`natOverflow` when an intermediate value reaches `2⁶³`, `heap` when its
  immortal allocations outgrow the word levels' 64 KiB region), which are
  counted;
* a case with an argument of at least `2⁶³` has no word: only the entry
  wrapper runs (typed x86 and ByteEval when the argument fits a register,
  native code always) and must return status 3.

A full run (no manifest, fixture or root named) then measures the middle
end's budgets against every committed program (`Corpus.Budget.survey`), and
holds what the middle end makes of `phase1-machines`' natural-style machines
(`natural`: zero RC, no closure keys, and correct with the pending join entry
forced off).

The big-step evaluators nest native frames per recursive call, so the
suite re-runs itself once with a large Lean stack (`LEAN_STACK_SIZE_KB`, as
`tests-src` does for `sum-loop`). -/

namespace IxCCTests.Corpus

open IxCC IxCC.Recheck IxCCTests.Src IxCCTests.Pipeline
open System

/-- Levels with unbounded `Nat` (before `Rt.lower`). -/
def sourceLevel (level : String) : Bool :=
  ["src", "lam", "fir", "own", "cfg"].contains level || level.startsWith "anf"

def wordLevel (level : String) : Bool := ["lir", "xv", "xl"].contains level

def machineLevel (level : String) : Bool := level == "x86" || level == "bytes"

/-- The resource failure an outcome is, by the driver's status codes
(1 heap, 2 stack, 3 natOverflow, 4 trap) or the word levels' `resource`. -/
def failure (outcome : String) : Option String :=
  match outcome with
  | "status 1" => some "heap" | "status 2" => some "stack" | "status 3" => some "natOverflow"
  | "status 4" | "trap" => some "trap"
  | _ =>
    if outcome.startsWith "resource" then
      ["heap", "stack", "natOverflow"].find? fun r => (outcome.splitOn r).length > 1
    else none

/-- An outcome that is the `natOverflow` failure (status 3). -/
def overflow (outcome : String) : Bool := failure outcome == some "natOverflow"

structure Options where
  /-- Run natively, as test executables IxCC writes. -/
  runNative : Bool := false
  work : Option FilePath := none
  manifests : List FilePath := []
  only : List String := []
  roots : List String := []
  machines : Bool := true
  progress : Bool := false
  survey : Bool := false
  dump : Bool := false
  observe : Bool := false
  /-- Also run every root of the executables' fragment as a standalone executable. -/
  exe : Bool := false

structure Tally where
  compiled : Nat := 0
  declined : Nat := 0
  cases : Nat := 0
  runs : Nat := 0
  native : Nat := 0
  exe : Nat := 0
  exeRefused : Nat := 0
  allowed : Nat := 0

/-- Judge one word-level, machine or native outcome against the case: the
required failure where the level models it, else the value or an allowed
failure. Whether it was an allowed failure. -/
def judge (a : Assert) (label level : String) (want : Want) (allow : List String) (outcome : String)
    (obs : String) : IO Bool := do
  match want.value, want.fail with
  | none, f =>
    let f := f.getD "natOverflow"
    expect a (failure outcome == some f) s!"{label}: {outcome} {obs}, expected {f} (no word)"; pure false
  | some v, some f =>
    if models level f then
      expect a (failure outcome == some f) s!"{label}: {outcome} {obs}, expected the failure {f}"; pure false
    else
      expect a (outcome == "ok") s!"{label}: {outcome}, expected ok {v} (the level has no {f})"
      expect a (obs == v) s!"{label}: reads back {obs}, expected {v}"
      pure false
  | some v, none =>
    if (failure outcome).any allow.contains then expect a true ""; pure true
    else
      expect a (outcome == "ok") s!"{label}: {outcome}, expected ok {v}"
      expect a (obs == v) s!"{label}: reads back {obs}, expected {v}"
      pure false

/-- The readback type of an `enum` result of `n` constructors: one inductive
of `n` field-less constructors. The suite reads every result at the
compiler's readback type (`Recheck.rootTy`), which must be this one for an
`enum` root, compiled alone or not. -/
def enumTy (n : Nat) : Rt.Sig × Rt.FoTy := ({ inds := [List.replicate n []] }, .ind 0)

/-- The word levels' region and the machines' stack budget for a case. -/
def caseRegion (cs : Case) : Nat := cs.region.getD IxCCTests.Rt.defaultSize
def caseBudget (cs : Case) : Lir.Word :=
  match cs.stack with
  | some s => UInt64.ofNat (s - 4096)
  | none => IxCCTests.Rt.defaultBudget

/-- The native runs' region and stack for a case. -/
def nativeRegion (cs : Case) : Nat := cs.region.getD (1 <<< 24)
def nativeStack (cs : Case) : Nat := cs.stack.getD (1 <<< 28)

/-- One root's cases as a standalone executable (`ixcc compile --exe`): one
executable per case region and stack, refused for a root outside the
executables' fragment or a layout outside the driver contract (a region under
4 KiB). Each run must give what the manifest requires of native code, and
agree with IxCC's own evaluators where they ran on the case: SrcEval's value
when the executable returned one, and ByteEval's outcome and value when the
case fixes the region and the stack both use. With `--native`, it must give
the test executable's outcome and observation too. -/
def runExe (a : Assert) (work : FilePath) (label : String) (r : Root) (c : Levels.Compiled)
    (src : Array (Option String)) (bytes : Array (Option (String × String)))
    (driver : Array (Option (String × String))) (t : IO.Ref Tally) : IO (Array String) := do
  match IxCC.Exe.fragment c.art with
  | .error e =>
    expect a (["exe.params", "exe.result"].contains e.code) s!"{label}: executable refused with {e.render}"
    t.modify fun t => { t with exeRefused := t.exeRefused + 1 }
    return #[s!"  as an executable: refused ({e.code})"]
  | .ok _ =>
    let groups := r.cases.foldl (init := ([] : List (Nat × Nat))) fun gs cs =>
      let g := (nativeRegion cs, nativeStack cs)
      if gs.contains g then gs else gs ++ [g]
    let mut n := 0
    let mut skipped := 0
    let mut ms := 0
    for (region, stack) in groups do
      let layout : IxCC.X86.Exe.Layout := { stack, region }
      let css := r.cases.zipIdx.filter fun (cs, _) => (nativeRegion cs, nativeStack cs) == (region, stack)
      if !layout.check then
        skipped := skipped + css.length
        continue
      let exe := work / s!"exe_{label.replace "/" "_"}_{region}_{stack}"
      match ← IxCCTests.Exe.build exe c.art layout with
      | .error e => expect a false s!"{label}: no executable for --region {region} --stack {stack}: {e.render}"
      | .ok () =>
        for (cs, i) in css do
          let some want := cs.expect r | continue
          let (run, ms') ← timed (IxCCTests.Exe.run exe (cs.args.map toString))
          ms := ms + ms'
          n := n + 1
          let outcome := run.outcome
          let obs := run.obs
          let l := s!"{label} {cs.args} as an executable (--region {region} --stack {stack})"
          expect a (outcome == "ok" || outcome.startsWith "status")
            s!"{l}: exit {run.code}, stderr {run.stderr}"
          if ← judge a l "native" want cs.allow outcome obs then
            t.modify fun t => { t with allowed := t.allowed + 1 }
          if outcome == "ok" then
            if let some (some s) := src[i]? then
              expect a (obs == s) s!"{l}: prints {obs}, SrcEval reads back {s}"
          if let some (some (bo, bobs)) := bytes[i]? then
            if outcome == "ok" && bo == "ok" then
              expect a (obs == bobs) s!"{l}: prints {obs}, ByteEval reads back {bobs}"
            else if cs.region.isSome && cs.stack.isSome then
              expect a (failure outcome == failure bo) s!"{l}: {outcome}, ByteEval {bo}"
          if let some (some (co, cobs)) := driver[i]? then
            expect a (outcome == co && obs == cobs) s!"{l}: {outcome} {obs}, the test executable {co} {cobs}"
    t.modify fun t => { t with exe := t.exe + n }
    return #[s!"  as an executable: {n} cases agree ({ms} ms{if skipped > 0 then s!", {skipped} skipped: a layout outside the driver contract" else ""})"]

/-- Every case of one compiled root at every level, natively and as an
executable. -/
def runRoot (a : Assert) (o : Options) (native : Option Rt.Native.Tools) (work : FilePath) (label : String) (r : Root)
    (c : Levels.Compiled) (t : IO.Ref Tally) : IO (Array String) := do
  let levels := Levels.levelNames c
  let some root := c.art.roots.head? | throw (IO.userError s!"{label}: no root")
  if r.result == "enum" then
    expect a (root.ty == r.ctors.map enumTy)
      s!"{label}: readback type {repr root.ty}, expected {repr (r.ctors.map enumTy)}"
  expectEq a root.params r.params s!"{label}: parameters"
  let mut times : Array (String × Nat) := levels.toArray.map (·, 0)
  -- SrcEval's observation and ByteEval's outcome per case, for the executable
  let mut srcObs : Array (Option String) := #[]
  let mut bytesOut : Array (Option (String × String)) := #[]
  for cs in r.cases do
    let some want := cs.expect r | throw (IO.userError s!"{label} {cs.args}: no expectation")
    let src := cs.sourceObs r
    let noWord := cs.args.any (· ≥ limit)
    let mut caseSrc := none
    let mut caseBytes := none
    for (level, i) in levels.zipIdx do
      -- the source levels run on Lean's runtime `Nat`, which fails where its interpreter does
      let run := if sourceLevel level then !noWord && src.isSome && !cs.leanFails
        else if wordLevel level then !noWord
        else o.machines && (cs.machine || noWord) && cs.args.all (· < 2 ^ 64)
      if !run then continue
      let ((outcome, obs), ms) ← timed (Levels.runLevel c level cs.args (caseRegion cs) (caseBudget cs))
      let obs := (obs.map Rt.renderObs).getD "-"
      let l := s!"{label} {cs.args} at {level}"
      if level == "src" && outcome == "ok" then caseSrc := some obs
      if level == "bytes" then caseBytes := some (outcome, obs)
      if sourceLevel level then
        expect a (outcome == "ok") s!"{l}: {outcome}, expected ok {src.getD ""}"
        expect a (some obs == src) s!"{l}: reads back {obs}, expected {src.getD ""}"
      else if ← judge a l level want cs.allow outcome obs then
        t.modify fun t => { t with allowed := t.allowed + 1 }
      times := times.modify i fun (n, ms') => (n, ms' + ms)
      t.modify fun t => { t with runs := t.runs + 1 }
      if o.progress then IO.eprintln s!"      {l}: {outcome} {obs} ({ms} ms)"
    srcObs := srcObs.push caseSrc
    bytesOut := bytesOut.push caseBytes
    t.modify fun t => { t with cases := t.cases + 1 }
  let mut out := #[s!"{label}: {r.cases.length} cases, {levels.length} levels (ms: \
    {", ".intercalate (times.toList.filter (·.2 > 0) |>.map fun (l, ms) => s!"{l} {ms}")})"]
  -- the test executable's outcome and observation per case, for the standalone executable
  let mut driverOut : Array (Option (String × String)) := Array.replicate r.cases.length none
  if let some nt := native then
    let exe ← link nt s!"corpus_{label.replace "/" "_"}" c.art.object root.symbol
    -- one run per region and stack; a non-`Nat` result's object area is
    -- dumped, so `Rt.readback` of the dump is compared with the independent
    -- decoder's observation
    let groups := r.cases.foldl (init := ([] : List (Nat × Nat))) fun gs cs =>
      let g := (nativeRegion cs, nativeStack cs)
      if gs.contains g then gs else gs ++ [g]
    let mut ms := 0
    let mut n := 0
    for (region, stack) in groups do
      let css := r.cases.zipIdx.filter fun (cs, _) => (nativeRegion cs, nativeStack cs) == (region, stack)
      let dump := r.result != "nat"
      let (lines, ms') ← timed (Rt.Native.run exe { region, stack, ty := root.ty, dump } (css.map (·.1.args)))
      ms := ms + ms'
      n := n + lines.length
      for ((cs, ci), ln) in css.zip lines do
        let some want := cs.expect r | continue
        let l := s!"{label} {cs.args} natively{if (region, stack) == (1 <<< 24, 1 <<< 28) then "" else s!" (--region {region} --stack {stack})"}"
        expect a ln.ok s!"{l}: registers not restored"
        let outcome := if ln.status == 0 then "ok" else s!"status {ln.status}"
        if ← judge a l "native" want cs.allow outcome (ln.obs.getD "-") then
          t.modify fun t => { t with allowed := t.allowed + 1 }
        driverOut := driverOut.set! ci (some (outcome, ln.obs.getD "-"))
        -- `Rt.readback` of the native word (and object area) is the independent decoder's
        if ln.status == 0 && !ln.init then
          if let some (sig, ty) := root.ty then
            let mem : X86.Memory := match ln.dump with
              | some d => d.memory region
              | none => { bytes := fun _ => 0, readable := fun _ => false, writable := fun _ => false }
            let lean := (Rt.readback sig (region / 8) mem ty ln.value).map Rt.renderObs
            expect a (lean == ln.obs) s!"{l}: Rt.readback gives {lean}, the independent decoder {ln.obs}"
    t.modify fun t => { t with native := t.native + n }
    out := out.push s!"  natively: {n} cases agree ({ms} ms{if groups.length > 1 then s!", {groups.length} runs" else ""})"
  if o.exe then
    out := out ++ (← runExe a work label r c srcObs bytesOut driverOut t)
  return out

/-- Run `defaultModeCheck` once for a fixture's `.ixe` bytes (its verdict is independent of the
chosen root) so multi-root fixtures do not repeat `IxCK.Resource.check` per root. -/
def cachedModeCheck (bytes : ByteArray) (nRoots : Nat) : IxCC.Src.KernelFront.ModeCheckHook :=
  if nRoots ≤ 1 then IxCC.Src.KernelFront.defaultModeCheck
  else
    match (IxCC.Ixon.V3.decodeAnonymousEnv bytes).bind fun env =>
        ((IxCC.Src.KernelFront.accept env IxCC.Src.KernelFront.defaultLimits).mapError fun _ => "").map
          (env, ·) with
    | .ok (env, acc) =>
      let pins := IxCC.Src.KernelFront.pinsOfTable acc.table
      let eqns := IxCC.Recheck.modeCheckEqns { roots := #[], proposals := IxCC.Src.AutoHints.discover env pins }
      let res := IxCC.Src.KernelFront.defaultModeCheck { acc with eqns }
      fun _ => res
    | .error _ => IxCC.Src.KernelFront.defaultModeCheck

/-- Ingress (without typing: the census covers it) and compile one root,
with the roots it is compiled `together` with; an ingress failure is a
decline at `ingress`. -/
def compileRoot (m : Family) (f : Fixture) (r : Root)
    (modeCheck : IxCC.Src.KernelFront.ModeCheckHook := IxCC.Src.KernelFront.defaultModeCheck) :
    IO (Except Err (Cert × Artifact)) := do
  let dir : FilePath := m.directory
  let bytes ← IO.FS.readBinFile (dir / f.closure.path)
  let specs := f.rootSpecs (r.name :: r.together)
  IO.lazyPure fun _ => do
    let inp ← ingressAuto bytes specs (modeCheck := modeCheck)
    compileInputRetry {} inp

/-- One root: declined as the manifest expects, or compiled and run. -/
def root (a : Assert) (o : Options) (native : Option Rt.Native.Tools) (work : FilePath) (m : Family) (f : Fixture) (r : Root)
    (t : IO.Ref Tally)
    (modeCheck : IxCC.Src.KernelFront.ModeCheckHook := IxCC.Src.KernelFront.defaultModeCheck) :
    IO (Array String) := do
  let label := s!"{f.name}/{r.name}"
  let result ← compileRoot m f r modeCheck
  match result, r.decline with
  | .error e, some d =>
    expect a (e.stage.name == d.stage && e.code == d.code)
      s!"{label}: declined with {e.render}, the manifest expects {d.stage}: {d.code}"
    t.modify fun t => { t with declined := t.declined + 1 }
    return #[s!"{label}: declined as expected: {(e.render.take 160).toString}"]
  | .error e, none =>
    expect a false s!"{label}: declined with {e.render}, but the manifest expects it to compile"
    return #[]
  | .ok _, some d =>
    expect a false s!"{label}: compiled, but the manifest expects the decline {d.stage}: {d.code}"
    return #[]
  | .ok (cert, art), none =>
    let c ← Levels.assemble label cert art
    t.modify fun t => { t with compiled := t.compiled + 1 }
    runRoot a o native work label r c t

mutual
/-- The closure allocation sites of a term: its `con` bindings of P8's closure
constructors. -/
def cloSites : Anf.Exp → Nat
  | .bind _ b e => bindCloSites b + cloSites e
  | .join _ _ b e => cloSites b + cloSites e
  | .case _ alts d => altsCloSites alts + optCloSites d
  | .tick e => cloSites e
  | .jump .. | .ret _ | .trap => 0
def bindCloSites : Anf.Bind → Nat
  | .con (.clo ..) _ => 1
  | .fn _ b => cloSites b
  | _ => 0
def altsCloSites : List Anf.Alt → Nat
  | [] => 0
  | .mk _ _ b :: as => cloSites b + altsCloSites as
def optCloSites : Option Anf.Exp → Nat
  | some e => cloSites e
  | none => 0
end

/-- What the closures step made of a compiled root's program: unchanged, or
its closure keys `K` (P8's constructor rows), its dispatchers `M`, and the
back end's work on their switches (`Anf.Defun.dispatchWork`) against the
budget past which P8 refuses (`Anf.maxBackWork`), with the most keys that
budget admits at this `M` and table; and what the closures cost the program
where they are built and applied: its closure allocation sites (`con` of a
closure constructor) and its dispatch call sites. -/
def closuresLine (cert : Cert) (art : Artifact) : String :=
  match Anf.Pipeline.run cert.mid art.lam with
  | .error _ => "closures step: the middle end does not replay"
  | .ok pre =>
    if pre.beq art.anf then "closures step: the program unchanged"
    else
      let K := art.anf.ctors.length - pre.ctors.length
      let M := (art.anf.globalList.filter fun (_, g) => g.key matches .dispatch _).length
      let entries := (art.anf.globalList.filter fun (_, g) => g.key matches .entry ..).length
      let w := Anf.Defun.dispatchWork pre M K
      let kmax := (List.range 4096).foldl (fun k _ =>
        if M > 0 && Anf.Defun.dispatchWork pre M (k + 1) ≤ Anf.maxBackWork then k + 1 else k) K
      let disp := (art.anf.globalList.filter fun (_, g) => g.key matches .dispatch _).map (·.1)
      let allocs := art.anf.globalList.foldl (fun n (_, g) => n + cloSites g.body) 0
      let dcalls := art.anf.globalList.foldl (fun n (_, g) =>
        n + (g.body.sites.filter fun f => disp.contains f).length) 0
      s!"closures step: {entries} entries, {K} closure keys, {M} dispatchers, dispatch work {w} \
        ({w * 100 / Anf.maxBackWork}% of {Anf.maxBackWork}; at most {kmax} keys at {M} dispatchers); \
        {allocs} closure allocation sites, {dcalls} dispatch call sites"

/-- Whether the checker's replay of a producer's middle-end certificate
(`Anf.Pipeline.run`) gives the program that producer made, at configuration
`c`. -/
def replaysAlike (c : Config) (inp : Input) : Except String Bool := do
  let ps ← (produceSource c inp).mapError (·.render)
  let (lam, _) ← (IxCC.Lam.erase ps.src ps.checked).mapError fun _ => "erasure declined"
  let t ← Anf.Pipeline.produce c.budgets lam
  let P ← Anf.Pipeline.run t.cert lam
  pure (P.beq ((t.stages.getLast?.map (·.2)).getD default))

/-- Whether the checker's closures step on the replay of `c`'s certificate
(the middle end, `Anf.Pipeline.run`, then `closuresOf` with the certificate's
post-P8 steps) gives the producer's own program after that step
(`produceClosures`). -/
def closuresAlike (c : Config) (inp : Input) : Except String Bool := do
  let ps ← (produceSource c inp).mapError (·.render)
  let (lam, _) ← (IxCC.Lam.erase ps.src ps.checked).mapError fun _ => "erasure declined"
  let t ← Anf.Pipeline.produce c.budgets lam
  let (mine, _) ← (produceClosures ps.src t).mapError (·.render)
  let P ← Anf.Pipeline.run t.cert lam
  let theirs ← (closuresOf ps.src P t.cert.post).mapError (·.render)
  pure (mine.beq theirs)

/-- A producer's own program at configuration `c`, without the checker: its
middle end's last program through the closures step (as every producer runs
it, `produceClosures`), and that program lowered to Cfg under the immortal
policy. -/
def producerPrograms (c : Config) (inp : Input) :
    Except String (IxCC.Anf.Program × IxCC.Cfg.Program) := do
  let ps ← (produceSource c inp).mapError (·.render)
  let (lam, _) ← (IxCC.Lam.erase ps.src ps.checked).mapError fun _ => "erasure declined"
  let t ← Anf.Pipeline.produce c.budgets lam
  let (anf, _) ← (produceClosures ps.src t).mapError (·.render)
  let fir ← (IxCC.Fir.lower anf).mapError fun e => (Err.ofFir e).render
  pure (anf, IxCC.Cfg.lower (IxCC.Own.immortal fir))

/-- The `natural` fixture of `phase1-machines`: numeric state machines whose
library is written in the natural style, which the middle end makes first
order (the shrink walk's pending join entry and the producer's inline-round
retry; `docs/closures-design.md`, "Measured limits"). Per root: under `--rc
auto` (`CompileClaim.produce`) the claim is zero RC and `verifyProgram` accepts
it; the closures step leaves the program unchanged (no closure keys) and it is
first order; and with the pending choice forced off (`Shrink.Budgets.pendForce
:= some false`, a test-only switch of the producer) the program still gives
the manifest's value on every case: the gain is an optimisation, not something
correctness depends on. Where that producer's certificate is one the checker
accepts (`compileInputRetry`: the producer, then the checker;
`Natural.onMessage`), the values are checked after the middle end, at Cfg and
(with `--native`) natively. On `Natural.fibMain` the checker refuses it, with
and without the inline-round retry, as below, so the values are checked on that
producer's own program (`producerPrograms`), after the middle end and at Cfg.
(Until inline rounds pruned, `Natural.fibMain` compiled through the run without
the retry: its second round listed a caller the roots no longer reached, whose
walk passed the copy budget, so without the retry the rounds ended there, before
the shrink step on which the two walks differ. A round no longer lists such a
caller, so that run now takes the round, and the decided compile no longer
needs the retry.) The main run covers the decided compile at every level.

The choice is not in the certificate (its shrink steps record round counts
only), so the checker makes its own, and a producer that deviates from it is
judged by what the checker's walk derives from its certificate:

* **Refused** where that is another program: on `Natural.fibMain` the producer
  with the choice forced off makes a certificate whose middle end, replayed by
  the checker, is not the producer's program (without the inline-round retry),
  or whose closures step is not (with it: the closure round makes the two
  middle ends agree, and the post-P8 shrink steps still deviate,
  `closuresAlike`); the checker refuses it at allocation (`alloc:
  alloc.shape`: the allocation certificate made for the producer's program
  does not fit the checker's), and `verifyProgram` refuses a claim carrying
  it, while the honest claim verifies.
* **Accepted, less optimised (non-adaptive) / recovered (adaptive)**, where it is
  the same program: on `Natural.onMessage` the walk without the pending entry
  refuses the rounds the entry gains, so the non-adaptive producer only counts
  fewer rounds, which the checker replays alike; P8 introduces 6 closure keys
  (`compileInputRetry` above), while `RcReplay.produceFir` / `CompileClaim.produce`
  (`produceAnfAdaptive`) recovers 0 closure keys via `Anf.DictSpec`, so its
  zero-RC claim verifies, and (with `--native`) its object as an executable gives
  the manifest's values. So a producer gets nothing accepted that the checker
  does not derive itself, and remains free to do less. -/
def natural (a : Assert) (native : Option Rt.Native.Tools) : IO (Array String) := do
  let m ← Family.read "fixtures/corpus/phase1-machines/corpus.json"
  let some f := m.fixtures.find? (·.name == "natural")
    | do expect a false "phase1-machines: no fixture natural"; return #[]
  let dir : FilePath := m.directory
  let bytes ← IO.FS.readBinFile (dir / f.closure.path)
  let off : Config := { budgets := { shrink := { pendForce := some false } } }
  let mut out := #[]
  for r in f.roots do
    let label := s!"natural/{r.name}"
    let inp ← IO.ofExcept ((ingressAuto bytes (f.rootSpecs [r.name])).mapError (·.render))
    let cfg : Config := { names := [r.name] }
    match CompileClaim.produce cfg inp with
    | .error e => expect a false s!"{label}: no claim under --rc auto: {e.render}"
    | .ok (claim, cert, _) =>
      expect a (claim.policy matches .zeroRc) s!"{label}: the claim's policy is not zero RC"
      expect a (IxCCTests.Recheck.Hostile.verifyProgramFile cfg inp.program claim claim.policy.stdRoute cert) s!"{label}: verifyProgram refuses the claim"
    match compileInputRetry {} inp with
    | .error e => expect a false s!"{label}: declined: {e.render}"
    | .ok (cert, art) =>
      let unchanged := (Anf.Pipeline.run cert.mid art.lam).toOption.any (·.beq art.anf)
      expect a (unchanged && Anf.firstOrder art.anf)
        s!"{label}: {closuresLine cert art}; expected the program unchanged and first order"
    -- the pending choice forced off: the manifest's values, on what the checker accepts where
    -- it accepts that producer's certificate, on the producer's own program where it does not
    match compileInputRetry off inp with
    | .error e =>
      -- refused only as a producer deviating from the checker is: with and without the
      -- inline-round retry, the checker's replay of its middle end is another program, or
      -- that of its closures step is (with the retry, whose closure round makes the two
      -- middle ends agree, the post-P8 shrink steps still deviate)
      let deviates := fun (c : Config) =>
        (replaysAlike c inp matches .ok false) || (closuresAlike c inp matches .ok false)
      let another := deviates off && deviates off.noRetry
      expect a (e.stage.name == "alloc" && e.code == "alloc.shape" && another)
        s!"{label}, pending forced off: declined: {e.render}"
      match producerPrograms off inp with
      | .error msg => expect a false s!"{label}, pending forced off, the producer alone: {msg}"
      | .ok (anf, cfgP) =>
        let some g := anf.roots.head? | throw (IO.userError s!"{label}: no Anf root")
        let some fn := cfgP.exports.head? | throw (IO.userError s!"{label}: no Cfg root")
        for cs in r.cases do
          let some want := cs.sourceObs r | continue
          let ra ← IxCCTests.Anf.runAnf anf Levels.clock g cs.args
          let oa := match ra with
            | .ok v => IxCC.Anf.readback anf v
            | _ => none
          expect a (Levels.shape ra == "ok" && oa.map Rt.renderObs == some want)
            s!"{label} {cs.args}, pending forced off, the producer's program after the middle end: \
              {Levels.shape ra} {oa.map Rt.renderObs}, expected {want}"
          let rc ← IxCCTests.Fir.runCfg .immortal cfgP Levels.clock fn cs.args
          let oc := match rc with
            | .ok (v, H) => H.readback v
            | _ => none
          expect a (Levels.shape rc == "ok" && oc.map Rt.renderObs == some want)
            s!"{label} {cs.args}, pending forced off, the producer's program at Cfg: \
              {Levels.shape rc} {oc.map Rt.renderObs}, expected {want}"
        out := out.push s!"{label}: zero RC, claim verified, the closures step has nothing to do; pending forced off: \
          refused by the checker with and without the inline-round retry (alloc: alloc.shape: its replay is another \
          program); that producer's own program: {r.cases.length} cases agree after the middle end and at Cfg"
    | .ok (cert, art) =>
      let c ← Levels.assemble s!"{label} (pending off)" cert art
      let levels := ((Levels.levelNames c).filter (·.startsWith "anf")).getLast?.toList ++ ["cfg"]
      for cs in r.cases do
        let some want := cs.sourceObs r | continue
        for level in levels do
          let (outcome, obs) ← Levels.runLevel c level cs.args (caseRegion cs) (caseBudget cs)
          expect a (outcome == "ok" && obs.map Rt.renderObs == some want)
            s!"{label} {cs.args}, pending forced off, at {level}: {outcome} {obs.map Rt.renderObs}, expected {want}"
      let mut nat := 0
      if let some nt := native then
        let some root := c.art.roots.head? | throw (IO.userError s!"{label}: no root")
        let exe ← link nt s!"natural_off_{r.name.replace "." "_"}" c.art.object root.symbol
        let lines ← Rt.Native.run exe { stack := 1 <<< 28, ty := root.ty } (r.cases.map (·.args))
        expect a (lines.length == r.cases.length) s!"{label}, pending forced off: {lines.length} native lines"
        for (cs, l) in r.cases.zip lines do
          expect a (l.status == 0 && l.obs == cs.sourceObs r)
            s!"{label} {cs.args}, pending forced off, natively: status {l.status}, {l.obs}, expected {cs.sourceObs r}"
        nat := lines.length
      out := out.push s!"{label}: zero RC, claim verified, the closures step has nothing to do; pending forced off: \
        {closuresLine cert art}, {r.cases.length} cases agree at {", ".intercalate levels}\
        {if nat > 0 then s!" and natively" else ""}"
  -- the pending choice is re-derived by the checker (it is not in the certificate): a producer
  -- deviating from it (the choice forced off) is refused where the checker's own walk reaches
  -- another program, and accepted, less optimised, where it reaches the same one
  let dev (n : String) : Config := { names := [n], budgets := { shrink := { pendForce := some false } } }
  if let some r := f.roots.find? (·.name == "Natural.fibMain") then
    let label := s!"natural/{r.name}, a producer with the pending choice forced off"
    let inp ← IO.ofExcept ((ingressAuto bytes (f.rootSpecs [r.name])).mapError (·.render))
    let cfg : Config := { names := [r.name] }
    -- the checker derives another program: from its middle end, or (since the closure
    -- round makes the two middle ends agree) from its closures step's post-P8 shrink steps
    expect a ((replaysAlike (dev r.name) inp matches .ok false) ||
        (closuresAlike (dev r.name) inp matches .ok false))
      s!"{label}: the checker's replay of its middle end and of its closures step give its program"
    match CompileClaim.produce cfg inp, produceWith (dev r.name) inp with
    | .ok (claim, cert, _), .ok p =>
      expect a (IxCCTests.Recheck.Hostile.verifyProgramFile cfg inp.program claim claim.policy.stdRoute cert) s!"{label}: the honest claim is refused"
      match IxCC.Recheck.run cfg inp.program p.cert with
      | .ok _ => expect a false s!"{label}: the checker accepts its certificate"
      | .error e =>
        expect a (e.stage.name == "alloc" && e.code == "alloc.shape")
          s!"{label}: refused at {e.stage.name}: {e.code}, expected alloc: alloc.shape"
      expect a (!IxCCTests.Recheck.Hostile.verifyProgramFile cfg inp.program { claim with policy := .immortal } claim.policy.stdRoute p.cert.toBytes)
        s!"{label}: verifyProgram accepts a claim carrying its certificate"
      out := out.push s!"{label}: its middle end or its closures step, replayed by the checker, is another \
        program; refused (alloc: alloc.shape), and the claim carrying it too; the honest claim verified"
    | .error e, _ | _, .error e => expect a false s!"{label}: {e.render}"
  if let some r := f.roots.find? (·.name == "Natural.onMessage") then
    let label := s!"natural/{r.name}, a producer with the pending choice forced off"
    let inp ← IO.ofExcept ((ingressAuto bytes (f.rootSpecs [r.name])).mapError (·.render))
    let cfg : Config := { names := [r.name] }
    expect a (replaysAlike (dev r.name) inp matches .ok true)
      s!"{label}: the checker's replay of its middle end is not its program"
    match CompileClaim.produce (dev r.name) inp, RcReplay.produceFir (dev r.name) inp with
    | .ok (claim, cert, _), .ok front =>
      expect a (claim.policy matches .zeroRc && IxCCTests.Recheck.Hostile.verifyProgramFile cfg inp.program claim claim.policy.stdRoute cert)
        s!"{label}: its claim is not a verified zero-RC claim"
      let keys := front.anf.ctors.length -
        ((Anf.Pipeline.run front.mid front.lam).toOption.map (·.ctors.length)).getD front.anf.ctors.length
      expect a (keys == 0) s!"{label}: {keys} closure keys, expected 0"
      match RcReplay.produceImmortal (dev r.name) inp front with
      | .error e => expect a false s!"{label}: {e.render}"
      | .ok (_, art) =>
        expect a (Ixon.Address.blake3Pure art.backend.object == claim.elfHash) s!"{label}: another object than its claim's"
        let mut n := 0
        if let some nt := native then
          let exe := nt.work / "natural_off_onMessage_zero"
          match ← IxCCTests.Exe.build exe art {} with
          | .error e => expect a false s!"{label}: no executable: {e.render}"
          | .ok () =>
            for cs in r.cases do
              let ex ← IxCCTests.Exe.run exe (cs.args.map toString)
              expect a (ex.outcome == "ok" && some ex.obs == cs.sourceObs r)
                s!"{label} {cs.args}: {ex.outcome} {ex.obs}, expected {cs.sourceObs r}"
              n := n + 1
        out := out.push s!"{label}: the checker derives its middle end too; its zero-RC claim verified ({keys} \
          closure keys){if n > 0 then s!", its object as an executable gives the {n} cases' values" else ""}"
    | .error e, _ | _, .error e => expect a false s!"{label}: {e.render}"
  return out

def suite (a : Assert) (o : Options) (work : FilePath) : IO Unit := do
  let native : Option Rt.Native.Tools := if o.runNative then some { work } else none
  let t ← IO.mkRef ({} : Tally)
  IO.println "tests-corpus"
  let manifests := if o.manifests.isEmpty then families else o.manifests
  for path in manifests do
    let m ← Family.read path
    for f in m.fixtures do
      if !o.only.isEmpty && !o.only.contains f.name then continue
      let selected := f.roots.filter fun r => o.roots.isEmpty || o.roots.contains r.name
      if selected.isEmpty then continue
      let dir : FilePath := m.directory
      let fBytes ← IO.FS.readBinFile (dir / f.closure.path)
      let mcHook := cachedModeCheck fBytes selected.length
      for r in selected do
        let before ← a.get
        let (lines, ms) ← timed (root a o native work m f r t mcHook)
        IO.println s!"  {m.family}/{f.name}/{r.name}: {(← a.get) - before} assertions, {ms} ms"
        for l in lines do IO.println s!"    {l}"
        (← IO.getStdout).flush
  let t ← t.get
  IO.println s!"  {t.compiled} roots compiled, {t.declined} declined as expected; {t.cases} cases, \
    {t.runs} level runs{if native.isSome then s!", {t.native} native runs" else ""}\
    {if o.exe then s!", {t.exe} executable runs ({t.exeRefused} roots outside the executables' fragment)" else ""}; \
    {t.allowed} allowed resource failures"
  -- the middle end's budgets against every committed program (a full run only)
  if o.manifests.isEmpty && o.only.isEmpty && o.roots.isEmpty then
    let before ← a.get
    let (lines, ms) ← timed (Budget.survey a)
    IO.println s!"  middle-end budgets: {(← a.get) - before} assertions, {ms} ms"
    for l in lines do IO.println s!"    {l}"
    -- the state machines in the natural style: what the middle end makes of them
    let before ← a.get
    let (lines, ms) ← timed (natural a native)
    IO.println s!"  the natural-style machines: {(← a.get) - before} assertions, {ms} ms"
    for l in lines do IO.println s!"    {l}"
    -- roots returning each constructor of their result type, compiled alone
    if let some nt := native then
      let before ← a.get
      let (lines, ms) ← timed (IxCCTests.Recheck.RootShape.nativeAlone a nt)
      IO.println s!"  result constructors of roots compiled alone, natively: {(← a.get) - before} \
        assertions, {ms} ms"
      for l in lines do IO.println s!"    {l}"

/-- The middle end's and the backend's input for a root `produce` declines:
Anf after the middle end and the closures step, Lir and Xv (as `ixcc
--dump-ir` prints them),
recomputed by `produce`'s own steps up to selection. For diagnosing a decline
at allocation or later. -/
def dumpIR (inp : Input) : Except String String := do
  let cfg := ({} : Config).forInput inp
  let P := inp.program
  let (table, _, _) := IxCC.Src.Table.build cfg.table P inp.hints.proposals
  let p0 := { P with table }
  let ann ← inp.kernel.annotateChecked p0
  let (src, checked) ← match IxCC.Src.Recheck.annotation p0 ann with
    | .ok r => pure r
    | .error _ => throw "relevance rejects it"
  let (lam, _) ← match (IxCC.Lam.erase src checked).mapError Err.ofErase with
    | .ok r => pure r
    | .error e => throw e.render
  let trace ← IxCC.Anf.Pipeline.produce cfg.budgets lam
  let pre := ((trace.stages.getLast?).map (·.2)).getD default
  -- the closures step, as the producer runs it after the middle end
  let anf ← (closuresOf src pre).mapError (·.render)
  let fir ← (IxCC.Fir.lower anf).mapError fun e => (Err.ofFir e).render
  let C := IxCC.Cfg.lower (IxCC.Own.immortal fir)
  let lowered ← (IxCC.Rt.lower { names := cfg.names } C).mapError fun e => (Err.ofRt e).render
  let (xv, _) ← (IxCC.Xv.Select.run lowered.program).mapError fun e => (Err.ofSelect e).render
  return s!"== anf\n{anf.render}\n== lir\n{lowered.program.text}\n== xv\n{xv.text}"

/-- Survey mode: compile every root and print `compiled` or its
`stage: code`, with what the manifest expects, and for a compiled root what
the closures step made of it (`closuresLine`) (no assertions; for reviewing a
new family before recording its declines). -/
def survey (o : Options) : IO Unit := do
  let manifests := if o.manifests.isEmpty then families else o.manifests
  for path in manifests do
    let m ← Family.read path
    for f in m.fixtures do
      if !o.only.isEmpty && !o.only.contains f.name then continue
      let dir : FilePath := m.directory
      for r in f.roots do
        if !o.roots.isEmpty && !o.roots.contains r.name then continue
        let ((result : Except Err (Cert × Artifact)), ms) ← timed (compileRoot m f r)
        let got := match result with
          | .ok _ => "compiled"
          | .error e => s!"{e.stage.name}: {e.code}"
        let want := match r.decline with
          | some d => s!"{d.stage}: {d.code}"
          | none => "compiled"
        IO.println s!"{m.family}/{f.name}/{r.name}\t{got}\t(manifest: {want}{if got == want then "" else ", DIFFERS"})\t{ms} ms"
        if let .ok (cert, art) := result then IO.println s!"  {closuresLine cert art}"
        if let .error e := result then
          IO.println s!"  {(e.render.take 300).toString}"
          if o.dump && [Stage.alloc, .stacking, .layout, .x86, .elf].contains e.stage then
            let inp ← ingressFile (dir / f.closure.path) (r.name :: r.together)
            match dumpIR inp with
            | .ok text => IO.println text
            | .error m => IO.println s!"  (no dump: {m})"

/-- Observe mode: every case of every compiled root at Cfg, Lir, Xv, Xl and
(with `--native`) natively, as tab-separated rows, with the manifest's
expectation and no assertion (for reviewing a new family's `fail`, `allow`
and `spurious` marks, and for tabulating a boundary family). -/
def observe (o : Options) (work : FilePath) : IO Unit := do
  let native : Option Rt.Native.Tools := if o.runNative then some { work } else none
  let manifests := if o.manifests.isEmpty then families else o.manifests
  IO.println "root\targs\tvalue\tfail\tspurious\tcfg\tlir\txv\txl\tnative"
  for path in manifests do
    let m ← Family.read path
    for f in m.fixtures do
      if !o.only.isEmpty && !o.only.contains f.name then continue
      for r in f.roots do
        if !o.roots.isEmpty && !o.roots.contains r.name then continue
        match ← compileRoot m f r with
        | .error e => IO.println s!"{r.name}\t-\t-\t-\t-\tdeclined {e.stage.name}: {e.code}"
        | .ok (cert, art) =>
          let c ← Levels.assemble r.name cert art
          let some root := c.art.roots.head? | continue
          let exe ← native.mapM fun nt => link nt s!"observe_{r.name.replace "." "_"}" c.art.object root.symbol
          for cs in r.cases do
            let noWord := cs.args.any (· ≥ limit)
            let mut cols : Array String := #[]
            for level in ["cfg", "lir", "xv", "xl"] do
              if noWord || (level == "cfg" && cs.leanFails) then cols := cols.push "·"
              else
                let (out, obs) ← Levels.runLevel c level cs.args (caseRegion cs) (caseBudget cs)
                let out := if out == "ok" then "" else ((failure out).getD out) ++ " "
                cols := cols.push s!"{out}{(obs.map Rt.renderObs).getD ""}".trimAscii.toString
            let n ← match exe with
              | none => pure "·"
              | some exe =>
                match ← Rt.Native.run exe { region := nativeRegion cs, stack := nativeStack cs, ty := root.ty } [cs.args] with
                | [l] => pure (if l.status == 0 then l.obs.getD s!"w{l.value}"
                    else s!"status {l.status}{if l.init then " (cx_init)" else ""}")
                | _ => pure "?"
            IO.println s!"{r.name}\t{cs.args}\t{cs.value}\t{cs.fail.getD ""}\t{if cs.spurious then "spurious" else ""}\t\
              {"\t".intercalate cols.toList}\t{n}"
            (← IO.getStdout).flush

def parseOptions : List String → Except String Options
  | [] => pure {}
  | "--native" :: rest => do return { (← parseOptions rest) with runNative := true }
  | "--work" :: d :: rest => do return { (← parseOptions rest) with work := some d }
  | "--only" :: n :: rest => do let o ← parseOptions rest; return { o with only := n :: o.only }
  | "--root" :: n :: rest => do let o ← parseOptions rest; return { o with roots := n :: o.roots }
  | "--no-machines" :: rest => do return { (← parseOptions rest) with machines := false }
  | "--progress" :: rest => do return { (← parseOptions rest) with progress := true }
  | "--survey" :: rest => do return { (← parseOptions rest) with survey := true }
  | "--dump" :: rest => do return { (← parseOptions rest) with dump := true }
  | "--observe" :: rest => do return { (← parseOptions rest) with observe := true }
  | "--exe" :: rest => do return { (← parseOptions rest) with exe := true }
  | arg :: rest =>
    if arg.startsWith "--" then throw s!"unknown argument {arg}"
    else do let o ← parseOptions rest; return { o with manifests := arg :: o.manifests }

/-- The large stack the big-step evaluators need (as `tests-src`). -/
def stackKb : Nat := IxCCTests.Src.Bench.deepStackKb

/-- Usage: `tests-corpus [MANIFEST…] [--native] [--work DIR] [--only FIXTURE]…
[--root ROOT]… [--no-machines] [--progress] [--exe] [--survey [--dump] | --observe]`. Without a manifest, every
registered family (`Corpus.families`). -/
def suiteMain (args : List String) : IO UInt32 := do
  -- re-run once with a large stack for the big-step evaluators
  if (← IO.getEnv "IXCC_CORPUS_CHILD").isNone then
    let self ← IO.appPath
    let env : Array (String × Option String) :=
      #[("LEAN_STACK_SIZE_KB", some (toString stackKb)), ("IXCC_CORPUS_CHILD", some "1")]
    let child ← IO.Process.spawn { cmd := self.toString, args := args.toArray, env := env }
    return ← child.wait
  let o ← match parseOptions args with
    | .ok o => pure o
    | .error e => IO.eprintln s!"tests-corpus: {e}"; return 2
  if o.survey then
    survey o
    return 0
  if o.observe then
    match o.work with
    | some work => IO.FS.createDirAll work; observe o work
    | none => IO.FS.withTempDir fun work => observe o work
    return 0
  let a ← IO.mkRef 0
  try
    match o.work with
    | some work => IO.FS.createDirAll work; suite a o work
    | none => IO.FS.withTempDir fun work => suite a o work
    IO.println s!"tests-corpus: {← a.get} assertions passed{if o.runNative then ", native runs agree" else ""}{← IxCCTests.Rt.Native.agreement}"
    return 0
  catch e =>
    IO.eprintln s!"tests-corpus: FAILED after {← a.get} assertions: {e}"
    return 1

end IxCCTests.Corpus
