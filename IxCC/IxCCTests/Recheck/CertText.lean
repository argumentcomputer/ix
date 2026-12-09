import IxCC.Cli
import IxCCTests.Corpus.Manifest

/-! # `tests-cert-text`: a certificate `compile` writes is one `check-cert` accepts

`ixcc compile` writes the producer's certificate file text, which the producer has read back
through the verifier's reader (`Cert.readBack`, `RcReplay.Cert.readBack`), and it runs
`check-cert`'s verifier (`Cli.checkText`: that reader with every text and decode limit, Stage A,
the replay) on that text before it writes anything. Two parts:

* **every root** of every committed corpus manifest (the nine registered families and `k1`,
  `ownership`, `phase2-arity`), of `fixtures/rc/budget` and of `fixtures/rc/deep`, under `--rc off`,
  `on` and `auto`: what `compile` computes (`Cli.compileText`) either declines, so nothing is
  written, or gives the text it writes; `check-cert`'s verifier, run again on that text, accepts it
  and gives the same object;
* **the depth limit** (`fixtures/rc/deep`): `deep240`'s plain-RC certificate nests 726 deep, past
  the certificate text's 512, so `ixcc compile --rc on` declines with the limit's reason and writes
  no object and no certificate, and `--rc auto` falls back to the immortal policy naming that
  reason and writes a certificate `check-cert` accepts; `deep168`'s nests 509 and compiles under
  every mode, and `check-cert` accepts each certificate written, through the command line;
* **data roots at the shaped level** (`dataRoots`, also run alone by `--data-roots`): a pair root
  and a pair-of-lists root compile under `--rc on --shape-only`, `--grounded` refuses a data root
  on its result type while the default level falls back to shaped, and the plain-RC shape check refuses the pair root at another parameter
  count and under an entry map that does not read it. -/

set_option autoImplicit false

namespace IxCCTests.Recheck.CertText

open IxCC IxCC.Recheck System Lean

def fail (r : IO.Ref Nat) (msg : String) : IO Unit := do
  r.modify (· + 1)
  IO.eprintln s!"FAIL {msg}"

def expect (r : IO.Ref Nat) (ok : Bool) (msg : String) : IO Unit := unless ok do fail r msg

/-- Every committed corpus manifest: the registered families and the unregistered ones. -/
def manifests : List FilePath :=
  IxCCTests.Corpus.families ++
    (["fixtures/ixon-v4/k1/corpus.json", "fixtures/ownership/corpus.json",
      "fixtures/corpus/phase2-arity/corpus.json"] : List FilePath)

/-- The RC inputs outside the manifests, by directory and roots. -/
def rcInputs : List (FilePath × List String) :=
  [("fixtures/rc/budget", ["IxCCTests.Own.Budget.fanUnder", "IxCCTests.Own.Budget.fanOver"]),
   ("fixtures/rc/deep", ["IxCCTests.Cert.Deep.deep240", "IxCCTests.Cert.Deep.deep168"])]

/-- One compile's input: a closure, its sidecar and the roots, as `ixcc compile` takes them. -/
structure Case where
  label : String
  closure : FilePath
  equations : FilePath
  roots : List String

def cases : IO (Array Case) := do
  let mut out := #[]
  for path in manifests do
    let m ← IxCCTests.Corpus.Family.read path
    let dir : FilePath := m.directory
    for f in m.fixtures do
      for r in f.roots do
        out := out.push { label := s!"{m.family}/{f.name}/{r.name}", closure := dir / f.closure.path
                          equations := dir / f.equations.path, roots := r.name :: r.together }
  for (dir, roots) in rcInputs do
    for root in roots do
      out := out.push { label := s!"{dir}/{root}", closure := dir / "anonymous.ixe"
                        equations := dir / "consumer.equations.json", roots := [root] }
  return out

/-- Ingress as `ixcc compile` runs it (`Cli.readInputs`, then `Recheck.ingress`). -/
def ingressOf (c : Case) : IO (Except Err Input) := do
  let bytes ← IO.FS.readBinFile c.closure
  let text ← IO.FS.readFile c.equations
  match Src.Hints.checkJsonText text >>= fun () => Json.parse text with
  | .error e => return .error { stage := .ingress, code := "hints", message := s!"{c.equations}: {e}" }
  | .ok json => return ingress bytes json c.roots

def modes : List (String × Cli.RcMode) := [("off", .off), ("on", .on), ("auto", .auto)]

/-- Counts: compiles, the certificates written and accepted again, declines. -/
structure Counts where
  roots : Nat := 0
  compiled : Nat := 0
  declined : Nat := 0
  ingressDeclined : Nat := 0

/-- **Every root**, under every mode: what `compile` writes, `check-cert` accepts. -/
def everyRoot (r : IO.Ref Nat) : IO Counts := do
  let mut n : Counts := {}
  for c in ← cases do
    n := { n with roots := n.roots + 1 }
    match ← ingressOf c with
    | .error _ => n := { n with ingressDeclined := n.ingressDeclined + 1 }
    | .ok inp =>
      let cfg := Config.forInput {} inp
      match checkFnParams cfg.names inp.program with
      | .error _ => n := { n with declined := n.declined + modes.length }
      | .ok () =>
        for (name, mode) in modes do
          match Cli.compileText mode cfg inp with
          | .error _ => n := { n with declined := n.declined + 1 }
          | .ok (text, _, a) =>
            n := { n with compiled := n.compiled + 1 }
            match Cli.checkText cfg inp text with
            | .ok (_, a') =>
              expect r (a'.object == a.object)
                s!"{c.label} --rc {name}: check-cert's verifier gives another object from the text compile writes"
            | .error e =>
              fail r s!"{c.label} --rc {name}: check-cert refuses the text compile writes: {e.render}"
  return n

/-- `ixcc` in process: the exit code. -/
def ixcc (args : List String) : IO UInt32 := IxCC.Cli.main args

/-- **The depth limit**, through the command line (in process) and `Cli`'s pure functions. -/
def depthLimit (r : IO.Ref Nat) (work : FilePath) : IO (Array String) := do
  let dir : FilePath := "fixtures/rc/deep"
  let base := [(dir / "anonymous.ixe").toString, "--equations", (dir / "consumer.equations.json").toString]
  let mut out := #[]
  let reason := "JSON nesting depth 728 exceeds maximum 512"
  -- deep240 under --rc on: declined with the limit's reason, nothing written
  let obj := work / "deep240.on.o"
  let cert := work / "deep240.on.cert"
  let code ← ixcc (["compile"] ++ base ++ ["--root", "IxCCTests.Cert.Deep.deep240", "--rc", "on",
    "--uncertified", "-o", obj.toString, "--emit-cert", cert.toString])
  expect r (code == 1) s!"deep240 --rc on: exit {code}, expected 1"
  expect r (!(← obj.pathExists) && !(← cert.pathExists)) "deep240 --rc on: an object or a certificate was written"
  let case240 : Case := { label := "deep240", closure := dir / "anonymous.ixe"
                          equations := dir / "consumer.equations.json", roots := ["IxCCTests.Cert.Deep.deep240"] }
  let .ok inp ← ingressOf case240 | do fail r "deep240: ingress refused"; return out
  let cfg := Config.forInput {} inp
  match Cli.compileText .on cfg inp with
  | .ok _ => fail r "deep240 --rc on: compiled"
  | .error e =>
    expect r (e.stage == .cert && e.code == "cert.parse" && e.message == reason)
      s!"deep240 --rc on: declined for another reason: {e.render}"
  out := out.push s!"deep240 --rc on: declined (exit 1, cert: cert.parse: {reason}), no object, no certificate"
  -- deep240 under --rc auto: the immortal fallback, naming the reason; its certificate accepted
  match Cli.produceText .auto cfg inp with
  | .ok (_, _, policy, _) =>
    expect r (policy == some s!"immortal (plain RC refused: cert: cert.parse: {reason})")
      s!"deep240 --rc auto: policy {policy}"
  | .error e => fail r s!"deep240 --rc auto: declined: {e.render}"
  let rows : List (String × String × String) :=
    [("deep240", "auto", "immortal"), ("deep240", "off", "zero RC"),
     ("deep168", "on", "plain RC"), ("deep168", "auto", "plain RC"), ("deep168", "off", "zero RC")]
  for (root, mode, what) in rows do
    let obj := work / s!"{root}.{mode}.o"
    let cert := work / s!"{root}.{mode}.cert"
    let rootArgs := ["--root", s!"IxCCTests.Cert.Deep.{root}"]
    let code ← ixcc (["compile"] ++ base ++ rootArgs ++ ["--no-opt", "--rc", mode, "--uncertified", "-o", obj.toString,
      "--emit-cert", cert.toString])
    expect r (code == 0) s!"{root} --rc {mode}: compile exit {code}"
    if code != 0 then continue
    let text ← IO.FS.readFile cert
    let depth := (Src.Hints.scanJson text).maxDepth
    let want := if root == "deep168" && mode != "off" then 509 else 8
    expect r (depth == want) s!"{root} --rc {mode}: the certificate nests {depth}, expected {want}"
    let code ← ixcc (["check-cert"] ++ base ++ rootArgs ++ ["--cert", cert.toString])
    expect r (code == 0) s!"{root} --rc {mode}: check-cert exit {code} on the certificate compile wrote"
    out := out.push s!"{root} --rc {mode}: {what}, certificate nesting {depth}, check-cert accepts it"
  return out

/-- `ixcc` in process: the exit code and everything written to standard output and error. -/
def ixccOut (args : List String) : IO (UInt32 × String) := do
  let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main args)
  pure (code, out)

/-- **Data roots at the shaped level** (plain RC): `deep168 : Nat → Nat × Nat` and
`sharedReverse : Nat → Nat → List Nat × List Nat` compile at `--shape-only` on the default
(`--opt`) route, `deep168` also on `--no-opt`; `--grounded` refuses a data root on its result
type and the default level falls back to shaped;
and the plain-RC shape check (`Compile.checkShapeRc`, `SrcShape.rcDataRootOk`) refuses the pair
root at another parameter count and under an entry map that does not read it. -/
def dataRoots (r : IO.Ref Nat) (work : FilePath) : IO (Array String) := do
  let mut out := #[]
  let deep : FilePath := "fixtures/rc/deep"
  let real : FilePath := "fixtures/rc/real-source"
  let shapedLine := "certification: shaped (HOOK (a) shape verified"
  let accepted : List (String × FilePath × String × List String) :=
    [("deep168 --opt", deep, "IxCCTests.Cert.Deep.deep168", []),
     ("deep168 --no-opt", deep, "IxCCTests.Cert.Deep.deep168", ["--no-opt"]),
     ("sharedReverse --opt", real, "IxCCTests.Own.H0.sharedReverse", [])]
  for (label, dir, root, extra) in accepted do
    let obj := work / s!"{label.replace " " "_"}.o"
    let (code, msg) ← ixccOut (["compile", (dir / "anonymous.ixe").toString, "--equations",
      (dir / "consumer.equations.json").toString, "--root", root, "--rc", "on", "--shape-only",
      "-o", obj.toString] ++ extra)
    expect r (code == 0 && (msg.splitOn shapedLine).length > 1)
      s!"{label} --rc on --shape-only: exit {code}, expected 0 and the shaped status line: {msg}"
    expect r (← obj.pathExists) s!"{label} --rc on --shape-only: no object written"
    out := out.push s!"{label} --rc on --shape-only: accepted, certification: shaped"
  let groundedLine := "certification: kernel-checked source, output conditional, data result ("
  for (label, extra) in [("--grounded", ["--grounded"]), ("default level", [])] do
    let obj := work / s!"deep168.{label.replace " " "_"}.o"
    let (code, msg) ← ixccOut (["compile", (deep / "anonymous.ixe").toString, "--equations",
      (deep / "consumer.equations.json").toString, "--root", "IxCCTests.Cert.Deep.deep168",
      "--rc", "on", "-o", obj.toString] ++ extra)
    expect r (code == 0 && (msg.splitOn groundedLine).length > 1 && (← obj.pathExists))
      s!"deep168 --rc on ({label}): exit {code}, expected 0 and the grounded status line: {msg}"
    out := out.push s!"deep168 --rc on ({label}): grounded by the data-result gate"
  -- a `List Nat` result whose canonical list facts the environment does not store: grounding
  -- refuses, so --grounded refuses and the default level falls back to shaped with a note
  let srArgs := ["compile", (real / "anonymous.ixe").toString, "--equations",
    (real / "consumer.equations.json").toString, "--root", "IxCCTests.Own.H0.sharedReverse",
    "--rc", "on"]
  let obj := work / "sharedReverse.grounded.o"
  let (code, msg) ← ixccOut (srArgs ++ ["--grounded", "-o", obj.toString])
  expect r (code == 1 && (msg.splitOn "resultType:").length > 1 && !(← obj.pathExists))
    s!"sharedReverse --rc on --grounded: exit {code}, expected 1 with a result-type refusal and no object: {msg}"
  out := out.push "sharedReverse --rc on --grounded: refused by the grounding checks, no object"
  let obj := work / "sharedReverse.default.o"
  let (code, msg) ← ixccOut (srArgs ++ ["-o", obj.toString])
  expect r (code == 0 && (msg.splitOn "grounding refused root 0's result type").length > 1 &&
      (msg.splitOn shapedLine).length > 1 && (← obj.pathExists))
    s!"sharedReverse --rc on (default level): exit {code}, expected 0, a note and the shaped status line: {msg}"
  out := out.push "sharedReverse --rc on (default level): falls back to shaped with a note"
  let case168 : Case := { label := "deep168", closure := deep / "anonymous.ixe"
                          equations := deep / "consumer.equations.json"
                          roots := ["IxCCTests.Cert.Deep.deep168"] }
  let .ok inp ← ingressOf case168 | do fail r "deep168: ingress refused"; return out
  let cfg := Config.forInput {} inp
  match RcReplay.produce cfg inp with
  | .error e => fail r s!"deep168: the plain-RC producer declines: {e.render}"
  | .ok (_, a) =>
    let sc := Compile.shapeCertOf a.front.src
    expect r (SrcShape.certOk a.front.src sc) "deep168: certOk refuses the shape certificate"
    expect r (!SrcShape.natRootOk a.front.src sc 0 1) "deep168: natRootOk accepts a pair root"
    expect r (SrcShape.rcDataRootOk a.front sc 0 1) "deep168: rcDataRootOk refuses the pair root"
    expect r (!SrcShape.treeRootOk a.front sc [] 0 1)
      "deep168: treeRootOk accepts the pair root under the empty entry map"
    expect r ((Compile.checkShapeRc a 1).isOk) "deep168: checkShapeRc refuses at 1 parameter"
    match Compile.checkShapeRc a 2 with
    | .ok _ => fail r "deep168: checkShapeRc accepts at 2 parameters"
    | .error e =>
      expect r (e.code == "shape.root") s!"deep168 at 2 parameters: refused for another reason: {e.render}"
    out := out.push "deep168: rcDataRootOk accepts at 1 parameter (natRootOk does not); \
      refused at 2 parameters (shape.root) and under the empty entry map"
  return out

def run (args : List String) : IO UInt32 := do
  let r ← IO.mkRef 0
  IO.println "tests-cert-text"
  if args == ["--data-roots"] then
    let lines ← IO.FS.withTempDir fun work => dataRoots r work
    for l in lines do IO.println s!"  {l}"
    let failures ← r.get
    IO.println s!"tests-cert-text --data-roots: {if failures == 0 then "ok" else s!"{failures} failures"}"
    return if failures == 0 then 0 else 1
  let lines ← IO.FS.withTempDir fun work => return (← depthLimit r work) ++ (← dataRoots r work)
  for l in lines do IO.println s!"  {l}"
  let t0 ← IO.monoMsNow
  let n ← everyRoot r
  IO.println s!"  every root: {n.roots} roots × {modes.length} modes; {n.compiled} compiles, each \
    certificate written accepted again by check-cert's verifier with the same object; {n.declined} \
    declined, {n.ingressDeclined} roots declined at ingress ({(← IO.monoMsNow) - t0} ms)"
  let failures ← r.get
  if failures == 0 then
    IO.println "tests-cert-text: ok"
    return 0
  else
    IO.println s!"tests-cert-text: {failures} failures"
    return 1

end IxCCTests.Recheck.CertText
