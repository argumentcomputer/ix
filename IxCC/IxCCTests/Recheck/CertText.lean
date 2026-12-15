import IxCC.Cli
import IxCCTests.Corpus.Manifest

/-! # `tests-cert-text`: a certificate `compile` writes is one `check-cert` accepts

`ixcc compile` writes the producer's certificate file, which the producer has read back through
the verifier's reader (`Cert.readBack`, `RcReplay.Cert.readBack`), and it runs `check-cert`'s
verifier (`Cli.checkCert`: that reader with every decode limit, Stage A, the replay) on that file
before it writes anything. Two parts:

* **every root** of every committed corpus manifest (the nine registered families and `k1`,
  `ownership`, `phase2-arity`), of `fixtures/rc/budget` and of `fixtures/rc/deep`, under `--rc off`,
  `on` and `auto`: what `compile` computes (`Cli.compileCert`) either declines, so nothing is
  written, or gives the file it writes; that file reads back (`RouteCert.ofBytes`) as a certificate
  that re-encodes to the same bytes, and `check-cert`'s verifier, run again on it, accepts it and
  gives the same object;
* **certificate depth** (`fixtures/rc/deep`): both roots compile under every mode, plain RC under
  `on` and `auto`; each certificate file written reads back and re-encodes to the same bytes, and
  `check-cert` accepts it, through the command line;
* **data roots at the shaped level** (`dataRoots`, also run alone by `--data-roots`): a pair root
  and a pair-of-lists root compile under `--rc on --shape-only`, `--grounded` refuses a data root
  on its result type (the default level likewise, naming `--shape-only`), and the plain-RC shape check refuses the pair root at another parameter
  count and under an entry map that does not read it.
* **the default level** (`defaultLevel`): under each default option variant (`defaultVariants`), a
  run that exits 0 states the grounded level on its first certification line (`defaultVerdictOk`);
  `--stdin -o` is a usage refusal; `--exe --no-embed-cert` leads with the certificate it does not
  carry; `check-cert` states that it re-ran the replay only. The plain run checks a
  sample (`defaultSample`: a corpus root, a plain-RC root, the pair data root, an array root and
  two word roots); `--default-level` runs the full sweep over every root above, the bench array
  and pair roots and the word roots (`defaultRoots`): the pre-merge and pre-release check. -/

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

/-- Ingress as `ixcc compile` runs it (`Cli.readInputs`, then `Recheck.ingress`), memoizing
`defaultModeCheck` per closure path so multi-root `.ixe` files check modes once. -/
def ingressOf (c : Case)
    (mcCache : IO.Ref (Std.HashMap FilePath IxCC.Src.KernelFront.ModeCheckHook)) :
    IO (Except Err Input) := do
  let bytes ← IO.FS.readBinFile c.closure
  let text ← IO.FS.readFile c.equations
  let mcHook ← match (← mcCache.get)[c.closure]? with
    | some h => pure h
    | none =>
      let h : IxCC.Src.KernelFront.ModeCheckHook :=
        match (IxCC.Ixon.V3.decodeAnonymousEnv bytes).bind fun env =>
            (IxCC.Src.KernelFront.accept env IxCC.Src.KernelFront.defaultLimits).mapError fun _ => "" with
        | .ok acc =>
          let res := IxCC.Src.KernelFront.defaultModeCheck acc
          fun _ => res
        | .error _ => IxCC.Src.KernelFront.defaultModeCheck
      mcCache.modify (·.insert c.closure h)
      pure h
  match Src.Hints.checkJsonText text >>= fun () => Json.parse text with
  | .error e => return .error { stage := .ingress, code := "hints", message := s!"{c.equations}: {e}" }
  | .ok json => return ingress bytes json c.roots (modeCheck := mcHook)

def modes : List (String × Cli.RcMode) := [("off", .off), ("on", .on), ("auto", .auto)]

/-- Whether a certificate file reads back (`RouteCert.ofBytes`) and re-encodes to the same bytes. -/
def reencodes (certBytes : ByteArray) : Bool :=
  match RouteCert.ofBytes certBytes with
  | .ok rc => rc.toBytes == certBytes
  | .error _ => false

/-- Counts: compiles, the certificates written and accepted again, declines. -/
structure Counts where
  roots : Nat := 0
  compiled : Nat := 0
  declined : Nat := 0
  ingressDeclined : Nat := 0

/-- **Every root**, under every mode: what `compile` writes, `check-cert` accepts. -/
def everyRoot (r : IO.Ref Nat) : IO Counts := do
  let mcCache ← IO.mkRef ({} : Std.HashMap FilePath IxCC.Src.KernelFront.ModeCheckHook)
  let mut n : Counts := {}
  for c in ← cases do
    n := { n with roots := n.roots + 1 }
    match ← ingressOf c mcCache with
    | .error _ => n := { n with ingressDeclined := n.ingressDeclined + 1 }
    | .ok inp =>
      let cfg := Config.forInput {} inp
      match checkFnParams cfg.names inp.program with
      | .error _ => n := { n with declined := n.declined + modes.length }
      | .ok () =>
        for (name, mode) in modes do
          match Cli.compileCert mode cfg inp with
          | .error _ => n := { n with declined := n.declined + 1 }
          | .ok (certBytes, _, a) =>
            n := { n with compiled := n.compiled + 1 }
            expect r (reencodes certBytes)
              s!"{c.label} --rc {name}: the file compile writes does not re-encode to itself"
            match Cli.checkCert cfg inp certBytes with
            | .ok (_, a') =>
              expect r (a'.object == a.object)
                s!"{c.label} --rc {name}: check-cert's verifier gives another object from the file compile writes"
            | .error e =>
              fail r s!"{c.label} --rc {name}: check-cert refuses the file compile writes: {e.render}"
  return n

/-- `ixcc` in process: the exit code. -/
def ixcc (args : List String) : IO UInt32 := IxCC.Cli.main args

/-- **Certificate depth**, through the command line (in process): every root of `rc/deep`
compiles under every mode, plain RC under `on` and `auto`, and each certificate file written reads
back and re-encodes to the same bytes. -/
def depthLimit (r : IO.Ref Nat) (work : FilePath) : IO (Array String) := do
  let dir : FilePath := "fixtures/rc/deep"
  let base := [(dir / "anonymous.ixe").toString, "--equations", (dir / "consumer.equations.json").toString]
  let mut out := #[]
  let rows : List (String × String × String) :=
    [("deep240", "on", "plain RC"), ("deep240", "auto", "plain RC"), ("deep240", "off", "zero RC"),
     ("deep168", "on", "plain RC"), ("deep168", "auto", "plain RC"), ("deep168", "off", "zero RC")]
  for (root, mode, what) in rows do
    let obj := work / s!"{root}.{mode}.o"
    let cert := work / s!"{root}.{mode}.cert"
    let rootArgs := ["--root", s!"IxCCTests.Cert.Deep.{root}"]
    let (text, code) ← IO.FS.withIsolatedStreams (ixcc (["compile"] ++ base ++ rootArgs ++
      ["--no-opt", "--rc", mode, "--uncertified", "--stats", "-o", obj.toString, "--emit-cert", cert.toString]))
    expect r (code == 0) s!"{root} --rc {mode}: compile exit {code}"
    if code != 0 then continue
    if mode == "auto" then
      expect r ((text.splitOn "rc policy: plain-rc").length > 1)
        s!"{root} --rc auto: not compiled under plain RC"
    let certBytes ← IO.FS.readBinFile cert
    expect r (reencodes certBytes) s!"{root} --rc {mode}: the certificate file does not re-encode to itself"
    let code ← ixcc (["check-cert"] ++ base ++ rootArgs ++ ["--cert", cert.toString])
    expect r (code == 0) s!"{root} --rc {mode}: check-cert exit {code} on the certificate compile wrote"
    out := out.push s!"{root} --rc {mode}: {what}, certificate of {certBytes.size} bytes re-encodes to itself, check-cert accepts it"
  return out

/-- `ixcc` in process: the exit code and everything written to standard output and error. -/
def ixccOut (args : List String) : IO (UInt32 × String) := do
  let (out, code) ← IO.FS.withIsolatedStreams (IxCC.Cli.main args)
  pure (code, out)

/-- **Data roots at the shaped level** (plain RC): `deep168 : Nat → Nat × Nat` and
`sharedReverse : Nat → Nat → List Nat × List Nat` compile at `--shape-only` on the default
(`--opt`) route, `deep168` also on `--no-opt`; `--grounded` refuses a data root on its result
type, and so does the default level, naming `--shape-only` (never a lower level on its own);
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
  let groundedLine := "certification: grounded, data result ("
  for (label, extra) in [("--grounded", ["--grounded"]), ("default level", [])] do
    let obj := work / s!"deep168.{label.replace " " "_"}.o"
    let (code, msg) ← ixccOut (["compile", (deep / "anonymous.ixe").toString, "--equations",
      (deep / "consumer.equations.json").toString, "--root", "IxCCTests.Cert.Deep.deep168",
      "--rc", "on", "-o", obj.toString] ++ extra)
    expect r (code == 0 && (msg.splitOn groundedLine).length > 1 && (← obj.pathExists))
      s!"deep168 --rc on ({label}): exit {code}, expected 0 and the grounded status line: {msg}"
    out := out.push s!"deep168 --rc on ({label}): grounded by the data-result gate"
  -- a `List Nat` result whose canonical list facts the environment does not store: grounding
  -- refuses, so the default level and --grounded both refuse it, naming --shape-only, which
  -- accepts it above
  let srArgs := ["compile", (real / "anonymous.ixe").toString, "--equations",
    (real / "consumer.equations.json").toString, "--root", "IxCCTests.Own.H0.sharedReverse",
    "--rc", "on"]
  for (label, extra) in [("--grounded", ["--grounded"]), ("default level", [])] do
    let obj := work / s!"sharedReverse.{label.replace " " "_"}.o"
    let (code, msg) ← ixccOut (srArgs ++ extra ++ ["-o", obj.toString])
    expect r (code == 1 && (msg.splitOn "resultType:").length > 1 &&
        (msg.splitOn Cli.shapeOnlyHint).length > 1 && (msg.splitOn "certification:").length == 1 &&
        !(← obj.pathExists))
      s!"sharedReverse --rc on ({label}): exit {code}, expected 1 with a result-type refusal naming \
        --shape-only and no object: {msg}"
    out := out.push s!"sharedReverse --rc on ({label}): refused by the grounding checks naming \
      --shape-only, no object"
  let case168 : Case := { label := "deep168", closure := deep / "anonymous.ixe"
                          equations := deep / "consumer.equations.json"
                          roots := ["IxCCTests.Cert.Deep.deep168"] }
  let mcCache ← IO.mkRef ({} : Std.HashMap FilePath IxCC.Src.KernelFront.ModeCheckHook)
  let .ok inp ← ingressOf case168 mcCache | do fail r "deep168: ingress refused"; return out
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

/-- The first `certification:` line of a run's output. -/
def firstCertLine (out : String) : Option String :=
  (out.splitOn "\n").find? (·.startsWith "certification:")

/-- **The default-level rule**: a run at the default level that exits 0 states the grounded level
first (`certification: grounded…`), which is trap-free, so the line never says `trap-allowing`;
`noEmbed` runs instead lead with `certification: none carried (--no-embed-cert)`. A nonzero exit
is a refusal and passes. -/
def defaultVerdictOk (noEmbed : Bool) (code : UInt32) (out : String) : Bool :=
  code != 0 ||
    match firstCertLine out with
    | some l =>
      if noEmbed then l.startsWith "certification: none carried (--no-embed-cert): "
      else l.startsWith "certification: grounded" && (l.splitOn "trap-allowing").length == 1
    | none => false

#guard defaultVerdictOk false 1 "certification: replay-only (…)"
#guard defaultVerdictOk false 0 "x\ncertification: grounded (…)\nrequires: x86_64-base"
#guard !defaultVerdictOk false 0 "x\ncertification: grounded, trap-allowing (…)\nrequires: x86_64-base"
#guard !defaultVerdictOk false 0 "certification: replay-only (shape and grounding NOT enforced)"
#guard !defaultVerdictOk false 0 "certification: shaped (HOOK (a) shape verified)"
#guard !defaultVerdictOk false 0 "certification: kernel-checked source, output conditional, data result"
#guard !defaultVerdictOk false 0 "requires: x86_64-base"
#guard !defaultVerdictOk true 0 "certification: grounded (…)"
#guard defaultVerdictOk true 0
  (Cli.qualifyNoEmbed true "certification: kernel-checked source, output unproved (…)")
#guard (Cli.groundedOutputRefusal .grounded true false).map (·.code) == some "level.data-unread"
#guard (Cli.groundedOutputRefusal .grounded true true).isNone
#guard (Cli.groundedOutputRefusal .grounded false false).isNone
#guard (Cli.groundedOutputRefusal .shaped true false).isNone
#guard (Cli.groundedOutputRefusal .replayOnly true false).isNone

/-- The roots the default-level rule is enforced over: every case of `cases`, the bench array and
pair roots, and the fixed-width word roots, whose parameters are words. -/
def defaultRoots : IO (Array Case) := do
  let arrays : FilePath := "fixtures/ixon-v4/bench-arrays"
  let pairs : FilePath := "fixtures/ixon-v4/bench-pairs"
  let words : FilePath := "fixtures/ixon-v4/src-words"
  let extra : List (FilePath × FilePath × String) :=
    (["Blake3Bench.mkInput", "entry", "Blake3Bench.sched0", "Blake3Bench.iv"].map fun r =>
      (arrays / "blake3.ixe", arrays / "blake3.equations.json", r)) ++
    (["ArrayQsortBench.mkArray", "entry"].map fun r =>
      (arrays / "array-qsort.ixe", arrays / "array-qsort.equations.json", r)) ++
    [(pairs / "const_fold.ixe", pairs / "const_fold.equations.json", "entry")] ++
    (["Words.u8", "Words.u16", "Words.u32", "Words.u64"].map fun r =>
      (words / "words.ixe", words / "words.equations.json", r))
  return (← cases) ++ extra.toArray.map fun (c, e, r) =>
    { label := s!"{c}/{r}", closure := c, equations := e, roots := [r] }

/-- A representative sample of `defaultRoots`: the first corpus root, the last (plain-RC) input
root, the pair data root, an array root and the narrowest and widest word roots. -/
def defaultSample : IO (Array Case) := do
  let all ← defaultRoots
  let cs ← cases
  let pick := fun (l : String) => all.filter (·.label == l)
  return cs.extract 0 1 ++ cs.extract (cs.size - 1) cs.size ++
    pick "fixtures/ixon-v4/bench-pairs/const_fold.ixe/entry" ++
    pick "fixtures/ixon-v4/bench-arrays/blake3.ixe/Blake3Bench.mkInput" ++
    pick "fixtures/ixon-v4/src-words/words.ixe/Words.u8" ++
    pick "fixtures/ixon-v4/src-words/words.ixe/Words.u64"

/-- The option variants a default-level compile takes: the object under each `--rc`, and the
executable under the default `--rc`. -/
def defaultVariants (work : FilePath) : List (String × List String) :=
  [("-o", ["-o", (work / "d.o").toString]),
   ("--rc on -o", ["--rc", "on", "-o", (work / "d.o").toString]),
   ("--rc off -o", ["--rc", "off", "-o", (work / "d.o").toString]),
   ("--exe", ["--exe", (work / "d.exe").toString])]

/-- **No default-level compile exits 0 below the grounded level**, over `roots` and
`defaultVariants`, plus a `--stdin` object (a usage refusal) and an `--exe --no-embed-cert` build
(which leads with the certificate it does not carry). -/
def defaultLevel (roots : Array Case) (r : IO.Ref Nat) (work : FilePath) : IO (Array String) := do
  let mut accepted := 0
  let mut refused := 0
  for c in roots do
    let rootArgs := c.roots.flatMap fun x => ["--root", x]
    for (name, args) in defaultVariants work do
      let (code, out) ← ixccOut (["compile", c.closure.toString, "--equations", c.equations.toString]
        ++ rootArgs ++ args)
      expect r (defaultVerdictOk false code out)
        s!"{c.label} {name}: exit 0 at the default level without a grounded first certification \
          line: {firstCertLine out}"
      if code == 0 then accepted := accepted + 1 else refused := refused + 1
      let why := (firstCertLine out).getD (((out.splitOn "\n").filter (· != "")).getLastD "")
      IO.println s!"  run {c.label} {name}: exit {code}: {why.take 240}"
  let (sCode, sOut) ← ixccOut ["compile", "fixtures/stdin/xor.ixe", "--root",
    "entry=40e444b54ffbecd5276f1cd5e62aa67be785e5869f8dec193fbc25e71109754f", "--stdin", "-o",
    (work / "xor.o").toString]
  expect r (sCode == 2 && (firstCertLine sOut).isNone)
    s!"--stdin -o: exit {sCode}, expected the usage refusal (2) and no certification line: {sOut}"
  let words : FilePath := "fixtures/ixon-v4/src-words"
  let (nCode, nOut) ← ixccOut ["compile", (words / "words.ixe").toString, "--equations",
    (words / "words.equations.json").toString, "--root", "Words.u8", "--exe",
    (work / "n.exe").toString, "--no-embed-cert"]
  expect r (nCode == 0 && defaultVerdictOk true nCode nOut &&
      ((firstCertLine nOut).getD "").startsWith
        "certification: none carried (--no-embed-cert): the executable carries no certificate")
    s!"Words.u8 --exe --no-embed-cert: exit {nCode}, first certification line {firstCertLine nOut}"
  let wArgs := [(words / "words.ixe").toString, "--equations", (words / "words.equations.json").toString,
    "--root", "Words.u8"]
  let cert := work / "w.cert"
  let (wCode, _) ← ixccOut (["compile"] ++ wArgs ++ ["-o", (work / "w.o").toString, "--emit-cert", cert.toString])
  let (cCode, cOut) ← ixccOut (["check-cert"] ++ wArgs ++ ["--cert", cert.toString])
  expect r (wCode == 0 && cCode == 0 && firstCertLine cOut == some Cli.checkCertStatusLine)
    s!"check-cert Words.u8: exit {wCode}/{cCode}, first certification line {firstCertLine cOut}"
  return #[s!"default level ({roots.size} roots): {accepted} runs exit 0, each first stating the \
    grounded level; \
    {refused} refused; --stdin -o refused as usage; --no-embed-cert leads with 'none carried'"]

def run (args : List String) : IO UInt32 := do
  let r ← IO.mkRef 0
  IO.println "tests-cert-text"
  if args == ["--default-level"] then
    let roots ← defaultRoots
    let lines ← IO.FS.withTempDir fun work => defaultLevel roots r work
    for l in lines do IO.println s!"  {l}"
    let failures ← r.get
    IO.println s!"tests-cert-text --default-level: {if failures == 0 then "ok" else s!"{failures} failures"}"
    return if failures == 0 then 0 else 1
  if args == ["--data-roots"] || args == ["--depth"] then
    let lines ← IO.FS.withTempDir fun work =>
      if args == ["--depth"] then depthLimit r work else dataRoots r work
    for l in lines do IO.println s!"  {l}"
    let failures ← r.get
    IO.println s!"tests-cert-text {" ".intercalate args}: {if failures == 0 then "ok" else s!"{failures} failures"}"
    return if failures == 0 then 0 else 1
  let lines ← IO.FS.withTempDir fun work =>
    return (← depthLimit r work) ++ (← dataRoots r work) ++ (← defaultLevel (← defaultSample) r work)
  let sample ← defaultSample
  expect r (sample.size == 6) s!"the default-level sample names 6 roots, found {sample.size}"
  for l in lines do IO.println s!"  {l}"
  let t0 ← IO.monoMsNow
  let n ← everyRoot r
  IO.println s!"  every root: {n.roots} roots × {modes.length} modes; {n.compiled} compiles, each \
    certificate file written re-encoding to itself and accepted again by check-cert's verifier with \
    the same object; {n.declined} \
    declined, {n.ingressDeclined} roots declined at ingress ({(← IO.monoMsNow) - t0} ms)"
  let failures ← r.get
  if failures == 0 then
    IO.println "tests-cert-text: ok"
    return 0
  else
    IO.println s!"tests-cert-text: {failures} failures"
    return 1

end IxCCTests.Recheck.CertText
