import IxCC.Cli
import IxCCTests.Corpus.Manifest

/-! # `tests-cert-text`: a certificate `compile` writes is one `check-cert` accepts

`ixcc compile` writes the producer's certificate file text, which the producer has read back
through the verifier's reader (`Cert.readBack`, `RcReplay.Cert.readBack`), and it runs
`check-cert`'s verifier (`Cli.checkText`: that reader with every text and decode limit, Stage A,
the replay) on that text before it writes anything. Three parts:

* **every root** of every committed corpus manifest (the nine registered families and `k1`,
  `ownership`, `phase2-arity`), of `fixtures/rc/budget` and of `fixtures/rc/deep`, under `--rc off`,
  `on` and `auto`: what `compile` computes (`Cli.compileText`) either declines, so nothing is
  written, or gives the text it writes; `check-cert`'s verifier, run again on that text, accepts it
  and gives the same object;
* **the depth limit** (`fixtures/rc/deep`): `deep240`'s ownership code nests past the certificate
  text's 512 (`deep168`'s past `JsonFlat.flatAbove`), so the certificate holds it flat
  (`RcReplay.Cert.toText`), within the limit; both compile under every mode (`--rc auto` on plain
  RC), the reader reads back the code written, and `check-cert` accepts each certificate written,
  through the command line;
* **the flat form's reader** on hostile input (`JsonFlat.expand`, `RcReplay.Cert.ofText`): what
  `compact` writes is read back; tokens that are not one value, malformed headers and a value
  nested past the bound (for a certificate, `RcReplay.ownJsonDepth`) are refused. -/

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

/-- A text holds the flat form of an ownership code (`JsonFlat.tag`). -/
def isFlat (text : String) : Bool := (text.splitOn s!"\"{JsonFlat.tag}\"").length > 1

/-- **The depth limit**, through the command line (in process) and `Cli`'s pure functions.
`deep240`'s ownership code nests 726 deep and `deep168`'s 509: past `JsonFlat.flatAbove`, so the
certificate holds it flat (`RcReplay.Cert.toText`) and the text stays within the reader's 512;
both compile under every mode, and `check-cert` accepts each certificate written. -/
def depthLimit (r : IO.Ref Nat) (work : FilePath) : IO (Array String) := do
  let dir : FilePath := "fixtures/rc/deep"
  let base := [(dir / "anonymous.ixe").toString, "--equations", (dir / "consumer.equations.json").toString]
  let mut out := #[]
  let case240 : Case := { label := "deep240", closure := dir / "anonymous.ixe"
                          equations := dir / "consumer.equations.json", roots := ["IxCCTests.Cert.Deep.deep240"] }
  let .ok inp ← ingressOf case240 | do fail r "deep240: ingress refused"; return out
  let cfg := Config.forInput {} inp
  -- deep240 under --rc auto: plain RC, no longer the immortal fallback
  match Cli.produceText .auto cfg inp with
  | .ok (_, _, policy, _) => expect r (policy == some "plain-rc") s!"deep240 --rc auto: policy {policy}"
  | .error e => fail r s!"deep240 --rc auto: declined: {e.render}"
  -- the ownership code read back from its flat form is the one written
  match Cli.compileText .on cfg inp with
  | .ok (text, _, _) =>
    match RcReplay.Cert.ofText text with
    | .ok cert =>
      let nested := (Src.Hints.scanJson cert.own.compress).maxDepth
      expect r (nested > Src.Hints.maxJsonDepth)
        s!"deep240 --rc on: the ownership code read back nests {nested}, expected past {Src.Hints.maxJsonDepth}"
      expect r (RcReplay.Cert.toText cert ++ "\n" == text) "deep240 --rc on: the certificate read back is not written back to its text"
    | .error e => fail r s!"deep240 --rc on: the reader refuses the text: {e}"
  | .error e => fail r s!"deep240 --rc on: declined: {e.render}"
  let rows : List (String × String × String) :=
    [("deep240", "on", "plain RC"), ("deep240", "auto", "plain RC"), ("deep240", "off", "zero RC"),
     ("deep168", "on", "plain RC"), ("deep168", "auto", "plain RC"), ("deep168", "off", "zero RC")]
  for (root, mode, what) in rows do
    let obj := work / s!"{root}.{mode}.o"
    let cert := work / s!"{root}.{mode}.cert"
    let rootArgs := ["--root", s!"IxCCTests.Cert.Deep.{root}"]
    let code ← ixcc (["compile"] ++ base ++ rootArgs ++ ["--rc", mode, "-o", obj.toString,
      "--emit-cert", cert.toString])
    expect r (code == 0) s!"{root} --rc {mode}: compile exit {code}"
    if code != 0 then continue
    let text ← IO.FS.readFile cert
    let depth := (Src.Hints.scanJson text).maxDepth
    let flat := mode != "off"
    expect r (isFlat text == flat) s!"{root} --rc {mode}: flat ownership code {isFlat text}, expected {flat}"
    expect r (if flat then depth ≤ 16 else depth == 8)
      s!"{root} --rc {mode}: the certificate nests {depth}, expected {if flat then "at most 16" else "8"}"
    let code ← ixcc (["check-cert"] ++ base ++ rootArgs ++ ["--cert", cert.toString])
    expect r (code == 0) s!"{root} --rc {mode}: check-cert exit {code} on the certificate compile wrote"
    out := out.push s!"{root} --rc {mode}: {what}, certificate nesting {depth}{if flat then " (ownership code flat)" else ""}, \
      check-cert accepts it"
  return out

/-- A chain `[[…[0]…]]` of `n` arrays. -/
def chain (n : Nat) : Json := Id.run do
  let mut j : Json := toJson (0 : Nat)
  for _ in [:n] do j := .arr #[j]
  return j

/-- **The flat form's reader** (`JsonFlat.expand`, `RcReplay.Cert.ofText`) on hostile input: it
reads back what `compact` writes, and refuses tokens that are not one value, a malformed header,
and a value nested past its bound, in the reader and through `check-cert`'s reader. -/
def flatForm (r : IO.Ref Nat) : IO (Array String) := do
  let mut out := #[]
  let flatOf (toks : Array Json) : Json := .arr #[.str JsonFlat.tag, .arr toks]
  -- a value past `flatAbove` is written flat and read back the same
  let deep := Json.arr #[.str "x", chain 5000, .null, toJson (7 : Nat), .arr #[]]
  let written := JsonFlat.compact deep
  expect r ((Src.Hints.scanJson written.compress).maxDepth ≤ 4) "compact: a deep value is not written flat"
  match JsonFlat.expand written 6000 with
  | .ok back => expect r (back.compress == deep.compress) "expand: the value read back differs"
  | .error e => fail r s!"expand refuses compact's output: {e}"
  -- a value within it is written as is
  let shallow := chain 200
  expect r (JsonFlat.compact shallow == shallow) "compact: a value within flatAbove is not written as is"
  -- refusals
  let refused : List (String × Json × String) :=
    [("past the bound", written, "json-flat: a value nested deeper than 4000"),
     ("tokens after the value", flatOf #[.null, .null], "json-flat: tokens after the value"),
     ("missing elements", flatOf #[JsonFlat.header 2, .null], "json-flat: an array is missing elements"),
     ("no value", flatOf #[], "json-flat: no value"),
     ("header [1, 2]", flatOf #[.arr #[toJson (1 : Nat), toJson (2 : Nat)]], "json-flat: an array token is not a header [k]"),
     ("header []", flatOf #[.arr #[]], "json-flat: an array token is not a header [k]")]
  for (label, j, reason) in refused do
    let bound := if label == "past the bound" then 4000 else 6000
    match JsonFlat.expand j bound with
    | .ok _ => fail r s!"expand accepts {label}"
    | .error e => expect r (e == reason) s!"expand refuses {label} with {e}, expected {reason}"
  expect r (!(JsonFlat.expand (flatOf #[.arr #[.str "a"]]) 10).isOk) "expand accepts the header [\"a\"]"
  out := out.push s!"flat form: a 5,000-deep value written flat and read back; {refused.length + 1} hostile token lists refused"
  -- the certificate reader: an ownership code read back past `ownJsonDepth` is refused
  let base := CertJson.cert ({} : Recheck.Cert)
  let text (own : Json) : String := (Json.arr #[.str "ixcc/rc-cert/2", base, own]).compress
  let past := JsonFlat.compact (chain (RcReplay.ownJsonDepth + 1))
  match RcReplay.Cert.ofText (text past) with
  | .ok _ => fail r "Cert.ofText accepts an ownership code nested past ownJsonDepth"
  | .error e =>
    expect r (e == s!"json-flat: a value nested deeper than {RcReplay.ownJsonDepth}")
      s!"Cert.ofText refuses a code past ownJsonDepth with {e}"
  match RcReplay.Cert.ofText (text (JsonFlat.compact (chain (RcReplay.ownJsonDepth - 1)))) with
  | .ok c =>
    expect r (c.own.compress == (chain (RcReplay.ownJsonDepth - 1)).compress)
      "Cert.ofText reads another ownership code"
  | .error e => fail r s!"Cert.ofText refuses an ownership code within ownJsonDepth: {e}"
  out := out.push s!"certificate reader: an ownership code {RcReplay.ownJsonDepth + 1} deep refused, \
    {RcReplay.ownJsonDepth - 1} deep read back"
  return out

def run : IO UInt32 := do
  let r ← IO.mkRef 0
  IO.println "tests-cert-text"
  let lines ← IO.FS.withTempDir fun work => depthLimit r work
  for l in lines do IO.println s!"  {l}"
  for l in ← flatForm r do IO.println s!"  {l}"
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
