import IxCCTests.Corpus.Manifest
import IxCCTests.Support.Rng
import IxCC.Tools.Census
import IxCC.Tools.SourceScan
import IxCC.Recheck.Produce

/-! The corpus builder: `lake exe corpus`.

* **`rebuild`** (manual; needs ix and Lean): for each fixture of a family,
  compile the anonymous closure of its roots and the named twin with the
  pinned ix (`ix compile --equations`), check that their equation lists
  agree, resolve every root, definition and equation name to its content
  address with `ix addr-of` against the twin, write the address-resolved
  sidecar (`ixcc/k1-equations/1`) and the admission census, draw the
  generated cases from their seeds, run every case through Lean 4.34's
  interpreter (`lean --run`), check the independent constants, and rewrite
  the manifest's derived fields, among them `ix --version` (the producer is
  this repository's ix; no binary is named). Every
  closure must be role-bound. This replaces an earlier shell script, whose
  commands it runs.
* **`check`** (offline; no ix, no Lean unless `--interpret`): verify every
  frozen file against the manifest (hashes and sizes, every closure
  role-bound, the sidecar's roots,
  addresses and counts, the census reproduced byte for byte from the
  closure), re-ingress every root, regenerate the generated arguments from
  their seeds, check each case's shape and constants, and scan the sources
  for forbidden constructs. With `--interpret`, also re-run the interpreter
  and compare its output with the recorded values. -/

namespace IxCCTests.Corpus

open Lean System IxCC.Tools.Check
open IxCCTests.Support (RngM Rng)

structure Tools where
  ix : Option FilePath := none
  /-- Directories prepended to `PATH` for ix (it asks `lake env` for
  `LEAN_PATH` and `lean` for the sysroot). -/
  ixPath : List String := []
  lean : String := "lean"
  work : FilePath := "plans/corpus/work"

/-- Run a process; its exit code, standard output and standard error. -/
def proc (cmd : String) (args : Array String) (cwd : Option FilePath := none)
    (path : List String := []) (stdin : Option String := none) : IO (UInt32 × String × String) := do
  let env ← if path.isEmpty then pure #[] else do
    let old := (← IO.getEnv "PATH").getD ""
    pure #[("PATH", some (":".intercalate (path ++ [old])))]
  let out ← IO.Process.output { cmd, args, cwd, env } stdin
  return (out.exitCode, out.stdout, out.stderr)

def mustRun (label cmd : String) (args : Array String) (cwd : Option FilePath := none)
    (path : List String := []) (stdin : Option String := none) (log : Option FilePath := none) :
    IO String := do
  let (code, out, err) ← proc cmd args cwd path stdin
  if let some l := log then IO.FS.writeFile l (out ++ err)
  unless code == 0 do
    throw (IO.userError s!"{label}: `{cmd} {" ".intercalate args.toList}` exited {code}\n{String.ofList (err.toList.reverse.take 2000).reverse}")
  return out

/-! ## Cases -/

/-- The arguments a root's generator draws. -/
def Gen.draw (g : Gen) : List (List Nat) :=
  let draw : RngM (List (List Nat)) := (List.range g.count).mapM fun _ =>
    g.ranges.mapM fun (lo, hi) => RngM.range lo hi
  (draw.run (Rng.ofSeed (UInt64.ofNat g.seed))).1

/-- The hand-written cases, then the generated ones (values to be filled). -/
def Root.withGenerated (r : Root) : Root :=
  let hand := r.cases.filter (!·.generated)
  let gen := match r.gen with
    | some g => g.draw.map fun args =>
        let old := r.cases.find? fun c => c.generated && c.args == args
        { args, generated := true, value := (old.map (·.value)).getD "" }
    | none => []
  { r with cases := hand ++ gen }

/-- Whether the interpreter runs a case: not when an argument has no word
(the compiled root must return status 3 before it runs, and the source
program may not terminate in reasonable time on such an argument), and not
on a `trap` case (no well-typed argument reaches a trap; the driver passes
a word where the source has no value). -/
def Case.interpreted (c : Case) : Bool := !c.args.any (· ≥ limit) && c.fail != some "trap" && !c.leanFails

/-- The value recorded for a case the interpreter does not run. -/
def noWord : String := "-"

/-- The interpreter's output on every case of a fixture, in order (`noWord`
for the cases it does not run). -/
def interpret (t : Tools) (m : Family) (f : Fixture) (work : FilePath) : IO (List (List String)) := do
  let cwd : FilePath := m.sourceRoot
  if f.protocol == "args" then
    f.roots.mapM fun r => r.cases.mapM fun c => do
      if !c.interpreted then return noWord
      let out ← mustRun s!"{f.name} {r.name} {c.args}" t.lean
        (#["-Dlinter.all=false", "--run", f.source.path] ++ (c.args.map toString).toArray) (some cwd)
      let v := out.trimAscii.toString
      need (!v.contains (Char.ofNat 10)) s!"{f.name} {r.name} {c.args}: the interpreter printed more than one line:\n{out}"
      return v
  else
    let lines := f.roots.flatMap fun r => (r.cases.filter (·.interpreted)).map fun c =>
      " ".intercalate (r.name :: c.args.map toString)
    -- a fixture with no case to interpret (its roots declined, or Lean cannot
    -- run them) needs no interpreter run
    if lines.isEmpty then return f.roots.map fun r => r.cases.map fun _ => noWord
    let input := String.join (lines.map (· ++ "\n"))
    IO.FS.writeFile (work / s!"{f.name}.cases.txt") input
    let out ← mustRun s!"{f.name}: lean --run" t.lean #["-Dlinter.all=false", "--run", f.source.path] (some cwd) (stdin := some input)
    IO.FS.writeFile (work / s!"{f.name}.lean-run.txt") out
    let outs := (out.splitOn "\n").filter (!·.isEmpty)
    unless outs.length == lines.length do
      throw (IO.userError s!"{f.name}: the interpreter printed {outs.length} lines for {lines.length} cases")
    let mut rest := outs
    let mut acc := #[]
    for r in f.roots do
      let mut vs := #[]
      for c in r.cases do
        if c.interpreted then
          vs := vs.push (rest.headD "")
          rest := rest.drop 1
        else vs := vs.push noWord
      acc := acc.push vs.toList
    return acc.toList

/-- Fill the cases' values from the interpreter and check the constants. -/
def fillValues (f : Fixture) (outs : List (List String)) : IO Fixture := do
  let roots ← (f.roots.zip outs).mapM fun (r, vs) => do
    let cases ← (r.cases.zip vs).mapM fun (c, v) => do
      if c.leanFails then
        let some k := c.constant | throw (IO.userError s!"{f.name} {r.name} {c.args}: `lean_fails` needs a constant")
        return { c with value := k }
      if let some k := c.constant then
        need (k == v) s!"{f.name} {r.name} {c.args}: the interpreter printed {v}, the constant is {k}"
      return { c with value := v }
    return { r with cases }
  return { f with roots }

/-! ## Rebuild -/

/-- An ix command line from its template. -/
def fill (template : List String) (subst : List (String × String)) : Array String :=
  (template.drop 1).toArray.map fun a => ((subst.find? (·.1 == a)).map (·.2)).getD a

/-- Write `content` to `path` unless it is already there; whether it changed. -/
def writeIfChanged (path : FilePath) (content : ByteArray) : IO Bool := do
  if ← path.pathExists then
    if (← IO.FS.readBinFile path) == content then return false
  IO.FS.writeBinFile path content
  return true

def fileRec (dir : FilePath) (path : String) (bytes : Bool := false) : IO FileRec := do
  let p := dir / path
  return { path, sha256 := ← sha256 p, bytes := ← (if bytes then do pure (some (← IO.FS.readBinFile p).size) else pure none) }

/-- A fresh output directory retained with its diagnostic logs. `createDir`
refuses an existing path, so a command cannot reuse files from an earlier run. -/
def freshWorkDir (base : FilePath) : IO FilePath := do
  IO.FS.createDirAll base
  let base ← IO.FS.realPath base
  let work := base / s!"run-{← IO.monoNanosNow}"
  IO.FS.createDir work
  return work

/-- The census of a closure, as the `census` tool writes it (diagnostic root names from
`roots`, plus `.ixe` §4/§5 metadata on named closures). -/
def censusText (ixe : ByteArray) (roots : List Root) : IO String := do
  let mut names : Std.HashMap IxCC.Ixon.Address String := {}
  for r in roots do
    if !r.address.isEmpty then
      let a ← present (IxCC.Ixon.Address.ofBytes? (← checked (unhex r.address)))
        s!"invalid root address {r.address}"
      names := names.insert a r.name
  return (IxCC.Tools.Census.report ixe names).pretty ++ "\n"

def rebuildFixture (t : Tools) (m : Family) (f : Fixture) (log : IO.Ref (Array String)) : IO Fixture := do
  let some ix := t.ix | throw (IO.userError "rebuild needs --ix PATH")
  let ix ← IO.FS.realPath ix
  let work ← freshWorkDir t.work
  log.modify (·.push s!"  work: {work}")
  let dir : FilePath := m.directory
  let cwd : FilePath := m.sourceRoot
  let src := f.source.path
  let consts := ",".intercalate f.consts
  let anonIxe := work / s!"{f.name}.ixe"
  let namedIxe := work / s!"{f.name}.named.ixe"
  let profile ← match m.producer.profile with
    | some p => do pure [("{profile}", (← IO.FS.realPath p.path).toString)]
    | none => pure []
  let subst := [("{consts}", consts), ("{ixe}", anonIxe.toString),
    ("{named}", namedIxe.toString), ("{src}", src)] ++ profile
  let _ ← mustRun s!"{f.name}: ix compile --anon" ix.toString (fill m.producer.anonymous subst) (some cwd) t.ixPath
    (log := some (work / s!"{f.name}.anon.log"))
  let _ ← mustRun s!"{f.name}: ix compile (named)" ix.toString (fill m.producer.named subst) (some cwd) t.ixPath
    (log := some (work / s!"{f.name}.named.log"))
  -- Resolve every root name against the named twin.
  let mut addr : List (String × String) := []
  for n in (f.consts.eraseDups.mergeSort (· ≤ ·)) do
    let out ← mustRun s!"{f.name}: ix addr-of {n}" ix.toString (fill addrCommand (subst ++ [("{name}", n)]))
      (some cwd) t.ixPath
    let a := ((out.splitOn "\n").filter (!·.trimAscii.isEmpty)).getLast?.getD "" |>.trimAscii.toString
    need (isHex 64 a) s!"{f.name}: ix addr-of {n} printed {out}"
    addr := addr ++ [(n, a)]
  let lookup := fun (n : String) => ((addr.find? (·.1 == n)).map (·.2)).getD ""
  IO.FS.createDirAll dir
  let ixeBytes ← IO.FS.readBinFile anonIxe
  -- A census reports decoding failures as data. Refreezing rejects an
  -- envelope that does not decode, except in a fixture whose every root the
  -- manifest expects declined at `ingress: decode`. Every closure is role-bound.
  need (ixeBytes.size > 0 && ixeBytes[0]! == 0xE5)
    s!"{f.name}: ix wrote an unbound closure (every fixture is role-bound)"
  match IxCC.Ixon.V3.decodeAnonymousEnv ixeBytes with
  | .ok env => need env.isBound s!"{f.name}: ix wrote an unbound closure (every fixture is role-bound)"
  | .error e =>
    need (f.roots.all (·.decline == some ({ stage := "ingress", code := "decode" } : Decline)))
      s!"{f.name}: the closure does not decode ({e}), and not every root expects `ingress: decode`"
    log.modify (·.push s!"  {f.name}: does not decode, as every root expects: {e}")
  let f := { f with roots := f.roots.map fun r => { r.withGenerated with address := lookup r.name } }
  let census ← censusText ixeBytes f.roots
  -- Finish the independent interpreter checks before publishing this fixture.
  let f ← fillValues f (← interpret t m f work)
  let sourceSha256 ← sha256 (cwd / src)
  let namedEnvSha256 ← sha256 namedIxe
  let changed := [(f.closure.path, ← writeIfChanged (dir / f.closure.path) ixeBytes),
    (f.census.path, ← writeIfChanged (dir / f.census.path) census.toUTF8)]
  for (p, c) in changed do
    log.modify (·.push s!"  {dir / p}: {if c then "CHANGED" else "unchanged"}")
  return { f with
    source := { f.source with sha256 := sourceSha256 }
    closure := ← fileRec dir f.closure.path (bytes := true)
    namedEnvSha256
    census := ← fileRec dir f.census.path }

def rebuild (t : Tools) (manifest : FilePath) (only : List String) : IO Unit := do
  let m ← Family.read manifest
  let some ix := t.ix | throw (IO.userError "rebuild needs --ix PATH")
  -- the producer is this repository's ix, whichever binary of it runs
  let m := { m with leanVersion := Lean.versionString
                    producer.ixVersion := (← run ix.toString #["--version"]).trimAscii.toString }
  let m ← match m.producer.profile with
    | some p => do pure { m with producer.profile := some { p with sha256 := ← sha256 p.path } }
    | none => pure m
  IO.FS.createDirAll t.work
  -- Stage the entire family. No fixture is replaced if a later producer or
  -- interpreter invocation fails. The manifest is published last.
  let stage ← freshWorkDir t.work
  let staged := { m with directory := stage.toString }
  let log ← IO.mkRef #[]
  let mut fixtures := []
  for f in m.fixtures do
    if !only.isEmpty && !only.contains f.name then
      fixtures := fixtures ++ [f]
      continue
    let (f', ms) ← timedIO (rebuildFixture t staged f log)
    IO.println s!"{m.family}/{f.name}: {f'.closure.bytes.getD 0} bytes, \
      {f'.roots.length} roots, {(f'.roots.map (·.cases.length)).foldl (· + ·) 0} cases ({ms} ms)"
    for l in ← log.get do IO.println l
    log.set #[]
    fixtures := fixtures ++ [f']
  let m' := { m with fixtures }
  let old ← IO.FS.readFile manifest
  let text := m'.toOJson.render
  IO.FS.createDirAll m.directory
  for f in fixtures do
    if !only.isEmpty && !only.contains f.name then continue
    for artifact in [f.closure, f.census] do
      let target := (m.directory : FilePath) / artifact.path
      let changed ← writeIfChanged target (← IO.FS.readBinFile (stage / artifact.path))
      IO.println s!"  {target}: {if changed then "CHANGED" else "unchanged"}"
  if old == text then IO.println s!"{manifest}: unchanged"
  else
    IO.FS.writeFile manifest text
    IO.println s!"{manifest}: rewritten"
where
  timedIO {α} (x : IO α) : IO (α × Nat) := do
    let t0 ← IO.monoMsNow
    let r ← x
    return (r, (← IO.monoMsNow) - t0)

/-! ## Check -/

/-- Words the Phase 1 sources must not use (as `benchmarks/fixtures/Check.lean`). -/
def forbidden : List String := ["partial", "unsafe", "implemented_by", "extrinsicFix", "Task"]

def scanSource (path : FilePath) (allowed : List String := []) : IO Unit := do
  let forbidden := forbidden.filter (!allowed.contains ·)
  let tokens ← checked ((IxCC.Tools.SourceScan.scan (← IO.FS.readFile path)).mapError (s!"{path}: " ++ ·))
  for tok in tokens do
    if tok.kind == .name && (forbidden.contains tok.text || (tok.text.splitOn ".").any forbidden.contains) then
      throw (IO.userError s!"{path}:{tok.line}: forbidden construct {tok.text}")

structure CheckStats where
  fixtures : Nat := 0
  roots : Nat := 0
  cases : Nat := 0
  declines : Nat := 0
  files : Nat := 0

def checkFixture (t : Tools) (interpretToo : Bool) (m : Family) (f : Fixture) (st : CheckStats) :
    IO CheckStats := do
  let dir : FilePath := m.directory
  let label := s!"{m.family}/{f.name}"
  let src : FilePath := (m.sourceRoot : FilePath) / f.source.path
  need ((← sha256 src) == f.source.sha256) s!"{label}: {src} changed since the closure was built"
  need (f.allowConstructs.isEmpty || f.roots.all (·.decline.isSome))
    s!"{label}: `allow_constructs` is for fixtures whose roots are all declined"
  let sharedAllowed := (m.fixtures.filter fun g =>
    g.source.path == f.source.path && g.roots.all (·.decline.isSome)).flatMap (·.allowConstructs)
  scanSource src sharedAllowed
  need (!f.source.license.isEmpty && !f.source.variant.isEmpty) s!"{label}: no licence or variant"
  let ixe ← IO.FS.readBinFile (dir / f.closure.path)
  need ((← sha256 (dir / f.closure.path)) == f.closure.sha256 && some ixe.size == f.closure.bytes)
    s!"{label}: {f.closure.path} differs from the manifest"
  -- every committed closure is the role-bound envelope `ix compile` writes
  need (ixe.size > 0 && ixe[0]! == 0xE5) s!"{label}: {f.closure.path} is not a role-bound environment"
  need ((← sha256 (dir / f.census.path)) == f.census.sha256) s!"{label}: {f.census.path} differs"
  -- the census, reproduced byte for byte
  let census ← censusText ixe f.roots
  need (census == (← IO.FS.readFile (dir / f.census.path))) s!"{label}: the census does not reproduce"
  -- Run `defaultModeCheck` once per multi-root fixture (its verdict depends only on `ixe`).
  let mcHook : IxCC.Src.KernelFront.ModeCheckHook :=
    if f.roots.length ≤ 1 then IxCC.Src.KernelFront.defaultModeCheck
    else
      match (IxCC.Ixon.V3.decodeAnonymousEnv ixe).bind fun env =>
          ((IxCC.Src.KernelFront.accept env IxCC.Src.KernelFront.defaultLimits).mapError fun _ => "").map
            (env, ·) with
      | .ok (env, acc) =>
        let pins := IxCC.Src.KernelFront.pinsOfTable acc.table
        let eqns := IxCC.Recheck.modeCheckEqns { roots := #[], proposals := IxCC.Src.AutoHints.discover env pins }
        let res := IxCC.Src.KernelFront.defaultModeCheck { acc with eqns }
        fun _ => res
      | .error _ => IxCC.Src.KernelFront.defaultModeCheck
  let mut st := { st with fixtures := st.fixtures + 1, files := st.files + 2 }
  for r in f.roots do
    need (isHex 64 r.address) s!"{label} {r.name}: missing or malformed address {r.address}"
    need (f.consts.contains r.name) s!"{label} {r.name}: root is not listed in consts"
    need (["nat", "bool", "enum", "other"].contains r.result) s!"{label} {r.name}: result {r.result}"
    need ((r.result == "enum") == r.ctors.isSome) s!"{label} {r.name}: `ctors` goes with an enum result"
    need (r.result != "other" || (r.decline.isSome && r.cases.isEmpty))
      s!"{label} {r.name}: an `other` result is a declined root without cases"
    need (r.together.all fun n => f.consts.contains n && n != r.name)
      s!"{label} {r.name}: `together` names other roots of the fixture"
    -- ingress finds the roots (no typing: the census covers it), or declines
    -- them as the manifest expects
    match IxCC.Recheck.ingressAuto ixe (f.rootSpecs (r.name :: r.together)) (modeCheck := mcHook) with
    | .ok _ => pure ()
    | .error e =>
      -- a root the manifest expects declined at ingress
      unless r.decline == some { stage := e.stage.name, code := e.code } do
        throw (IO.userError s!"{label} {r.name}: ingress: {e.render}")
    if let some g := r.gen then
      need (g.ranges.length == r.params) s!"{label} {r.name}: generator ranges"
      need ((r.cases.filter (·.generated)).map (·.args) == g.draw)
        s!"{label} {r.name}: the generated arguments are not the seed's"
    for c in r.cases do
      need (c.args.length == r.params) s!"{label} {r.name} {c.args}: {r.params} parameters"
      need (!c.value.isEmpty) s!"{label} {r.name} {c.args}: no interpreter value"
      need ((c.expect r).isSome) s!"{label} {r.name} {c.args}: value {c.value} is not a {r.result}"
      need ((c.fail.toList ++ c.allow).all failures.contains) s!"{label} {r.name} {c.args}: unknown failure"
      need (!c.spurious || c.fail.isSome || !c.allow.isEmpty)
        s!"{label} {r.name} {c.args}: `spurious` qualifies a `fail` or an `allow`"
      need (c.stack.all fun s => s % 16 == 0 && s ≥ 8192)
        s!"{label} {r.name} {c.args}: the driver's stack is a multiple of 16 of at least 8 KiB"
      need (c.region.all (· > 0)) s!"{label} {r.name} {c.args}: an empty region"
      need (!c.leanFails || c.constant.isSome) s!"{label} {r.name} {c.args}: `lean_fails` needs a constant"
      if let some k := c.constant then
        need (k == c.value) s!"{label} {r.name} {c.args}: value {c.value}, constant {k}"
    st := { st with roots := st.roots + 1, cases := st.cases + r.cases.length
                    declines := st.declines + (if r.decline.isSome then 1 else 0) }
  if interpretToo then
    let work ← IO.FS.realPath t.work
    let outs ← interpret t m f work
    for (r, vs) in f.roots.zip outs do
      for (c, v) in r.cases.zip vs do
        need (!c.interpreted || c.value == v) s!"{label} {r.name} {c.args}: recorded {c.value}, the interpreter prints {v}"
  return st

def check (t : Tools) (manifests : List FilePath) (interpretToo : Bool) : IO Unit := do
  if interpretToo then IO.FS.createDirAll t.work
  let mut total : CheckStats := {}
  for path in manifests do
    let m ← Family.read path
    -- the manifest is in its canonical form (what a rebuild writes)
    need ((← IO.FS.readFile path) == m.toOJson.render) s!"{path}: not in canonical form (rebuild rewrites it)"
    -- the producer record's form
    need (!m.producer.ixVersion.isEmpty) s!"{path}: the producer record needs ix's version"
    if let some p := m.producer.profile then
      need ((← sha256 p.path) == p.sha256) s!"{path}: the profile {p.path} differs from the manifest"
    let before := total
    for f in m.fixtures do
      total ← checkFixture t interpretToo m f total
    IO.println s!"{path}: {m.family} ({m.tier}): {total.fixtures - before.fixtures} closures, \
      {total.roots - before.roots} roots ({total.declines - before.declines} expected declines), \
      {total.cases - before.cases} cases{if interpretToo then ", interpreter agrees" else ""}"
  IO.println s!"corpus check: {manifests.length} families, {total.fixtures} closures, {total.files} files, \
    {total.roots} roots, {total.cases} cases ok"

/-! ## Command line -/

def usage : String :=
  "usage: corpus check [MANIFEST…] [--interpret] [--lean LEAN] [--work DIR]\n" ++
  "       corpus rebuild MANIFEST --ix IX [--ix-path DIR]… [--lean LEAN] [--work DIR] [--only FIXTURE]…"

def toolMain (args : List String) : IO UInt32 := cli "corpus" do
  let rec parse (t : Tools) (pos : List String) (only : List String) (interp : Bool) :
      List String → Except String (Tools × List String × List String × Bool)
    | [] => .ok (t, pos, only, interp)
    | "--ix" :: p :: rest => parse { t with ix := some p } pos only interp rest
    | "--ix-path" :: p :: rest => parse { t with ixPath := t.ixPath ++ [p] } pos only interp rest
    | "--lean" :: p :: rest => parse { t with lean := p } pos only interp rest
    | "--work" :: p :: rest => parse { t with work := p } pos only interp rest
    | "--only" :: n :: rest => parse t pos (only ++ [n]) interp rest
    | "--interpret" :: rest => parse t pos only true rest
    | a :: rest => if a.startsWith "--" then .error s!"unknown option {a}\n{usage}" else parse t (pos ++ [a]) only interp rest
  match args with
  | "check" :: rest =>
    let (t, pos, _, interp) ← checked (parse {} [] [] false rest)
    check t (if pos.isEmpty then families else pos.map FilePath.mk) interp
  | "rebuild" :: rest =>
    let (t, pos, only, _) ← checked (parse {} [] [] false rest)
    match pos with
    | [manifest] => rebuild t manifest only
    | _ => throw (IO.userError usage)
  | _ => throw (IO.userError usage)

end IxCCTests.Corpus
