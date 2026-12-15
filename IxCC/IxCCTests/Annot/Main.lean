import Lean.Data.Json

/-! # The Lean-source annotation suite

`fixtures/annotations/verdicts.json`, format `ixcc/annot-verdicts/1`: one entry per Lean source
of `fixtures/annotations/src` carrying `@[no_rc]`, `@[no_alloc]`, `@[bounded_stack]` or a mode
annotation, with the `ixcc` verdict that should hold on its frozen closure.

* `tests-annot [--ixcc PATH]` runs `ixcc compile X.ixe --equations X.equations.json --rc on
  --exe OUT` on every frozen fixture at the default certification level and compares exit status,
  certification line, or refusal code and message with `expect`. An entry with `known_failure`
  is expected to differ: it is reported, and the suite fails if it starts to pass, so the entry is
  flipped rather than left stale. An entry's `objects` compares its executable without the
  certificate trailer (`--no-embed-cert`) with a twin entry's: byte-identical or different outside
  the provenance note's root address (`maskProvenance`).
* `tests-annot freeze --ix PATH [--only ID,…]` re-runs the producer, ix's
  `compile --no-build --consts ROOTS --equations --word-equations`, on every source (with
  `--only`, on the listed ids). ix elaborates
  a source against the libraries of the Lake workspace the file sits in, so each source is copied
  into a scratch directory and compiled from the repository root, whose libraries provide
  `Ix.Compile.SourceContract.Elab`.

CI never runs ix; the frozen closures are data. -/

namespace IxCCTests.Annot

open Lean System

def path : FilePath := "fixtures/annotations/verdicts.json"
def fixtureDir : FilePath := "fixtures/annotations"

structure Expect where
  accepted : Bool
  stdoutPrefix : String := ""
  code : String := ""
  messageContains : List String := []

structure Entry where
  id : String
  source : String
  consts : List String
  fixture : String
  expect : Expect
  knownFailure : Option String := none
  /-- Object comparisons: for each `(twin, same, flags)`, this entry and `twin` are compiled with
  `--no-embed-cert` (and `flags`), and their executables must be byte-identical (`same`) or
  differ. -/
  objects : List (String × Bool × List String) := []

private def str (j : Json) (k : String) : Except String String := j.getObjValAs? String k

private def strD (j : Json) (k : String) : String := (str j k).toOption.getD ""

def Expect.ofJson (j : Json) : Except String Expect := do
  let outcome ← str j "outcome"
  match outcome with
  | "accepted" => pure { accepted := true, stdoutPrefix := strD j "stdout_prefix" }
  | "refused" =>
    pure { accepted := false, code := ← str j "code",
           messageContains := (j.getObjValAs? (List String) "message_contains").toOption.getD [] }
  | o => throw s!"unknown outcome {o}"

def Entry.ofJson (j : Json) : Except String Entry := do
  let id ← str j "id"
  let e ← (j.getObjVal? "expect").bind Expect.ofJson |>.mapError (s!"{id}: " ++ ·)
  pure { id, source := ← str j "source", consts := ← j.getObjValAs? (List String) "consts"
         fixture := ← str j "fixture", expect := e
         knownFailure := (str j "known_failure").toOption
         objects := ← match j.getObjValAs? (Array Json) "objects" with
           | .error _ => pure []
           | .ok os => os.toList.mapM fun o => do
             let same ← match ← str o "object" with
               | "same" => pure true
               | "differs" => pure false
               | x => throw s!"{id}: unknown object relation {x}"
             pure (← str o "twin", same,
               (o.getObjValAs? (List String) "flags").toOption.getD []) }

def readEntries : IO (Array Entry) := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  unless strD j "format" == "ixcc/annot-verdicts/1" do
    throw (IO.userError s!"{path}: unexpected format")
  let vs ← IO.ofExcept (j.getObjValAs? (Array Json) "verdicts")
  vs.mapM fun v => IO.ofExcept (Entry.ofJson v)

def ixePath (e : Entry) : FilePath := fixtureDir / s!"{e.fixture}.ixe"
def eqPath (e : Entry) : FilePath := fixtureDir / s!"{e.fixture}.equations.json"

/-- The refusal `ixcc` printed: the first standard-error line `ixcc: <stage>: <code>: <message>`
as `(code, message)`. -/
def refusalOf (stderr : String) : Option (String × String) :=
  stderr.splitOn "\n" |>.findSome? fun l =>
    match (l.dropPrefix? "ixcc: ").map (·.toString) with
    | some rest =>
      match rest.splitOn ": " with
      | _stage :: code :: msg@(_ :: _) => some (code, ": ".intercalate msg)
      | _ => none
    | none => none

/-- Whether `ixcc`'s run meets `x`, and a one-line account of what it did. -/
def judge (x : Expect) (exit : UInt32) (stdout stderr : String) : Bool × String :=
  if exit == 0 then
    let line := (stdout.splitOn "\n").find? (·.startsWith "certification:")
    let shown := line.getD "(no certification line)"
    let asserts := ((stdout.splitOn "\n").find? (·.startsWith "assertions:")).getD "assertions: none"
    (x.accepted && (x.stdoutPrefix.isEmpty || (line.map (·.startsWith x.stdoutPrefix)).getD false),
     s!"accepted: {shown}; {asserts}")
  else
    match refusalOf stderr with
    | some (code, msg) =>
      (!x.accepted && code == x.code && x.messageContains.all (fun s => (msg.splitOn s).length > 1),
       s!"exit {exit}: {code}: {msg}")
    | none => (false, s!"exit {exit}: {(stderr.splitOn "\n").headD ""}")

/-- `b` with the root address of its ELF provenance note (`X86.ELF.Provenance.bytes`: the domain
`ixcc/x86-object-provenance/1\0`, a kind byte, the 32-byte root) zeroed, if the domain occurs
exactly once. The root is the address of the compiled closure's root record, which an
annotation changes (modes and assertions are hashed into the records), so two sources that
differ only in annotations can give the same code only up to it. -/
def maskProvenance (b : ByteArray) : Option ByteArray := Id.run do
  let dom := "ixcc/x86-object-provenance/1".toUTF8.push 0
  let mut hits : List Nat := []
  for i in [0:b.size + 1 - min (b.size + 1) (dom.size + 33)] do
    if (List.range dom.size).all fun j => b[i + j]! == dom[j]! then hits := i :: hits
  match hits with
  | [i] =>
    let start := i + dom.size + 1
    let mut out := b
    for j in [start:start + 32] do out := out.set! j 0
    return some out
  | _ => return none

/-- The executable `ixcc` writes for a frozen entry without the certificate trailer
(`--no-embed-cert`), with `flags` added. -/
def bareExe (ixcc : String) (tmp : FilePath) (e : Entry) (flags : List String) :
    IO (Except String ByteArray) := do
  let out := tmp / s!"{e.fixture}.bare{"".intercalate flags}"
  let r ← IO.Process.output
    { cmd := ixcc
      args := #["compile", (ixePath e).toString, "--equations", (eqPath e).toString,
                "--rc", "on", "--exe", out.toString, "--no-embed-cert"] ++ flags.toArray ++
              (if e.consts == ["entry"] then #[] else (e.consts.flatMap (["--root", ·])).toArray) }
  if r.exitCode != 0 then
    return .error s!"{e.id}: ixcc exited {r.exitCode}: {(r.stderr.splitOn "\n").headD ""}"
  return .ok (← IO.FS.readBinFile out)

def runCheck (ixcc : String) (allowUnfrozen : Bool) : IO UInt32 := do
  let entries ← readEntries
  let tmp ← IO.FS.createTempDir
  let mut bad := 0
  for e in entries do
    unless (← (ixePath e).pathExists) && (← (eqPath e).pathExists) do
      match e.knownFailure with
      | some why => IO.println s!"xfail {e.id}: not frozen (known: {why})"
      | none =>
        IO.println s!"{if allowUnfrozen then "SKIP" else "FAIL"} {e.id}: not frozen ({ixePath e})"
        unless allowUnfrozen do bad := bad + 1
      continue
    let out ← IO.Process.output
      { cmd := ixcc
        args := #["compile", (ixePath e).toString, "--equations", (eqPath e).toString,
                  "--rc", "on", "--exe", (tmp / e.fixture).toString] ++
                (if e.consts == ["entry"] then #[] else (e.consts.flatMap (["--root", ·])).toArray) }
    let (ok, what) := judge e.expect out.exitCode out.stdout out.stderr
    match e.knownFailure, ok with
    | none, true => IO.println s!"ok   {e.id}: {what}"
    | none, false => IO.println s!"FAIL {e.id}: {what}"; bad := bad + 1
    | some why, false => IO.println s!"xfail {e.id}: {what} (known: {why})"
    | some _, true =>
      IO.println s!"XPASS {e.id}: {what} (now meets `expect`: drop `known_failure`)"
      bad := bad + 1
  for e in entries do
    for (twinId, same, flags) in e.objects do
      let some t := entries.find? (·.id == twinId)
        | IO.println s!"FAIL {e.id}: object twin {twinId} is not an entry"; bad := bad + 1
      let what := s!"{e.id} vs {t.id}{if flags.isEmpty then "" else " " ++ " ".intercalate flags}"
      match ← bareExe ixcc tmp e flags, ← bareExe ixcc tmp t flags with
      | .ok a, .ok b =>
        match maskProvenance a, maskProvenance b with
        | some ma, some mb =>
          let eq := ma == mb
          let shown := s!"{a.size} and {b.size} bytes, \
            {if eq then "identical" else "different"} outside the provenance root\
            {if !eq then "" else if a == b then " (roots equal)" else " (roots differ)"}"
          if eq == same then IO.println s!"ok   object {what}: {shown}"
          else
            IO.println s!"FAIL object {what}: {shown}, expected \
              {if same then "identical" else "different"}"
            bad := bad + 1
        | _, _ =>
          IO.println s!"FAIL object {what}: no single provenance note"; bad := bad + 1
      | .error m, _ | _, .error m =>
        IO.println s!"FAIL object {what}: {m}"; bad := bad + 1
  IO.FS.removeDirAll tmp
  IO.println s!"tests-annot: {entries.size} entries, {bad} failing"
  return if bad == 0 then 0 else 1

/-- ix takes its import search path from `LEAN_PATH` when it is set, and `lake exe` sets it to
this package's; unset, ix uses the workspace it runs in, the repository root's. -/
def leanPathUnset : Array (String × Option String) := #[("LEAN_PATH", none)]

def runFreeze (ix : String) (only : List String := []) : IO UInt32 := do
  let entries ← readEntries
  let ix ← IO.FS.realPath ix
  let fixtures ← IO.FS.realPath fixtureDir
  let repoRoot ← IO.FS.realPath ".."
  let tmp ← IO.FS.createTempDir
  let mut bad := 0
  for e in entries do
    unless only.isEmpty || only.contains e.id do continue
    let src := tmp / s!"{e.fixture}.lean"
    IO.FS.writeFile src (← IO.FS.readFile (fixtureDir / "src" / e.source))
    let out ← IO.Process.output
      { cmd := ix.toString, cwd := some repoRoot, env := leanPathUnset
        args := #["compile", "--no-build", "--consts", ",".intercalate e.consts, "--equations",
                  "--word-equations", "--out", (fixtures / s!"{e.fixture}.ixe").toString,
                  "--equations-out", (fixtures / s!"{e.fixture}.equations.json").toString,
                  src.toString] }
    if out.exitCode == 0 then IO.println s!"froze {e.id}"
    else
      let first := ((out.stderr ++ out.stdout).splitOn "\n").headD ""
      match e.knownFailure with
      | some why => IO.println s!"xfail {e.id}: ix compile exited {out.exitCode}: {first} (known: {why})"
      | none =>
        IO.println s!"FAIL {e.id}: ix compile exited {out.exitCode}:\n{out.stderr}{out.stdout}"
        bad := bad + 1
  IO.FS.removeDirAll tmp
  return if bad == 0 then 0 else 1

def main : List String → IO UInt32
  | ["freeze", "--ix", ix] => runFreeze ix
  | ["freeze", "--ix", ix, "--only", ids] => runFreeze ix (ids.splitOn ",")
  | args => do
    let rec go (ixcc : String) (allow : Bool) : List String → IO UInt32
      | [] => runCheck ixcc allow
      | "--ixcc" :: p :: rest => go p allow rest
      | "--allow-unfrozen" :: rest => go ixcc true rest
      | a :: _ => do IO.eprintln s!"tests-annot: unknown argument {a}"; return 2
    go ".lake/build/bin/ixcc" false args

end IxCCTests.Annot

def main (args : List String) : IO UInt32 := IxCCTests.Annot.main args
