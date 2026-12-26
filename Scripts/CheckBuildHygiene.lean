/-! # Build-Time Hygiene & Regression Ratchet Gate (`Scripts/CheckBuildHygiene.lean`)

Fast static scanner over all `.lean` files in the repository that detects and
ratchets compilation-time anti-patterns:

1. **Unbounded heartbeats (`set_option maxHeartbeats 0`)**: every occurrence must
   be explicitly allowlisted (strictly capped; may only shrink).
2. **Extreme heartbeat spikes (`set_option maxHeartbeats >= 10_000_000`)**: total
   count is ratcheted so new 10M+ compilation bombs cannot slip in unnoticed.
3. **Inline `#guard` in strict production modules**: `#guard` executes in Lean's
   bytecode VM during elaboration on every rebuild and blocks all transitive
   importers. Production modules (outside test, fixture, example, benchmark,
   and audit paths) are ratcheted downward as guards move into compiled LSpec
   or zero-dep `lean_exe` test suites.
4. **Total `#guard` and bare `#eval` budgets**: tracked and ratcheted repo-wide.
5. **Giant numeric `List` literals (`> 1000` numeric entries in one `[...]` list)**:
   Lean expands `List UInt8` / `List Nat` literals into `O(n)` static C
   `_closed_` cons-cell structs (~500 B C per byte). Prefer `String` / hex /
   `ByteArray` encodings (like `IxCK/Kernel/Ixon/RoleData.lean`).

Zero external imports: runs directly under bare `lean --run`.

Usage:
  `lean --run Scripts/CheckBuildHygiene.lean [--self-test | --report]`
-/

namespace CheckBuildHygiene

open System (FilePath)

private def hasSub (hay needle : String) : Bool :=
  (hay.splitOn needle).length > 1

/-- Fast single-pass UTF-8 `ByteArray` comment + string-literal stripper.
Preserves line breaks and replaces comment/string interiors with spaces so
downstream checks never allocate character linked lists. -/
def stripCommentsAndStrings (src : String) : String := Id.run do
  let bs := src.toUTF8
  let n := bs.size
  let mut out := ByteArray.emptyWithCapacity n
  let mut i := 0
  let mut blockDepth := 0
  let mut inLine := false
  let mut inStr := false
  let mut esc := false
  while i < n do
    let b := bs.get! i
    let next : UInt8 := if i + 1 < n then bs.get! (i + 1) else 0
    if inLine then
      if b == 10 then
        inLine := false
        out := out.push 10
      i := i + 1
    else if inStr then
      if esc then
        esc := false
      else if b == 92 then -- '\\'
        esc := true
      else if b == 34 then -- '"'
        inStr := false
        out := out.push 34
      else if b == 10 then
        out := out.push 10
      i := i + 1
    else if blockDepth > 0 then
      if b == 47 && next == 45 then -- "/-"
        blockDepth := blockDepth + 1
        i := i + 2
      else if b == 45 && next == 47 then -- "-/"
        blockDepth := blockDepth - 1
        i := i + 2
      else
        if b == 10 then out := out.push 10
        i := i + 1
    else
      if b == 45 && next == 45 then -- "--"
        inLine := true
        i := i + 2
      else if b == 47 && next == 45 then -- "/-"
        blockDepth := 1
        i := i + 2
      else if b == 34 then -- '"'
        inStr := true
        out := out.push 34
        i := i + 1
      else
        out := out.push b
        i := i + 1
  return String.fromUTF8! out

private def isTestOrAuxPath (path : String) : Bool :=
  let p := if path.startsWith "./" then (path.drop 2).toString else path
  let segs := p.splitOn "/"
  let dirMatch := segs.any fun s =>
    s == "Tests" || s == "IxCCTests" || s == "AiurTests" || s == "Fixtures" ||
    s == "Examples" || s == "ModeRepairTests" || s == "Benchmarks" ||
    s == "Scripts" || s == "tools" || s == "tests" || s == "benchmarks" ||
    s == "fixtures" || s == "Fences" || s == "IxE2EAudit"
  let fname := segs.getLast?.getD ""
  let fileMatch :=
    fname.endsWith "Tests.lean" || fname.endsWith "Test.lean" ||
    fname.endsWith "Fixtures.lean" || fname.endsWith "Examples.lean" ||
    fname.endsWith "Audit.lean" || fname.endsWith "Bench.lean" ||
    fname.endsWith "Fence.lean"
  dirMatch || fileMatch

/-- Parse integer literal immediately following `set_option maxHeartbeats ` on a line. -/
def parseMaxHeartbeats (trimmedLine : String) : Option Nat :=
  let needle := "set_option maxHeartbeats "
  match trimmedLine.splitOn needle with
  | _ :: rest :: _ =>
    let tok := ((rest.trimAsciiStart.toString).splitOn " ").head?.getD ""
    let digits := tok.takeWhile (fun c => c.isDigit || c == '_') |>.toString
    let clean := String.ofList (digits.toList.filter (· != '_'))
    clean.toNat?
  | _ => none

private def isDigitByte (b : UInt8) : Bool := b >= 48 && b <= 57
private def isHexByte (b : UInt8) : Bool :=
  isDigitByte b || (b >= 97 && b <= 102) || (b >= 65 && b <= 70)
private def isWsByte (b : UInt8) : Bool :=
  b == 32 || b == 9 || b == 10 || b == 13

/-- Fast check for giant numeric `[n0, n1, ...]` list literals exceeding `threshold`
elements (excluding `#[...]`). Uses native-C `String.splitOn` to locate only
individual `[...]` spans containing >`threshold` commas before checking tokens. -/
def countGiantNumericLists (raw : String) (threshold : Nat := 1000) : Nat := Id.run do
  if raw.utf8ByteSize < threshold * 2 then return 0
  if !hasSub raw "[" then return 0
  let parts := raw.splitOn "["
  match parts with
  | [] | [_] => return 0
  | first :: rest =>
    let mut prev := first
    let mut hits := 0
    for chunk in rest do
      let isArray := prev.endsWith "#"
      prev := chunk
      if isArray then continue
      match chunk.splitOn "]" with
      | [] | [_] => continue
      | body :: _ =>
        -- Only inspect spans with >threshold commas (runs in native C).
        if body.utf8ByteSize < threshold * 2 then continue
        let items := body.splitOn ","
        if items.length <= threshold then continue
        let cleanBody := stripCommentsAndStrings body
        let cleanItems := cleanBody.splitOn ","
        if cleanItems.length > threshold &&
            cleanItems.all (fun tok =>
              let t := tok.trimAscii.toString
              if t.isEmpty then false
              else if t.startsWith "0x" || t.startsWith "0X" then
                let hex := (t.drop 2).toString
                !hex.isEmpty && hex.toUTF8.data.all (fun b => isHexByte b || b == 95)
              else
                t.toUTF8.data.all (fun b => isDigitByte b || b == 95)) then
          hits := hits + 1
    return hits

structure FileMetrics where
  path : String
  isProd : Bool
  hbZero : Nat := 0
  hbExtreme : Nat := 0
  guards : Nat := 0
  bareEvals : Nat := 0
  giantLists : Nat := 0
  deriving Inhabited

/-- Fast line-level block-comment depth transition (ignores `--` and `"` while inside a block comment). -/
private def updateBlockDepth (initDepth : Int) (line : String) : Int := Id.run do
  if !hasSub line "/-" && !hasSub line "-/" then return initDepth
  let bs := line.toUTF8
  let n := bs.size
  let mut i := 0
  let mut depth := initDepth
  let mut inStr := false
  let mut esc := false
  while i < n do
    let b := bs.get! i
    let next : UInt8 := if i + 1 < n then bs.get! (i + 1) else 0
    if depth > 0 then
      if b == 47 && next == 45 then -- "/-"
        depth := depth + 1; i := i + 2
      else if b == 45 && next == 47 then -- "-/"
        depth := depth - 1; i := i + 2
      else
        i := i + 1
    else if inStr then
      if esc then esc := false
      else if b == 92 then esc := true
      else if b == 34 then inStr := false
      i := i + 1
    else if b == 34 then
      inStr := true; i := i + 1
    else if b == 45 && next == 45 then -- "--" at depth 0 ends code on this line
      break
    else if b == 47 && next == 45 then -- "/-"
      depth := depth + 1; i := i + 2
    else
      i := i + 1
  return depth

def scanText (path : String) (raw : String) : FileMetrics := Id.run do
  let isProd := !isTestOrAuxPath path
  let mayHaveHb := hasSub raw "maxHeartbeats"
  let mayHaveGuard := hasSub raw "#guard " || hasSub raw "#guard\n"
  let mayHaveEval := hasSub raw "#eval " || hasSub raw "#eval! "
  -- A single `[...]` list with >1000 numeric entries MUST have >1000 commas.
  -- `String.splitOn` runs in native C, filtering out >98% of files in microseconds.
  let mayHaveBigList := raw.utf8ByteSize >= 3000 && hasSub raw "[" && (raw.splitOn ",").length > 1000
  if !mayHaveHb && !mayHaveGuard && !mayHaveEval && !mayHaveBigList then
    return { path, isProd }
  let mut hbZero := 0
  let mut hbExtreme := 0
  let mut guards := 0
  let mut bareEvals := 0
  if mayHaveHb || mayHaveGuard || mayHaveEval then
    let mut blockDepth : Int := 0
    let mut prevWasGuardMsgs := false
    for line in raw.splitOn "\n" do
      let wasInBlock := blockDepth > 0
      if hasSub line "/-" || hasSub line "-/" then
        blockDepth := updateBlockDepth blockDepth line
      if wasInBlock || blockDepth > 0 then
        continue
      let t := line.trimAsciiStart.toString
      if t.isEmpty || t.startsWith "--" then
        continue
      if mayHaveHb && hasSub t "maxHeartbeats" then
        if let some hb := parseMaxHeartbeats t then
          if hb == 0 then
            hbZero := hbZero + 1
          else if hb >= 10000000 then
            hbExtreme := hbExtreme + 1
      if mayHaveGuard && ((t.startsWith "#guard ") || t == "#guard") then
        guards := guards + 1
      if mayHaveEval then
        let isEval := t.startsWith "#eval " || t.startsWith "#eval! "
        if isEval && !prevWasGuardMsgs then
          bareEvals := bareEvals + 1
      prevWasGuardMsgs := t.startsWith "#guard_msgs"
  let giantLists :=
    if mayHaveBigList then countGiantNumericLists raw 1000
    else 0
  return { path, isProd, hbZero, hbExtreme, guards, bareEvals, giantLists }

/-- Explicit allowlist for `set_option maxHeartbeats 0` (must only shrink). -/
def allowedHbZeroFiles : Array String := #[
  "IxCC/IxCCTests/EvalCert/RecheckFibExeKernel.lean",
  "IxCC/IxCCTranslate/Tools/Dump.lean",
  "IxE2EAudit/AuditEnv.lean",
  "IxE2EAudit/Tests.lean",
  "Scripts/CheckClaimTheorems.lean"
]

/-- Repo-wide compilation-time hygiene ratchet ceilings (ratcheted down after
migrating 4,960 `#guard` assertions and 1,486 inline production `#guard`s to
compiled LSpec / zero-dep native test binaries). Ratchet these DOWN after each
optimization batch; never raise them without justification. -/
structure Ratchet where
  maxHbZeroFiles : Nat := 5
  maxHbExtreme : Nat := 129
  maxProdGuards : Nat := 654
  maxTotalGuards : Nat := 2157
  maxBareEvals : Nat := 92
  maxGiantLists : Nat := 158

def currentRatchet : Ratchet := {}

def skipDir (name : String) : Bool :=
  name.startsWith "." || name == "target" || name == "result" ||
  name == "plans" || name == "node_modules" || name == "vendor"

partial def collectLeanFiles (dir : FilePath) : IO (Array String) := do
  if !(← dir.pathExists) then return #[]
  let mut out : Array String := #[]
  for entry in (← dir.readDir).qsort (fun a b => a.fileName < b.fileName) do
    let name := entry.fileName
    if skipDir name then continue
    let p := entry.path
    if ← p.isDir then
      out := out ++ (← collectLeanFiles p)
    else if name.endsWith ".lean" then
      let s := p.toString
      let clean := if s.startsWith "./" then (s.drop 2).toString else s
      if clean != "Scripts/CheckBuildHygiene.lean" then
        out := out.push clean
  return out

structure Summary where
  files : Nat := 0
  hbZeroFiles : Array String := #[]
  hbExtreme : Nat := 0
  prodGuards : Nat := 0
  totalGuards : Nat := 0
  bareEvals : Nat := 0
  giantLists : Nat := 0
  giantListFiles : Array (String × Nat) := #[]
  topProdGuardFiles : Array (String × Nat) := #[]

def summarize (metrics : Array FileMetrics) : Summary := Id.run do
  let mut s : Summary := { files := metrics.size }
  let mut prodG : Array (String × Nat) := #[]
  let mut gLists : Array (String × Nat) := #[]
  for m in metrics do
    if m.hbZero > 0 then
      s := { s with hbZeroFiles := s.hbZeroFiles.push m.path }
    s := { s with
      hbExtreme := s.hbExtreme + m.hbExtreme
      prodGuards := s.prodGuards + (if m.isProd then m.guards else 0)
      totalGuards := s.totalGuards + m.guards
      bareEvals := s.bareEvals + m.bareEvals
      giantLists := s.giantLists + m.giantLists }
    if m.isProd && m.guards > 0 then
      prodG := prodG.push (m.path, m.guards)
    if m.giantLists > 0 then
      gLists := gLists.push (m.path, m.giantLists)
  prodG := prodG.qsort (fun a b => a.2 > b.2)
  gLists := gLists.qsort (fun a b => a.2 > b.2)
  return { s with topProdGuardFiles := prodG, giantListFiles := gLists }

def checkRatchet (s : Summary) (r : Ratchet := currentRatchet)
    (allowZero : Array String := allowedHbZeroFiles) : List String := Id.run do
  let mut errs : List String := []
  for f in s.hbZeroFiles do
    unless allowZero.contains f do
      errs := errs ++ [s!"new unallowlisted `set_option maxHeartbeats 0` in {f}"]
  if s.hbZeroFiles.size > r.maxHbZeroFiles then
    errs := errs ++ [s!"maxHeartbeats 0 files ({s.hbZeroFiles.size}) exceeds ceiling ({r.maxHbZeroFiles})"]
  if s.hbExtreme > r.maxHbExtreme then
    errs := errs ++ [s!"maxHeartbeats >= 10M sites ({s.hbExtreme}) exceeds ceiling ({r.maxHbExtreme})"]
  if s.prodGuards > r.maxProdGuards then
    errs := errs ++ [s!"inline production #guard count ({s.prodGuards}) exceeds ceiling ({r.maxProdGuards})"]
  if s.totalGuards > r.maxTotalGuards then
    errs := errs ++ [s!"total #guard count ({s.totalGuards}) exceeds ceiling ({r.maxTotalGuards})"]
  if s.bareEvals > r.maxBareEvals then
    errs := errs ++ [s!"bare #eval count ({s.bareEvals}) exceeds ceiling ({r.maxBareEvals})"]
  if s.giantLists > r.maxGiantLists then
    errs := errs ++ [s!"giant numeric list literals >1000 elems ({s.giantLists}) exceeds ceiling ({r.maxGiantLists})"]
  return errs

def selfTest : IO Unit := do
  -- Adversarial negative controls: real violations must be detected.
  let badHb := scanText "Ix/NewFile.lean" "set_option maxHeartbeats 0 in\ndef f := 1\n"
  if badHb.hbZero != 1 then
    throw <| IO.userError "self-test missed `set_option maxHeartbeats 0`"
  let errsZero := checkRatchet (summarize #[badHb]) { maxHbZeroFiles := 0 } #[]
  if errsZero.isEmpty then
    throw <| IO.userError "self-test failed to reject unallowlisted maxHeartbeats 0"

  let badProdGuard := scanText "Ix/Core.lean" "#guard 1 + 1 == 2\n#eval 1 + 1\n"
  if !badProdGuard.isProd || badProdGuard.guards != 1 || badProdGuard.bareEvals != 1 then
    throw <| IO.userError "self-test missed inline prod #guard / bare #eval"

  let bigList := "def bytes : List UInt8 := [" ++
    (", ".intercalate (List.replicate 1005 "0x2a")) ++ "]\n"
  let badList := scanText "Ix/Blob.lean" bigList
  if badList.giantLists != 1 then
    throw <| IO.userError s!"self-test missed giant numeric List literal (got {badList.giantLists})"

  -- Positive controls: comments, strings, #guard_msgs in #eval, and Array literals must pass.
  let goodSrc :=
    "-- set_option maxHeartbeats 0\n" ++
    "/- #guard false -/\n" ++
    "def s := \"#guard 1 == 1\"\n" ++
    "#guard_msgs in\n#eval 1 + 1\n" ++
    "def arr := #[" ++ (", ".intercalate (List.replicate 1005 "1")) ++ "]\n"
  let good := scanText "Ix/Clean.lean" goodSrc
  if good.hbZero != 0 || good.guards != 0 || good.bareEvals != 0 || good.giantLists != 0 then
    throw <| IO.userError "self-test false positive on commented/quoted/array clean code"

  -- Test path classification.
  let testGuard := scanText "Tests/Foo.lean" "#guard true\n"
  if testGuard.isProd || testGuard.guards != 1 then
    throw <| IO.userError "self-test misclassified Tests/Foo.lean"

end CheckBuildHygiene

def main (args : List String) : IO UInt32 := do
  CheckBuildHygiene.selfTest
  if args == ["--self-test"] then
    IO.println "[build-hygiene] self-test passed."
    return 0
  let reportMode := args.contains "--report"
  let files ← CheckBuildHygiene.collectLeanFiles "."
  let mut metrics : Array CheckBuildHygiene.FileMetrics := Array.mkEmpty files.size
  for f in files do
    let raw ← IO.FS.readFile f
    metrics := metrics.push (CheckBuildHygiene.scanText f raw)
  let s := CheckBuildHygiene.summarize metrics
  let r := CheckBuildHygiene.currentRatchet
  if reportMode then
    IO.println s!"=== Build Hygiene Report ({s.files} .lean files) ==="
    IO.println s!"  maxHeartbeats 0 files   : {s.hbZeroFiles.size} / {r.maxHbZeroFiles}"
    for f in s.hbZeroFiles do IO.println s!"    - {f}"
    IO.println s!"  maxHeartbeats >= 10M    : {s.hbExtreme} / {r.maxHbExtreme}"
    IO.println s!"  inline prod #guard      : {s.prodGuards} / {r.maxProdGuards}"
    IO.println s!"  total #guard            : {s.totalGuards} / {r.maxTotalGuards}"
    IO.println s!"  bare #eval              : {s.bareEvals} / {r.maxBareEvals}"
    IO.println s!"  giant List literals     : {s.giantLists} / {r.maxGiantLists}"
    for (f, n) in s.giantListFiles do IO.println s!"    - {f}: {n}"
    IO.println "  Top 20 inline prod #guard files:"
    for (f, n) in s.topProdGuardFiles.extract 0 20 do
      IO.println s!"    - {n}  {f}"
  let errs := CheckBuildHygiene.checkRatchet s r
  unless errs.isEmpty do
    for e in errs do IO.eprintln s!"[build-hygiene] VIOLATION: {e}"
    IO.eprintln s!"[build-hygiene] FAILED: {errs.length} violation(s)."
    return 1
  IO.println s!"[build-hygiene] OK ({s.files} files): hb0={s.hbZeroFiles.size}/{r.maxHbZeroFiles}, hb>=10M={s.hbExtreme}/{r.maxHbExtreme}, prodGuards={s.prodGuards}/{r.maxProdGuards}, totalGuards={s.totalGuards}/{r.maxTotalGuards}, bareEvals={s.bareEvals}/{r.maxBareEvals}, giantLists={s.giantLists}/{r.maxGiantLists}"
  return 0
