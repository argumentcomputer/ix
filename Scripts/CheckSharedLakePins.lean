import Lean
import Std.Data.HashMap

/-! # Shared Lake pin & Rust verifier revision check (`Scripts/CheckSharedLakePins.lean`)

Rejects conflicting git checkouts in any `packagesDir` shared across workspace
Lake projects, and verifies that Lean's `cryptix` / `cryptix-proofs` pins in
`lake-manifest.json` match Rust's `multi-stark` dependency in `Cargo.toml`
(either matching git URL+rev or matching relative `../Cryptix` path pins).

Pure Lean 4 replacement for `Scripts/CheckSharedLakePins.py`.

Usage:
  `lean --run Scripts/CheckSharedLakePins.lean [--self-test]`
-/

namespace CheckSharedLakePins

open System (FilePath)

private def stripGitSuffix (url : String) : String :=
  if url.endsWith ".git" then (url.dropEnd 4).toString else url

private def stripGuillemets (s : String) : String := Id.run do
  let mut cs := s.toList
  while cs.head? == some '«' || cs.head? == some '»' do
    cs := cs.tail
  cs := cs.reverse
  while cs.head? == some '«' || cs.head? == some '»' do
    cs := cs.tail
  return String.ofList cs.reverse

/-- Strip an unquoted trailing `# ...` TOML comment. -/
private def stripTomlComment (line : String) : String := Id.run do
  let mut inDouble := false
  let mut inSingle := false
  let mut escaped := false
  let mut out : Array Char := #[]
  for c in line.toList do
    if escaped then
      out := out.push c
      escaped := false
    else if inDouble && c == '\\' then
      out := out.push c
      escaped := true
    else if c == '"' && !inSingle then
      inDouble := !inDouble
      out := out.push c
    else if c == '\'' && !inDouble then
      inSingle := !inSingle
      out := out.push c
    else if c == '#' && !inDouble && !inSingle then
      break
    else
      out := out.push c
  return (String.ofList out.toList).trimAscii.toString

/-- Parse a quoted TOML basic or literal string at the start of `s`, returning `(value, rest)`. -/
private def parseTomlString? (s : String) : Option (String × String) := Id.run do
  let t := s.trimAsciiStart.toString
  match t.toList with
  | '"' :: cs =>
    let mut out : Array Char := #[]
    let mut rem := cs
    let mut escaped := false
    while !rem.isEmpty do
      let c := rem.head!
      rem := rem.tail
      if escaped then
        let decoded := match c with
          | 'n' => '\n'
          | 't' => '\t'
          | 'r' => '\r'
          | '"' => '"'
          | '\\' => '\\'
          | other => other
        out := out.push decoded
        escaped := false
      else if c == '\\' then
        escaped := true
      else if c == '"' then
        return some (String.ofList out.toList, String.ofList rem)
      else
        out := out.push c
    return none
  | '\'' :: cs =>
    let mut out : Array Char := #[]
    let mut rem := cs
    while !rem.isEmpty do
      let c := rem.head!
      rem := rem.tail
      if c == '\'' then
        return some (String.ofList out.toList, String.ofList rem)
      else
        out := out.push c
    return none
  | _ => return none

/-- Extract string-valued fields from a TOML inline table `{ k = "v", ... }`. -/
private def parseInlineTableStrings (rhs : String) : Except String (Std.HashMap String String) := do
  let t := rhs.trimAscii.toString
  unless t.startsWith "{" && t.endsWith "}" do
    throw s!"expected inline table '\{...}', got: {t}"
  let inner := ((t.drop 1).dropEnd 1).toString
  -- Split by commas outside quotes/brackets.
  let mut entries : Array String := #[]
  let mut cur : Array Char := #[]
  let mut inDouble := false
  let mut inSingle := false
  let mut escaped := false
  let mut depth : Nat := 0
  for c in inner.toList do
    if escaped then
      cur := cur.push c
      escaped := false
    else if inDouble && c == '\\' then
      cur := cur.push c
      escaped := true
    else if c == '"' && !inSingle then
      inDouble := !inDouble
      cur := cur.push c
    else if c == '\'' && !inDouble then
      inSingle := !inSingle
      cur := cur.push c
    else if !inDouble && !inSingle then
      if c == '{' || c == '[' then
        depth := depth + 1
        cur := cur.push c
      else if c == '}' || c == ']' then
        depth := depth - 1
        cur := cur.push c
      else if c == ',' && depth == 0 then
        entries := entries.push (String.ofList cur.toList)
        cur := #[]
      else
        cur := cur.push c
    else
      cur := cur.push c
  if !cur.isEmpty then
    entries := entries.push (String.ofList cur.toList)
  let mut map : Std.HashMap String String := {}
  for entry in entries do
    let e := entry.trimAscii.toString
    if e.isEmpty then continue
    match e.splitOn "=" with
    | k :: v :: rest =>
      let key := k.trimAscii.toString
      let val := ("=".intercalate (v :: rest)).trimAscii.toString
      if let some (strVal, trailing) := parseTomlString? val then
        if trailing.trimAscii.toString.isEmpty then
          map := map.insert key strVal
    | _ => pure ()
  return map

/-- Extracted `multi-stark` dependency source from `[workspace.dependencies]` in `Cargo.toml`. -/
inductive MultiStarkPin where
  | git (url rev : String)
  | path (dir : String)
  deriving BEq, Repr

/-- Extract `multi-stark` source for `[workspace.dependencies]` from `Cargo.toml`. -/
def parseCargoMultiStark (cargoToml : String) : Except String MultiStarkPin := do
  let mut curSection := ""
  let mut subGit? : Option String := none
  let mut subRev? : Option String := none
  let mut subPath? : Option String := none
  for rawLine in cargoToml.splitOn "\n" do
    let line := stripTomlComment rawLine
    if line.isEmpty then continue
    if line.startsWith "[" && line.endsWith "]" && !line.startsWith "[[" then
      curSection := ((line.drop 1).dropEnd 1).toString.trimAscii.toString
      continue
    if curSection == "workspace.dependencies" then
      match line.splitOn "=" with
      | k :: v :: rest =>
        let key := k.trimAscii.toString
        if key == "multi-stark" || key == "\"multi-stark\"" || key == "'multi-stark'" then
          let rhs := ("=".intercalate (v :: rest)).trimAscii.toString
          let fields ← parseInlineTableStrings rhs
          if let some p := fields["path"]? then
            return .path p
          let some git := fields["git"]?
            | throw "Cargo.toml: [workspace.dependencies].multi-stark missing 'git' or 'path'"
          let some rev := fields["rev"]?
            | throw "Cargo.toml: [workspace.dependencies].multi-stark missing 'rev'"
          return .git git rev
      | _ => pure ()
    else if curSection == "workspace.dependencies.multi-stark" ||
            curSection == "workspace.dependencies.\"multi-stark\"" then
      match line.splitOn "=" with
      | k :: v :: rest =>
        let key := k.trimAscii.toString
        let val := ("=".intercalate (v :: rest)).trimAscii.toString
        if let some (s, trailing) := parseTomlString? val then
          if trailing.trimAscii.toString.isEmpty then
            if key == "git" then subGit? := some s
            else if key == "rev" then subRev? := some s
            else if key == "path" then subPath? := some s
      | _ => pure ()
  if let some p := subPath? then
    return .path p
  match subGit?, subRev? with
  | some git, some rev => return .git git rev
  | _, _ => throw "Cargo.toml: could not find [workspace.dependencies] multi-stark entry"

/-- Normalize a filesystem path lexically (collapsing `.` and `..`), preserving leading `/`. -/
def normalizePath (p : FilePath) : String := Id.run do
  let raw := p.toString
  let isAbs := raw.startsWith "/"
  let mut stack : Array String := #[]
  for seg in raw.splitOn "/" do
    if seg.isEmpty || seg == "." then
      continue
    else if seg == ".." then
      if stack.size > 0 && stack.back! != ".." then
        stack := stack.pop
      else if !isAbs then
        stack := stack.push ".."
    else
      stack := stack.push seg
  let joined := "/".intercalate stack.toList
  return if isAbs then "/" ++ joined else if joined.isEmpty then "." else joined

structure GitPin where
  url : String
  rev : String
  subDir? : Option String
  deriving BEq, Repr

private def formatPin (p : GitPin) : String :=
  let subStr := match p.subDir? with
    | some s => s!"some {repr s}"
    | none => "none"
  s!"({repr p.url}, {repr p.rev}, {subStr})"

structure ManifestInput where
  path : String
  parentAbs : String
  content : String

/-- Pure validation of `Cargo.toml` and all discovered `lake-manifest.json` payloads. -/
def validateManifests (cargoToml : String) (rootManifest : ManifestInput)
    (otherManifests : Array ManifestInput) : Except String Unit := do
  let rustPin ← parseCargoMultiStark cargoToml
  let rootJson ← (Lean.Json.parse rootManifest.content).mapError fun e =>
    s!"{rootManifest.path}: invalid JSON: {e}"
  let rootPkgs ← (rootJson.getObjVal? "packages" >>= Lean.Json.getArr?).mapError fun e =>
    s!"{rootManifest.path}: packages: {e}"
  for targetName in ["cryptix", "cryptix-proofs"] do
    let found? := rootPkgs.find? fun item =>
      match item.getObjValAs? String "name" with
      | .ok n => stripGuillemets n == targetName
      | .error _ => false
    let some lean := found?
      | throw s!"{rootManifest.path}: missing required package '{targetName}'"
    match rustPin with
    | .git rustGit rustRev =>
      let leanRev ← (lean.getObjValAs? String "rev").mapError fun e =>
        s!"{rootManifest.path}: {targetName}.rev: {e}"
      let leanUrl ← (lean.getObjValAs? String "url").mapError fun e =>
        s!"{rootManifest.path}: {targetName}.url: {e}"
      if leanRev != rustRev || stripGitSuffix leanUrl != stripGitSuffix rustGit then
        throw s!"{targetName} and Rust multi-stark must use the same repository and revision"
    | .path rustDir =>
      let leanType ← (lean.getObjValAs? String "type").mapError fun e =>
        s!"{rootManifest.path}: {targetName}.type: {e}"
      if leanType != "path" then
        throw s!"{targetName} must use a path pin when Rust multi-stark uses path '{rustDir}'"
      let leanDir ← (lean.getObjValAs? String "dir").mapError fun e =>
        s!"{rootManifest.path}: {targetName}.dir: {e}"
      let expectedDir := if targetName == "cryptix" then
        normalizePath (FilePath.mk rustDir / "..")
      else
        normalizePath (FilePath.mk rustDir / ".." / "Proofs")
      if normalizePath (FilePath.mk leanDir) != expectedDir then
        throw s!"{targetName}.dir '{leanDir}' does not match Rust multi-stark path '{rustDir}'"
  let mut pins : Std.HashMap (String × String) (String × GitPin) := {}
  let allManifests := #[rootManifest] ++ otherManifests
  for mf in allManifests do
    let data ← (Lean.Json.parse mf.content).mapError fun e =>
      s!"{mf.path}: invalid JSON: {e}"
    let packagesDir ← (data.getObjValAs? String "packagesDir").mapError fun e =>
      s!"{mf.path}: packagesDir: {e}"
    let pkgs ← (data.getObjVal? "packages" >>= Lean.Json.getArr?).mapError fun e =>
      s!"{mf.path}: packages: {e}"
    let directory := normalizePath (FilePath.mk mf.parentAbs / packagesDir)
    for pkg in pkgs do
      let pkgType ← (pkg.getObjValAs? String "type").mapError fun e =>
        s!"{mf.path}: package.type: {e}"
      if pkgType != "git" then continue
      let name ← (pkg.getObjValAs? String "name").mapError fun e =>
        s!"{mf.path}: package.name: {e}"
      let url ← (pkg.getObjValAs? String "url").mapError fun e =>
        s!"{mf.path}: package {name}.url: {e}"
      let rev ← (pkg.getObjValAs? String "rev").mapError fun e =>
        s!"{mf.path}: package {name}.rev: {e}"
      let subDir? ← match pkg.getObjVal? "subDir" with
        | .error _ => pure none
        | .ok .null => pure none
        | .ok (.str s) => pure (some s)
        | .ok other => throw s!"{mf.path}: package {name}.subDir: expected string or null, got {other}"
      let key := (directory, name)
      let checkout : GitPin := { url, rev, subDir? }
      match pins[key]? with
      | none =>
        pins := pins.insert key (mf.path, checkout)
      | some (source, expected) =>
        if checkout != expected then
          throw s!"Conflicting pins for {name} in {directory}\n  {source} pins {formatPin expected}\n  {mf.path} pins {formatPin checkout}"

def selfTest : IO Unit := do
  let goodCargo := "[workspace.dependencies]\nmulti-stark = { git = \"https://example.com/Cryptix.git\", rev = \"aaa\" }\n"
  let goodRoot : ManifestInput := {
    path := "/repo/lake-manifest.json"
    parentAbs := "/repo"
    content := "{\"packagesDir\": \".lake/packages\", \"packages\": [" ++
      "{\"type\": \"git\", \"name\": \"cryptix\", \"url\": \"https://example.com/Cryptix\", \"rev\": \"aaa\", \"subDir\": null}," ++
      "{\"type\": \"git\", \"name\": \"«cryptix-proofs»\", \"url\": \"https://example.com/Cryptix\", \"rev\": \"aaa\", \"subDir\": \"Proofs\"}]}"
  }
  let goodSub : ManifestInput := {
    path := "/repo/Sub/lake-manifest.json"
    parentAbs := "/repo/Sub"
    content := "{\"packagesDir\": \"../.lake/packages\", \"packages\": [" ++
      "{\"type\": \"git\", \"name\": \"cryptix\", \"url\": \"https://example.com/Cryptix\", \"rev\": \"aaa\", \"subDir\": null}]}"
  }
  match validateManifests goodCargo goodRoot #[goodSub] with
  | .ok () => pure ()
  | .error e => throw <| IO.userError s!"CheckSharedLakePins self-test rejected valid input: {e}"
  -- Positive control: matching relative path pins
  let goodPathCargo := "[workspace.dependencies]\nmulti-stark = { path = \"../Cryptix/multi-stark\" }\n"
  let goodPathRoot : ManifestInput := {
    path := "/repo/lake-manifest.json"
    parentAbs := "/repo"
    content := "{\"packagesDir\": \".lake/packages\", \"packages\": [" ++
      "{\"type\": \"path\", \"name\": \"cryptix\", \"dir\": \"../Cryptix\"}," ++
      "{\"type\": \"path\", \"name\": \"«cryptix-proofs»\", \"dir\": \"../Cryptix/Proofs\"}]}"
  }
  match validateManifests goodPathCargo goodPathRoot #[] with
  | .ok () => pure ()
  | .error e => throw <| IO.userError s!"CheckSharedLakePins self-test rejected valid path input: {e}"
  -- Negative control 1: Rust/Lean revision mismatch
  let badCargo := "[workspace.dependencies]\nmulti-stark = { git = \"https://example.com/Cryptix.git\", rev = \"bbb\" }\n"
  match validateManifests badCargo goodRoot #[] with
  | .error _ => pure ()
  | .ok () => throw <| IO.userError "CheckSharedLakePins self-test missed Rust/Lean rev mismatch"
  -- Negative control 2: Conflicting git pin in shared packagesDir
  let badSub : ManifestInput := {
    path := "/repo/Sub/lake-manifest.json"
    parentAbs := "/repo/Sub"
    content := "{\"packagesDir\": \"../.lake/packages\", \"packages\": [" ++
      "{\"type\": \"git\", \"name\": \"cryptix\", \"url\": \"https://example.com/Cryptix\", \"rev\": \"ccc\", \"subDir\": null}]}"
  }
  match validateManifests goodCargo goodRoot #[badSub] with
  | .error _ => pure ()
  | .ok () => throw <| IO.userError "CheckSharedLakePins self-test missed conflicting shared pin"
  -- Negative control 3: Separate packagesDir is allowed to differ
  let sepSub : ManifestInput := {
    path := "/repo/Sub/lake-manifest.json"
    parentAbs := "/repo/Sub"
    content := "{\"packagesDir\": \".lake/packages\", \"packages\": [" ++
      "{\"type\": \"git\", \"name\": \"cryptix\", \"url\": \"https://example.com/Cryptix\", \"rev\": \"ccc\", \"subDir\": null}]}"
  }
  match validateManifests goodCargo goodRoot #[sepSub] with
  | .ok () => pure ()
  | .error e => throw <| IO.userError s!"CheckSharedLakePins self-test rejected disjoint packagesDir: {e}"

def check (root : FilePath) : IO Unit := do
  let realRoot ← IO.FS.realPath root
  let cargoToml ← IO.FS.readFile (realRoot / "Cargo.toml")
  let rootManifestPath := realRoot / "lake-manifest.json"
  let rootManifest : ManifestInput := {
    path := rootManifestPath.toString
    parentAbs := realRoot.toString
    content := ← IO.FS.readFile rootManifestPath
  }
  let entries ← realRoot.readDir
  let sorted := entries.qsort fun a b => a.fileName < b.fileName
  let mut others : Array ManifestInput := #[]
  for entry in sorted do
    let child := entry.path
    match ← child.symlinkMetadata.toBaseIO with
    | .ok m =>
      if m.type == .symlink || m.type != .dir then continue
    | .error _ => continue
    let mfPath := child / "lake-manifest.json"
    if ← mfPath.pathExists then
      let realChild ← IO.FS.realPath child
      others := others.push {
        path := mfPath.toString
        parentAbs := realChild.toString
        content := ← IO.FS.readFile mfPath
      }
  match validateManifests cargoToml rootManifest others with
  | .ok () => pure ()
  | .error e => throw <| IO.userError e

end CheckSharedLakePins

def main (args : List String) : IO UInt32 := do
  CheckSharedLakePins.selfTest
  match args with
  | ["--self-test"] =>
    IO.println "[shared-lake-pins] self-test passed."
    return 0
  | [] =>
    try
      CheckSharedLakePins.check (System.FilePath.mk ".")
      return 0
    catch e =>
      IO.eprintln e.toString
      return 1
  | [dir] =>
    try
      CheckSharedLakePins.check (System.FilePath.mk dir)
      return 0
    catch e =>
      IO.eprintln e.toString
      return 1
  | _ =>
    IO.eprintln "usage: CheckSharedLakePins.lean [--self-test | ROOT_DIR]"
    return 2
