import Lean
import Std.Data.HashSet

/-! # Documentation & Theorem-Name CI Lint (`Scripts/CheckDocs.lean`)

Fast pure-Lean documentation consistency linter (`lean --run Scripts/CheckDocs.lean`):
1. Verifies zero broken relative Markdown links across all non-archive `docs/**/*.md`.
2. Verifies zero known stale repo paths / retired namespace prefixes across non-archive `docs/**/*.md`
   (`IxVM/IxVM/`, `Refine/H3/`, `Ix/Cert/MultiStark/Pinned.lean`, `IxVMRefinement/`,
   `Ix/Cert/Aggr/HandwrittenAggrPcd.lean`, `Ix.Cert.Aggr.EndToEnd.`, `OuterCompiledSound.verify`,
   `OuterTiling2Key.outerTiling2`, `Release05.SecurityAudit`, `Release05.ClosureManifest`,
   unqualified `` `IxCCAiur/Frontend/ ``, unqualified `` `docs/trusted-externs.json` ``).
3. Verifies every cited `Ix.*`, `IxCCAiur.*`, `IxVM_A_Refinement.*`, `IxVM.Refinement.*`,
   `Refine.EndToEnd.*`, `Cryptix.CertiFRI.*`, `Cryptix.CertiWHIR.*`, `CryptixProofs.*`, and
   `IxCC.*` theorem / declaration / module name in `docs/claims.md` (and `docs/security.md`)
   resolves to a real declaration, namespace, or module in the repository's `.lean` files
   (including `../Cryptix` and `../Cryptix/Proofs`, using namespace-aware declaration parsing).

Optional flag:
- `--check-claim-policy`: additionally validate cited theorem names in `Ix/Cli/ClaimPolicy.lean`.
-/

namespace CheckDocs

open System (FilePath)

def hasSubstr (text pattern : String) : Bool :=
  (text.splitOn pattern).length > 1

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.'

def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

/-- Recursively collect files with extension `ext` under `dir`, skipping `skipDirs`. -/
partial def collectFiles (dir : FilePath) (ext : String) (skipDirs : List String) :
    IO (Array FilePath) := do
  if !(← dir.pathExists) then return #[]
  let mut out : Array FilePath := #[]
  let entries ← dir.readDir
  let sorted := entries.qsort fun a b => a.fileName < b.fileName
  for entry in sorted do
    let name := entry.fileName
    if name.startsWith "." || skipDirs.contains name then continue
    let p := entry.path
    if ← p.isDir then
      let sub ← collectFiles p ext skipDirs
      out := out ++ sub
    else if name.endsWith ext then
      out := out.push p
  return out

/-- Normalize a relative path by resolving `.` and `..` segments. -/
def normalizePath (p : FilePath) : FilePath := Id.run do
  let mut stack : Array String := #[]
  for comp in p.components do
    if comp == "." || comp == "" then
      continue
    else if comp == ".." then
      if stack.size > 0 && stack.back! != ".." then
        stack := stack.pop
      else
        stack := stack.push ".."
    else
      stack := stack.push comp
  if stack.isEmpty then FilePath.mk "."
  else FilePath.mk ("/".intercalate stack.toList)

/-- Extract all Markdown link targets `](...)` from a single line, returning `(target)` list. -/
def extractLinkTargets (line : String) : List String := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let mut i := 0
  let mut out : List String := []
  while i + 2 < n do
    if cs[i]! == ']' && cs[i + 1]! == '(' then
      let mut j := i + 2
      let mut depth := 1
      let mut buf : Array Char := #[]
      while j < n && depth > 0 do
        let c := cs[j]!
        if c == '(' then
          depth := depth + 1
          buf := buf.push c
        else if c == ')' then
          depth := depth - 1
          if depth > 0 then buf := buf.push c
        else
          buf := buf.push c
        j := j + 1
      if depth == 0 then
        out := (String.ofList buf.toList).trimAscii.toString :: out
      i := j
    else
      i := i + 1
  return out.reverse

/-- Strip `#anchor`, `?query`, and optional `"title"` from a Markdown link target. -/
def cleanLinkPath (target : String) : Option String :=
  let t := target.trimAscii.toString
  if t.isEmpty || t.startsWith "http://" || t.startsWith "https://" ||
     t.startsWith "mailto:" || t.startsWith "#" || t.startsWith "<http" then
    none
  else
    let noTitle := (t.splitOn " ").head?.getD ""
    let noAnchor := (noTitle.splitOn "#").head?.getD ""
    let noQuery := (noAnchor.splitOn "?").head?.getD ""
    if noQuery.isEmpty then none else some noQuery

/-- Check a single Markdown file for broken relative links. -/
def checkMarkdownLinks (doc : FilePath) (content : String) : IO (Array String) := do
  let mut errs : Array String := #[]
  let baseDir := doc.parent.getD "."
  let lines := content.splitOn "\n"
  let mut lineno := 1
  for line in lines do
    for rawTarget in extractLinkTargets line do
      if let some relPath := cleanLinkPath rawTarget then
        let resolved := normalizePath (baseDir / relPath)
        if !(← resolved.pathExists) then
          errs := errs.push s!"{doc}:{lineno}: broken relative link ({rawTarget}) -> {resolved}"
    lineno := lineno + 1
  return errs

/-- Known stale repo paths and non-existent theorem/module prefixes banned in non-archive docs. -/
def stalePatterns : List (String × String) := [
  ("IxVM/IxVM/", "renamed to IxVM_A/IxVM_A/"),
  ("Refine/H3/", "retired Refine/H3/ path"),
  ("Ix/Cert/MultiStark/Pinned.lean", "renamed to Ix/Cert/MultiStark/PinnedVerifier.lean / PinnedSoundness.lean"),
  ("IxVMRefinement/", "renamed to IxVM_A_Refinement/"),
  ("Ix/Cert/Aggr/HandwrittenAggrPcd.lean", "use Ix/Cert/Aggr/MultiStarkAggrPcd.lean"),
  ("Ix.Cert.Aggr.EndToEnd.", "namespace is Ix.Cert.Aggr (not Ix.Cert.Aggr.EndToEnd)"),
  ("OuterCompiledSound.verify", "namespace is Ix.Cert.MultiStark.OuterCompiled"),
  ("OuterTiling2Key.outerTiling2", "namespace is Ix.Cert.ProgramBridge"),
  ("Release05.SecurityAudit", "module/namespace is Ix.Cert.Security.SecurityAudit"),
  ("Release05.ClosureManifest", "module/namespace is Ix.Cert.Security.ClosureManifest"),
  ("`IxCCAiur/Frontend/", "full path is IxCCAiur/IxCCAiur/Frontend/"),
  ("`docs/trusted-externs.json`", "full path is IxCC/docs/trusted-externs.json")
]

/-- Check a single Markdown file for stale patterns. -/
def checkStalePatterns (doc : FilePath) (content : String) : Array String := Id.run do
  let mut errs : Array String := #[]
  let lines := content.splitOn "\n"
  let mut lineno := 1
  for line in lines do
    for (pat, hint) in stalePatterns do
      if hasSubstr line pat then
        errs := errs.push s!"{doc}:{lineno}: stale reference `{pat}` ({hint})"
    lineno := lineno + 1
  return errs

/-- Target qualified prefixes to validate against real Lean declarations/modules. -/
def trackedPrefixes : List String := [
  "Ix.",
  "IxCCAiur.",
  "IxVM_A_Refinement.",
  "IxVM.Refinement.",
  "Refine.EndToEnd.",
  "Cryptix.CertiFRI.",
  "Cryptix.CertiWHIR.",
  "CryptixProofs.",
  "IxCC."
]

/-- Extract backticked code spans from a line. -/
def extractBacktickSpans (line : String) : List String := Id.run do
  let parts := line.splitOn "`"
  let mut out : List String := []
  let mut idx := 0
  for p in parts do
    if idx % 2 == 1 then
      out := p :: out
    idx := idx + 1
  return out.reverse

/-- Check whether a backticked token is a qualified Lean theorem/module identifier we should resolve. -/
def parseTrackedIdent? (span : String) : Option String :=
  let s := span.trimAscii.toString
  if s.isEmpty || hasSubstr s " " || hasSubstr s "/" || hasSubstr s "{" ||
     hasSubstr s "}" || hasSubstr s "*" || hasSubstr s "(" || hasSubstr s ")" ||
     hasSubstr s ":" || hasSubstr s "<" || hasSubstr s ">" ||
     s.endsWith ".lean" || s.endsWith ".json" || s.endsWith ".keys" || s.endsWith ".txt" then
    none
  else
    let clean := if s.endsWith "." then (s.dropEnd 1).toString else s
    if trackedPrefixes.any (clean.startsWith ·) && clean.toList.all isIdentChar then
      some clean
    else
      none

/-- Extract all tracked qualified identifiers from backticked spans in a doc file. -/
def extractTrackedIdentsFromDoc (content : String) : Array (String × Nat) := Id.run do
  let mut out : Array (String × Nat) := #[]
  let mut seen : Std.HashSet String := {}
  let lines := content.splitOn "\n"
  let mut lineno := 1
  for line in lines do
    for span in extractBacktickSpans line do
      if let some ident := parseTrackedIdent? span then
        if !seen.contains ident then
          seen := seen.insert ident
          out := out.push (ident, lineno)
    lineno := lineno + 1
  return out

/-- Extract tracked qualified identifiers from string literals in a Lean file
    (used by optional `--check-claim-policy` to check printed `theorem:` attributions). -/
def extractTrackedIdentsFromLean (content : String) : Array (String × Nat) := Id.run do
  let mut out : Array (String × Nat) := #[]
  let mut seen : Std.HashSet String := {}
  let lines := content.splitOn "\n"
  let mut lineno := 1
  let mut inStr := false
  for line in lines do
    let cs := line.toList.toArray
    let n := cs.size
    let mut i := 0
    while i < n do
      let c := cs[i]!
      if c == '\\' && inStr && i + 1 < n then
        i := i + 2
        continue
      if c == '"' then
        inStr := !inStr
        i := i + 1
        continue
      if inStr && isIdentStart c then
        let mut j := i
        while j < n && isIdentChar cs[j]! do
          j := j + 1
        let tok := String.ofList (cs.extract i j).toList
        let tok := if tok.endsWith "." then (tok.dropEnd 1).toString else tok
        if trackedPrefixes.any (tok.startsWith ·) && !hasSubstr tok "'" && !seen.contains tok then
          if (tok.splitOn ".").length ≥ 3 then
            seen := seen.insert tok
            out := out.push (tok, lineno)
        i := j
      else
        i := i + 1
    lineno := lineno + 1
  return out

/-- Check whether `ident` corresponds directly to a `.lean` module file in the repo. -/
def moduleFileExists (ident : String) : IO Bool := do
  let rel := "/".intercalate (ident.splitOn ".") ++ ".lean"
  let candidates : List FilePath := [
    FilePath.mk rel,
    FilePath.mk ("IxCK/" ++ rel),
    FilePath.mk ("IxCC/" ++ rel),
    FilePath.mk ("IxCCAiur/" ++ rel),
    FilePath.mk ("IxCCAiur/IxCCAiur/Compression/" ++ rel),
    FilePath.mk ("IxVM_A/" ++ rel),
    FilePath.mk ("IxVM_A_Refinement/" ++ rel),
    FilePath.mk ("Aiur/" ++ rel),
    FilePath.mk ("MultiStark/" ++ rel),
    FilePath.mk ("../Cryptix/" ++ rel),
    FilePath.mk ("../Cryptix/Proofs/" ++ rel)
  ]
  -- Also handle `Ix.Kernel.*` living under `IxCK/Kernel/*`
  let extra : List FilePath :=
    if ident.startsWith "Ix.Kernel." then
      let tail := (ident.drop "Ix.".length).toString
      [FilePath.mk ("IxCK/" ++ "/".intercalate (tail.splitOn ".") ++ ".lean")]
    else if ident.startsWith "IxCC.Correct." then
      let tail := (ident.drop "IxCC.Correct.".length).toString
      [FilePath.mk ("IxCC/IxCCCorrect/" ++ "/".intercalate (tail.splitOn ".") ++ ".lean")]
    else if ident.startsWith "IxCC." then
      [FilePath.mk ("IxCC/" ++ rel)]
    else if ident.startsWith "IxVM.Refinement." then
      let tail := (ident.drop "IxVM.Refinement.".length).toString
      [FilePath.mk ("IxVM_A_Refinement/" ++ "/".intercalate (tail.splitOn ".") ++ ".lean")]
    else []
  for cand in candidates ++ extra do
    if ← cand.pathExists then
      return true
  return false

/-- Parse declarations and namespaces from a `.lean` file, returning whether any of
    `targets` (a set of exact full qualified names) appear in it. -/
def scanLeanFileForTargets (content : String) (targets : Std.HashSet String)
    (shortTargets : Std.HashSet String) : Array String := Id.run do
  let mut found : Array String := #[]
  let mut nsStack : Array String := #[]
  -- A section consumes an `end` but contributes no namespace component.
  let mut scopes : Array (String × Bool) := #[]
  let declKeywords : List String := [
    "theorem", "lemma", "def", "abbrev", "structure", "inductive", "class",
    "opaque", "axiom", "instance"
  ]
  let modifiers : List String := [
    "private", "protected", "public", "noncomputable", "partial", "unsafe"
  ]
  for rawLine in content.splitOn "\n" do
    let trimmed := rawLine.trimAsciiStart.toString
    if trimmed.isEmpty || trimmed.startsWith "--" then continue
    if trimmed.startsWith "namespace " then
      let rest := (trimmed.drop "namespace ".length).trimAsciiStart.toString
      let ns := (rest.splitOn " ").head?.getD ""
      if !ns.isEmpty then
        scopes := scopes.push (ns, true)
        nsStack := nsStack.push ns
        let fullNs := ".".intercalate nsStack.toList
        if targets.contains fullNs then found := found.push fullNs
        if targets.contains ns then found := found.push ns
      continue
    let scopeLine := ((trimmed.splitOn "--").headD "").trimAscii.toString
    let scope := (scopeLine.splitOn " ").filter fun t => !t.isEmpty
    match scope.dropWhile (fun t => t == "public" || t == "noncomputable" || t == "meta") with
    | ["section"] =>
      scopes := scopes.push ("", false)
      continue
    | ["section", label] =>
      if label.toList.all isIdentChar then scopes := scopes.push (label, false)
      continue
    | "end" :: rest =>
      if let some (label, isNamespace) := scopes.back? then
        if rest.isEmpty || rest == [label] then
          scopes := scopes.pop
          if isNamespace then nsStack := nsStack.pop
      continue
    | _ => pure ()
    -- Quick filter: skip lines that don't start with an attribute/modifier/decl keyword
    let tokens := ((trimmed.splitOn " ").filter (!·.isEmpty)).toArray
    let mut idx := 0
    while idx < tokens.size do
      let t := tokens[idx]!
      if t.startsWith "@[" then
        idx := idx + 1
        if !hasSubstr t "]" then
          while idx < tokens.size && !hasSubstr tokens[idx]! "]" do
            idx := idx + 1
          if idx < tokens.size then idx := idx + 1
      else if modifiers.contains t then
        idx := idx + 1
      else
        break
    if idx + 1 < tokens.size then
      let kw := tokens[idx]!
      let nameTok := tokens[idx + 1]!
      if declKeywords.contains kw then
        -- Strip trailing `:`, `(`, `{`, `[`, `=`, and universe suffix `.{u}` from declaration name
        let rawName := String.ofList (nameTok.toList.takeWhile isIdentChar)
        let name := if rawName.endsWith "." then (rawName.dropEnd 1).toString else rawName
        let lastSeg := (name.splitOn ".").getLast?.getD name
        if shortTargets.contains lastSeg || shortTargets.contains name then
          let fullName :=
            if nsStack.isEmpty then name
            else ".".intercalate nsStack.toList ++ "." ++ name
          if targets.contains fullName then
            found := found.push fullName
          if targets.contains name then
            found := found.push name
  return found

/-- Map a tracked identifier to prioritized directories to search first (fast path),
    followed by fallback root directories for its prefix. -/
def candidateDirsForIdent (ident : String) : List FilePath :=
  let segs := ident.splitOn "."
  let fastDir : List FilePath :=
    match segs with
    | "Ix" :: "Kernel" :: "Admission" :: _ => ["IxCK/Kernel/Admission"]
    | "Ix" :: "Kernel" :: _ => ["IxCK/Kernel"]
    | "Ix" :: "Cert" :: "MultiStark" :: _ => ["Ix/Cert/MultiStark"]
    | "Ix" :: "Cert" :: "Aggr" :: _ => ["Ix/Cert/Aggr"]
    | "Ix" :: "Cert" :: "ProgramBridge" :: _ => ["Ix/Cert/ProgramBridge"]
    | "Ix" :: "Cert" :: "Security" :: _ => ["Ix/Cert/Security"]
    | "Ix" :: "Cert" :: _ => ["Ix/Cert"]
    | "Ix" :: "Cli" :: _ => ["Ix/Cli"]
    | "Ix" :: "RoleBinding" :: _ => ["Ix/RoleBinding"]
    | "Ix" :: _ => ["Ix"]
    | "IxCCAiur" :: "IxVM" :: _ => ["IxCCAiur/IxCCAiur/IxVM"]
    | "IxCCAiur" :: "Frontend" :: _ => ["IxCCAiur/IxCCAiur/Frontend"]
    | "IxCCAiur" :: _ => ["IxCCAiur/IxCCAiur"]
    | "Refine" :: "EndToEnd" :: _ => ["IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd"]
    | "IxVM" :: "Refinement" :: "Endpoint" :: _ => ["IxVM_A_Refinement/Endpoint"]
    | "IxVM" :: "Refinement" :: _ => ["IxVM_A_Refinement"]
    | "IxVM_A_Refinement" :: _ => ["IxVM_A_Refinement"]
    | "Cryptix" :: "CertiFRI" :: "P3" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiFRI/P3",
       "../Cryptix/Cryptix/CertiFRI/P3"]
    | "Cryptix" :: "CertiFRI" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiFRI",
       "../Cryptix/Cryptix/CertiFRI",
       "../Cryptix/Cryptix/CertiFRI/P3"]
    | "Cryptix" :: "CertiWHIR" :: "P3" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiWHIR/P3",
       "../Cryptix/Cryptix/CertiWHIR/P3"]
    | "Cryptix" :: "CertiWHIR" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiWHIR",
       "../Cryptix/Cryptix/CertiWHIR"]
    | "CryptixProofs" :: "CertiWHIR" :: "P3" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiWHIR/P3"]
    | "CryptixProofs" :: "CertiWHIR" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiWHIR"]
    | "CryptixProofs" :: "CertiFRI" :: "P3" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiFRI/P3"]
    | "CryptixProofs" :: "CertiFRI" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiFRI"]
    | "CryptixProofs" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs"]
    | "CertiFri" :: "P3" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiFRI/P3",
       "../Cryptix/Cryptix/CertiFRI/P3"]
    | "CertiFri" :: _ =>
      ["../Cryptix/Proofs/CryptixProofs/CertiFRI",
       "../Cryptix/Cryptix/CertiFRI",
       "../Cryptix/Cryptix/CertiFRI/P3"]
    | "IxCC" :: "Correct" :: _ => ["IxCC/IxCCCorrect"]
    | "IxCC" :: "Recheck" :: _ => ["IxCC/IxCC/Recheck"]
    | "IxCC" :: "X86" :: _ => ["IxCC/IxCC/X86"]
    | "IxCC" :: _ => ["IxCC/IxCC", "IxCC/IxCCCorrect", "IxCC/IxCCGrounding", "IxCC/IxMP"]
    | _ => []
  let fallback : List FilePath :=
    if ident.startsWith "Ix." then ["Ix", "IxCK/Kernel"]
    else if ident.startsWith "IxCCAiur." || ident.startsWith "Refine." then ["IxCCAiur/IxCCAiur"]
    else if ident.startsWith "IxVM." || ident.startsWith "IxVM_A_Refinement." then
      ["IxVM_A_Refinement", "IxVM_A/IxVM_A"]
    else if ident.startsWith "Cryptix." || ident.startsWith "Cryptix.CertiFRI." ||
        ident.startsWith "Cryptix.CertiWHIR." || ident.startsWith "CryptixProofs." then
      ["../Cryptix/Proofs",
       "../Cryptix/Cryptix"]
    else if ident.startsWith "IxCC." then
      ["IxCC/IxCC", "IxCC/IxCCCorrect", "IxCC/IxCCGrounding", "IxCC/IxMP"]
    else []
  Id.run do
    let mut dedup : List FilePath := []
    for d in fastDir ++ fallback do
      if !dedup.contains d then dedup := dedup ++ [d]
    return dedup

/-- Resolve a set of tracked identifiers against the repository's `.lean` files.
    Returns the array of unresolved `(ident, sourceDesc)` pairs. -/
def resolveIdentifiers (items : Array (String × String)) : IO (Array (String × String)) := do
  let mut remaining : Std.HashSet String := {}
  let mut shortSet : Std.HashSet String := {}
  let mut srcMap : Std.HashMap String String := {}
  -- Step 1: Resolve direct module files first
  for (ident, loc) in items do
    if ← moduleFileExists ident then
      continue
    remaining := remaining.insert ident
    srcMap := srcMap.insert ident loc
    let lastSeg := (ident.splitOn ".").getLast?.getD ident
    shortSet := shortSet.insert lastSeg

  if remaining.isEmpty then return #[]

  -- Step 2: Gather prioritized fast-path directories across all remaining identifiers
  let mut fastDirs : List FilePath := []
  for ident in remaining.toList do
    if let some d := (candidateDirsForIdent ident).head? then
      if !fastDirs.contains d then fastDirs := fastDirs ++ [d]

  let mut scannedFiles : Std.HashSet String := {}
  let scanDir := fun (d : FilePath) (rem : Std.HashSet String) (scanned : Std.HashSet String) => do
    let mut r := rem
    let mut sc := scanned
    let files ← collectFiles d ".lean" [".lake", ".git", "target"]
    for f in files do
      if r.isEmpty then break
      let key := f.toString
      if sc.contains key then continue
      sc := sc.insert key
      let content ← IO.FS.readFile f
      -- Fast pre-filter: check if at least one unresolved short name or namespace appears in file
      let mut hit := false
      for s in r.toList do
        let lastSeg := (s.splitOn ".").getLast?.getD s
        if hasSubstr content lastSeg then
          hit := true
          break
      if hit then
        let found := scanLeanFileForTargets content r shortSet
        for name in found do
          r := r.erase name
    return (r, sc)

  for d in fastDirs do
    if remaining.isEmpty then break
    let (r', sc') ← scanDir d remaining scannedFiles
    remaining := r'
    scannedFiles := sc'

  -- Step 3: If anything is still unresolved, scan all fallback directories for those identifiers
  if !remaining.isEmpty then
    let mut fallbackDirs : List FilePath := []
    for ident in remaining.toList do
      for d in candidateDirsForIdent ident do
        if !fallbackDirs.contains d then fallbackDirs := fallbackDirs ++ [d]
    for d in fallbackDirs do
      if remaining.isEmpty then break
      let (r', sc') ← scanDir d remaining scannedFiles
      remaining := r'
      scannedFiles := sc'

  let mut unresolved : Array (String × String) := #[]
  for ident in remaining.toList.mergeSort (· < ·) do
    unresolved := unresolved.push (ident, srcMap.getD ident "")
  return unresolved

/-- Built-in self-test verifying that broken links, stale patterns, and bogus `EndToEnd` names
    are all detected by the linter. -/
def selfTest : IO Unit := do
  let sample := String.intercalate "\n" ["namespace Test.Outer", "/- A document can describe a",
    "section stored under an address. -/", "section", "noncomputable section Nested", "theorem first : True := trivial", "end Nested",
    "end -- section", "theorem second : True := trivial", "end Test.Outer",
    "theorem outside : True := trivial"]
  let found := scanLeanFileForTargets sample
    (.ofList ["Test.Outer.first", "Test.Outer.second", "Test.Outer.outside"])
    (.ofList ["first", "second", "outside"])
  unless found == #["Test.Outer.first", "Test.Outer.second"] do
    throw <| IO.userError "self-test failed: sections corrupted the enclosing theorem namespace"
  let badLink ← checkMarkdownLinks "docs/claims.md" "See [broken](does-not-exist-xyz.md)."
  if badLink.isEmpty then
    throw <| IO.userError "self-test failed: broken relative link was not detected"
  let badStale := checkStalePatterns "docs/claims.md"
    "Old `IxVM/IxVM/Source/IxVM.lean` and `Ix.Cert.Aggr.EndToEnd.aggregated_root_sound`."
  if badStale.size < 2 then
    throw <| IO.userError "self-test failed: stale path/prefix was not detected"
  let badThm ← resolveIdentifiers #[("Ix.Cert.Aggr.EndToEnd.aggregated_root_sound", "self-test")]
  if badThm.isEmpty then
    throw <| IO.userError "self-test failed: non-existent EndToEnd theorem name was not rejected"
  let goodThm ← resolveIdentifiers #[("Ix.Cert.Aggr.aggregated_root_sound", "self-test")]
  if !goodThm.isEmpty then
    throw <| IO.userError "self-test failed: real theorem Ix.Cert.Aggr.aggregated_root_sound failed to resolve"

end CheckDocs

open CheckDocs in
def main (args : List String) : IO UInt32 := do
  let checkClaimPolicy := args.contains "--check-claim-policy"
  selfTest

  let mut docFiles : Array System.FilePath := #["README.md", "AGENTS.md"]
  let docDirs : List System.FilePath := ["docs", "skills"]
  for dir in docDirs do
    let found ← collectFiles dir ".md" ["archive", "assets"]
    docFiles := docFiles ++ found
  if docFiles.isEmpty then
    IO.eprintln "error: no docs files found (run from repo root)"
    return 1

  let mut linkErrors : Array String := #[]
  let mut staleErrors : Array String := #[]
  for doc in docFiles do
    let content ← IO.FS.readFile doc
    linkErrors := linkErrors ++ (← checkMarkdownLinks doc content)
    staleErrors := staleErrors ++ checkStalePatterns doc content

  -- Validate every cited tracked theorem/module identifier in docs/claims.md,
  -- docs/security.md, docs/cli.md, and skills/ix-formal-proving/*.md
  let mut toResolve : Array (String × String) := #[]
  let mut seenIdent : Std.HashSet String := {}
  let identDocs : List System.FilePath := [
    "docs/claims.md", "docs/security.md", "docs/cli.md",
    "skills/ix-formal-proving/SKILL.md",
    "skills/ix-formal-proving/references/errors.md",
    "skills/ix-formal-proving/references/large.md",
    "skills/ix-formal-proving/references/lemmas.md"
  ]
  for targetDoc in identDocs do
    if ← targetDoc.pathExists then
      let content ← IO.FS.readFile targetDoc
      for (ident, lineno) in extractTrackedIdentsFromDoc content do
        if !seenIdent.contains ident then
          seenIdent := seenIdent.insert ident
          toResolve := toResolve.push (ident, s!"{targetDoc}:{lineno}")

  if checkClaimPolicy then
    let cpPath : System.FilePath := "Ix/Cli/ClaimPolicy.lean"
    let cpContent ← IO.FS.readFile cpPath
    for (ident, lineno) in extractTrackedIdentsFromLean cpContent do
      if !seenIdent.contains ident then
        seenIdent := seenIdent.insert ident
        toResolve := toResolve.push (ident, s!"{cpPath}:{lineno}")
    let ledgerPath : System.FilePath := "Ix/Ledger/AcceptPaths.lean"
    let ledgerContent ← IO.FS.readFile ledgerPath
    for i in [0:84] do
      let n := i + 1
      let idStr := if n < 10 then s!"\"R0{n}\"" else s!"\"R{n}\""
      if !hasSubstr ledgerContent idStr then
        staleErrors := staleErrors.push s!"{ledgerPath}: missing accept-path ledger entry {idStr}"
    for (ident, lineno) in extractTrackedIdentsFromLean ledgerContent do
      if !seenIdent.contains ident then
        seenIdent := seenIdent.insert ident
        toResolve := toResolve.push (ident, s!"{ledgerPath}:{lineno}")

  let unresolved ← resolveIdentifiers toResolve

  for e in linkErrors do IO.eprintln s!"[link] {e}"
  for e in staleErrors do IO.eprintln s!"[stale] {e}"
  for (ident, loc) in unresolved do
    IO.eprintln s!"[theorem] {loc}: unresolved Lean declaration/module `{ident}`"

  let totalErrors := linkErrors.size + staleErrors.size + unresolved.size
  if totalErrors > 0 then
    IO.eprintln s!"CheckDocs FAILED: {linkErrors.size} broken link(s), {staleErrors.size} stale ref(s), {unresolved.size} unresolved theorem/module name(s)"
    return 1

  IO.println s!"CheckDocs OK: {docFiles.size} docs checked (0 broken links, 0 stale refs), {toResolve.size} cited Lean declarations/modules resolved."
  return 0
