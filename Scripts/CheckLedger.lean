import Lean
import Std.Data.HashSet
import Std.Data.HashMap

/-! # Accept-Surface Ledger Checker (`Scripts/CheckLedger.lean`)

Standalone pure-Lean validator for `tools/accept-ledger.json` (requires only the Lean
standard library via `import Lean`, with no workspace `.olean` builds).

Checks performed:
1. JSON syntax and top-level envelope (`format = "ix-accept-ledger/1"`, `schema_version = 1`,
   `entries` array, no unknown root fields).
2. Entry schema completeness: exact required fields, valid field types, valid `ap_ref`
   (`null` or `AP01`..`AP36`), valid `disposition` and `status` enums, and compatible
   `(disposition, status)` pairs.
3. Exact contiguous sorted ID set `R01`..`R84` (84 entries, no duplicates, no gaps).
4. Every `release` entry with `status == "proved"` has a non-null `theorem` and non-empty
   `verdict_fn`, and the named declaration resolves to a `theorem` or `lemma` in the repo.
5. Every `zk_in_progress` entry has `status == "exempt_zk_0_5"` and makes no positive
   privacy or hiding claim.
6. No `theorem` field contains `sorry`, `TopoShardOrdered`, or `ChildKnowledgeAfter`, and
   no resolved `theorem` declaration contains `sorry`/`sorryAx`/`admit` or references
   `TopoShardOrdered`, `ChildKnowledgeAfter`, `PcdCompiledLeafShardedTopoFails`, or
   `PcdCompiledLeafShardedTopoRootFails` in its statement header.

Modes:
- `--report-only` (default): exits `0` when schema and invariants pass, printing the
  `(disposition, status)` summary table and every `release` entry not yet `"proved"`.
- `--enforce`: exits `1` if any `release` entry has `status != "proved"` or any `theorem`
  fails checks (missing declaration, wrong kind, banned predicate, or `sorry`/`admit`).
- `--self-test`: runs built-in positive and negative unit tests and exits `0` iff all pass.
- `--ledger <path>`: override the default ledger path (`tools/accept-ledger.json`).
-/

namespace CheckLedger

open Lean
open System (FilePath)

def defaultLedgerPath : FilePath := FilePath.mk "tools/accept-ledger.json"
def expectedFormat : String := "ix-accept-ledger/1"
def expectedSchemaVersion : Nat := 1
def expectedEntryCount : Nat := 84

def allowedRootFields : List String :=
  ["format", "schema_version", "entries"]

def requiredEntryFields : List String :=
  [ "id", "ap_ref", "command", "disposition", "status", "theorem",
    "underlying_theorem", "verdict_fn", "blocked_on", "assumptions", "notes" ]

def validDispositions : List String :=
  ["release", "ix_dev", "remove", "relabel", "zk_in_progress"]

def validStatuses : List String :=
  [ "proved", "gap_glue", "gap_upstream", "gap_blocked",
    "pending_move", "pending_relabel", "exempt_zk_0_5" ]

def validStatusesForDisposition (d : String) : List String :=
  match d with
  | "release" => ["proved", "gap_glue", "gap_upstream", "gap_blocked"]
  | "ix_dev" => ["pending_move"]
  | "remove" => ["pending_move"]
  | "relabel" => ["pending_relabel"]
  | "zk_in_progress" => ["exempt_zk_0_5"]
  | _ => []

def bannedTheoremFieldSubstrings : List String :=
  ["sorry", "TopoShardOrdered", "ChildKnowledgeAfter"]

def bannedHeaderSubstrings : List (String × String) :=
  [ ("TopoShardOrdered", "TopoShardOrdered"),
    ("ChildKnowledgeAfter", "ChildKnowledgeAfter"),
    ("PcdCompiledLeafShardedTopoFails", "PcdCompiledLeafShardedTopoFails (hides TopoShardOrdered)"),
    ("PcdCompiledLeafShardedTopoRootFails", "PcdCompiledLeafShardedTopoRootFails (hides TopoShardOrdered)") ]

def bannedBodyTokens : List String :=
  ["sorry", "sorryAx", "admit"]

def declKeywords : List String :=
  [ "theorem", "lemma", "def", "abbrev", "structure", "inductive", "class",
    "opaque", "axiom", "instance" ]

def declModifiers : List String :=
  [ "private", "protected", "public", "noncomputable", "partial", "unsafe",
    "scoped", "local", "meta" ]

def topLevelBoundaryKeywords : List String :=
  declKeywords ++ declModifiers ++
  [ "namespace", "end", "section", "variable", "open", "attribute", "set_option",
    "include", "omit", "universe", "import", "example", "mutual", "macro",
    "syntax", "elab", "notation", "infix", "infixl", "infixr", "prefix", "postfix",
    "deriving", "initialize", "run_cmd", "macro_rules", "declare_syntax_cat",
    "module", "export", "register_option", "builtin_initialize", "gen_injective_theorems" ]

def hasSubstr (text pattern : String) : Bool :=
  if pattern.isEmpty then false else (text.splitOn pattern).length > 1

def toLowerStr (s : String) : String :=
  String.ofList (s.toList.map Char.toLower)

def replaceSubstr (text pattern repl : String) : String :=
  if pattern.isEmpty then text else repl.intercalate (text.splitOn pattern)

def padRight (s : String) (w : Nat) : String :=
  s ++ String.ofList (List.replicate (w - s.length) ' ')

def padLeft (s : String) (w : Nat) : String :=
  String.ofList (List.replicate (w - s.length) ' ') ++ s

def formatTwoDigit (prefixStr : String) (n : Nat) : String :=
  if n < 10 then s!"{prefixStr}0{n}" else s!"{prefixStr}{n}"

def expectedIds : List String :=
  (List.range expectedEntryCount).map fun i => formatTwoDigit "R" (i + 1)

def validApRefs : List String :=
  (List.range 36).map fun i => formatTwoDigit "AP" (i + 1)

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '.'

def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

def isWordStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

def canPrecedeCharLit (prev : Char) : Bool :=
  prev.toNat < 128 && !prev.isAlphanum && prev != '_' && prev != '\''

def stripTrailingDot (s : String) : String :=
  if s.endsWith "." then (s.dropEnd 1).toString else s

def containsWhitespace (s : String) : Bool :=
  s.toList.any fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r'

def leadingWhitespaceCount (s : String) : Nat :=
  s.length - s.trimAsciiStart.toString.length

structure LedgerEntry where
  id : String
  apRef? : Option String
  command : String
  disposition : String
  status : String
  theorem? : Option String
  underlyingTheorem? : Option String
  verdictFn : String
  blockedOn : Array String
  assumptions : Array String
  notes : String
  deriving Repr, Inhabited

structure FoundDecl where
  fullName : String
  kind : String
  file : String
  line : Nat
  header : String
  body : String
  deriving Repr, Inhabited

structure EvalResult where
  entries : Array LedgerEntry
  schemaErrors : Array String
  invariantErrors : Array String
  theoremGaps : Array String
  unprovedRelease : Array LedgerEntry

/-- Return true if a `zk_in_progress` note makes a positive privacy or hiding claim. -/
def hasPrivacyClaim (notes : String) : Bool := Id.run do
  let mut s := toLowerStr notes
  for neg in [
    "does not claim privacy",
    "makes no privacy claim",
    "no privacy guarantees",
    "no privacy guarantee",
    "no privacy claim",
    "no privacy",
    "without privacy",
    "not privacy-preserving",
    "not private",
    "no hiding guarantees",
    "no hiding guarantee",
    "no hiding proof",
    "no witness hiding",
    "does not hide",
    "no hiding",
    "without hiding",
    "unproved hiding"
  ] do
    s := replaceSubstr s neg " "
  let banned := [
    "privacy",
    "private",
    "hiding",
    "hides witness",
    "hides the witness",
    "witness-hiding",
    "confidential",
    "anonymity",
    "anonymous"
  ]
  return banned.any (hasSubstr s ·)

private def parseRequiredStr (label field : String) (obj : Json)
    (allowEmpty : Bool := false) : Except String String := do
  match obj.getObjVal? field with
  | .error _ => throw s!"{label}: missing required field `{field}`"
  | .ok (.str s) =>
    if !allowEmpty && s.trimAscii.toString.isEmpty then
      throw s!"{label}: field `{field}` must be non-empty"
    return s
  | .ok other =>
    throw s!"{label}: field `{field}` must be a string, got `{other.compress}`"

private def parseRequiredOptStr (label field : String) (obj : Json) :
    Except String (Option String) := do
  match obj.getObjVal? field with
  | .error _ => throw s!"{label}: missing required field `{field}`"
  | .ok .null => return none
  | .ok (.str s) =>
    if s.trimAscii.toString.isEmpty then
      throw s!"{label}: field `{field}` must be null or a non-empty string"
    return some s
  | .ok other =>
    throw s!"{label}: field `{field}` must be a string or null, got `{other.compress}`"

private def parseRequiredTokenArray (label field : String) (obj : Json) :
    Except String (Array String) := do
  match obj.getObjVal? field with
  | .error _ => throw s!"{label}: missing required field `{field}`"
  | .ok (.arr xs) =>
    let mut out : Array String := #[]
    let mut i : Nat := 0
    while i < xs.size do
      match xs[i]! with
      | .str s =>
        if s.trimAscii.toString.isEmpty || containsWhitespace s then
          throw s!"{label}: `{field}`[{i}] must be a non-empty token without whitespace"
        out := out.push s
      | other =>
        throw s!"{label}: `{field}`[{i}] must be a string, got `{other.compress}`"
      i := i + 1
    return out
  | .ok other =>
    throw s!"{label}: field `{field}` must be an array of strings, got `{other.compress}`"

/-- Parse and validate JSON schema and structural invariants for the ledger. -/
def parseAndValidate (text : String) : Array LedgerEntry × Array String := Id.run do
  let mut errs : Array String := #[]
  let root ← match Json.parse text with
    | .ok j => pure j
    | .error e => return (#[], #[s!"invalid JSON: {e}"])
  let rootMap ← match root with
    | .obj m => pure m
    | _ => return (#[], #["root JSON value must be an object"])
  for (k, _) in rootMap.toArray do
    if !allowedRootFields.contains k then
      errs := errs.push s!"root: unexpected field `{k}`"
  match root.getObjVal? "format" with
  | .error _ => errs := errs.push "root: missing required field `format`"
  | .ok (.str f) =>
    if f != expectedFormat then
      errs := errs.push s!"root: `format` must be `{expectedFormat}`, got `{f}`"
  | .ok _ => errs := errs.push "root: `format` must be a string"
  match root.getObjVal? "schema_version" with
  | .error _ => errs := errs.push "root: missing required field `schema_version`"
  | .ok v =>
    match v.getNat? with
    | .ok n =>
      if n != expectedSchemaVersion then
        errs := errs.push s!"root: `schema_version` must be {expectedSchemaVersion}, got {n}"
    | .error _ => errs := errs.push "root: `schema_version` must be a natural number"
  let rawEntries ← match root.getObjVal? "entries" with
    | .error _ => return (#[], errs.push "root: missing required field `entries`")
    | .ok (.arr xs) => pure xs
    | .ok _ => return (#[], errs.push "root: `entries` must be an array")

  let mut entries : Array LedgerEntry := #[]
  let mut allParsed : Bool := true
  let mut idx : Nat := 0
  while idx < rawEntries.size do
    let item := rawEntries[idx]!
    let mut entryOk : Bool := true
    let label := match item.getObjVal? "id" with
      | .ok (.str s) => if s.isEmpty then s!"entries[{idx}]" else s!"entries[{idx}] ({s})"
      | _ => s!"entries[{idx}]"
    match item with
    | .obj objMap =>
      for (k, _) in objMap.toArray do
        if !requiredEntryFields.contains k then
          errs := errs.push s!"{label}: unexpected field `{k}`"
          entryOk := false
    | _ =>
      errs := errs.push s!"{label}: entry must be a JSON object"
      allParsed := false
      idx := idx + 1
      continue

    let id ← match parseRequiredStr label "id" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure ""
    let apRef? ← match parseRequiredOptStr label "ap_ref" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure none
    let command ← match parseRequiredStr label "command" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure ""
    let disposition ← match parseRequiredStr label "disposition" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure ""
    let status ← match parseRequiredStr label "status" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure ""
    let theorem? ← match parseRequiredOptStr label "theorem" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure none
    let underlyingTheorem? ← match parseRequiredOptStr label "underlying_theorem" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure none
    let verdictFn ← match parseRequiredStr label "verdict_fn" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure ""
    let blockedOn ← match parseRequiredTokenArray label "blocked_on" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure #[]
    let assumptions ← match parseRequiredTokenArray label "assumptions" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure #[]
    let notes ← match parseRequiredStr label "notes" item with
      | .ok v => pure v
      | .error e => errs := errs.push e; entryOk := false; pure ""

    if entryOk then
      if let some ap := apRef? then
        if !validApRefs.contains ap then
          errs := errs.push s!"{id}: invalid `ap_ref` `{ap}` (expected AP01..AP36 or null)"
      let dispValid := validDispositions.contains disposition
      if !dispValid then
        errs := errs.push s!"{id}: invalid `disposition` `{disposition}`"
      let statValid := validStatuses.contains status
      if !statValid then
        errs := errs.push s!"{id}: invalid `status` `{status}`"
      if dispValid && statValid then
        if !(validStatusesForDisposition disposition).contains status then
          errs := errs.push s!"{id}: incompatible `(disposition, status)` = `({disposition}, {status})`"
      if let some thm := theorem? then
        if containsWhitespace thm then
          errs := errs.push s!"{id}: `theorem` must not contain whitespace: `{thm}`"
        for bad in bannedTheoremFieldSubstrings do
          if hasSubstr thm bad then
            errs := errs.push s!"{id}: `theorem` field contains banned substring `{bad}`: `{thm}`"
      if let some uthm := underlyingTheorem? then
        if containsWhitespace uthm then
          errs := errs.push s!"{id}: `underlying_theorem` must not contain whitespace: `{uthm}`"
      if disposition == "release" && status == "proved" then
        if theorem?.isNone then
          errs := errs.push s!"{id}: `release` entry with `status = proved` must have a non-null `theorem`"
        if verdictFn.trimAscii.toString.isEmpty then
          errs := errs.push s!"{id}: `release` entry with `status = proved` must have a non-empty `verdict_fn`"
      if status == "proved" && theorem?.isNone && disposition != "release" then
        errs := errs.push s!"{id}: entry with `status = proved` must have a non-null `theorem`"
      if disposition == "zk_in_progress" then
        if status != "exempt_zk_0_5" then
          errs := errs.push s!"{id}: `zk_in_progress` entry must have `status = exempt_zk_0_5`"
        if hasPrivacyClaim notes then
          errs := errs.push s!"{id}: `zk_in_progress` entry must not make a privacy or hiding claim"
      entries := entries.push {
        id, apRef?, command, disposition, status, theorem?, underlyingTheorem?,
        verdictFn, blockedOn, assumptions, notes
      }
    else
      allParsed := false
    idx := idx + 1

  if rawEntries.size != expectedEntryCount then
    errs := errs.push s!"expected exactly {expectedEntryCount} entries, got {rawEntries.size}"

  if allParsed then
    let mut expectedSet : Std.HashSet String := {}
    for eid in expectedIds do
      expectedSet := expectedSet.insert eid
    let mut seenIds : Std.HashSet String := {}
    for e in entries do
      if seenIds.contains e.id then
        errs := errs.push s!"duplicate entry id `{e.id}`"
      else
        seenIds := seenIds.insert e.id
      if !expectedSet.contains e.id then
        errs := errs.push s!"unexpected entry id `{e.id}` (expected R01..R84)"
    for eid in expectedIds do
      if !seenIds.contains eid then
        errs := errs.push s!"missing entry id `{eid}`"
    let expArr := expectedIds.toArray
    if entries.size == expArr.size && errs.isEmpty then
      let mut i : Nat := 0
      while i < expArr.size do
        if entries[i]!.id != expArr[i]! then
          errs := errs.push s!"entries are not sorted as R01..R84 (at index {i}: got `{entries[i]!.id}`, expected `{expArr[i]!}`)"
          break
        i := i + 1

  return (entries, errs)

/-- Replace Lean line comments (`-- ...`) and nested block comments (`/- ... -/`)
    with spaces while preserving line boundaries, indentation, and string literals. -/
def stripLeanComments (content : String) : Array String := Id.run do
  let lines := content.splitOn "\n"
  let mut out : Array String := #[]
  let mut blockDepth : Nat := 0
  let mut inStr : Bool := false
  for line in lines do
    let cs := line.toList.toArray
    let n := cs.size
    let mut buf : Array Char := #[]
    let mut i : Nat := 0
    let mut prev : Char := ' '
    while i < n do
      let c := cs[i]!
      if inStr then
        buf := buf.push c
        if c == '\\' && i + 1 < n then
          buf := buf.push cs[i + 1]!
          prev := cs[i + 1]!
          i := i + 2
        else
          if c == '"' then inStr := false
          prev := c
          i := i + 1
      else if blockDepth > 0 then
        if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
          blockDepth := blockDepth + 1
          buf := buf.push ' '
          buf := buf.push ' '
          prev := ' '
          i := i + 2
        else if c == '-' && i + 1 < n && cs[i + 1]! == '/' then
          blockDepth := blockDepth - 1
          buf := buf.push ' '
          buf := buf.push ' '
          prev := ' '
          i := i + 2
        else
          buf := buf.push ' '
          prev := ' '
          i := i + 1
      else
        if c == '-' && i + 1 < n && cs[i + 1]! == '-' then
          break
        else if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
          blockDepth := 1
          buf := buf.push ' '
          buf := buf.push ' '
          prev := ' '
          i := i + 2
        else if c == '"' then
          inStr := true
          buf := buf.push c
          prev := c
          i := i + 1
        else if c == '\'' && canPrecedeCharLit prev then
          if i + 2 < n && cs[i + 1]! != '\\' && cs[i + 2]! == '\'' then
            buf := buf.push c
            buf := buf.push cs[i + 1]!
            buf := buf.push cs[i + 2]!
            prev := '\''
            i := i + 3
          else if i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
            buf := buf.push c
            buf := buf.push cs[i + 1]!
            buf := buf.push cs[i + 2]!
            buf := buf.push cs[i + 3]!
            prev := '\''
            i := i + 4
          else
            buf := buf.push c
            prev := c
            i := i + 1
        else
          buf := buf.push c
          prev := c
          i := i + 1
    out := out.push (String.ofList buf.toList)
  return out

/-- Split a comment-stripped declaration span at the top-level `:=` separating its
    header/type from its body, skipping `:=` inside delimiters or `let`/`have` binders. -/
def splitHeaderAndBody (span : String) : String × String := Id.run do
  let cs := span.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  let mut depth : Nat := 0
  let mut pendingLet : Nat := 0
  let mut inStr : Bool := false
  let mut prev : Char := ' '
  let letWords : List String := ["let", "letI", "let_fun", "have", "haveI"]
  while i < n do
    let c := cs[i]!
    if inStr then
      if c == '\\' && i + 1 < n then
        prev := cs[i + 1]!
        i := i + 2
      else
        if c == '"' then inStr := false
        prev := c
        i := i + 1
    else if c == '"' then
      inStr := true
      prev := c
      i := i + 1
    else if c == '\'' && canPrecedeCharLit prev then
      if i + 2 < n && cs[i + 1]! != '\\' && cs[i + 2]! == '\'' then
        prev := '\''
        i := i + 3
      else if i + 3 < n && cs[i + 1]! == '\\' && cs[i + 3]! == '\'' then
        prev := '\''
        i := i + 4
      else
        prev := c
        i := i + 1
    else if c == '(' || c == '{' || c == '[' then
      depth := depth + 1
      prev := c
      i := i + 1
    else if c == ')' || c == '}' || c == ']' then
      if depth > 0 then depth := depth - 1
      prev := c
      i := i + 1
    else if depth == 0 && c == ':' && i + 1 < n && cs[i + 1]! == '=' then
      if pendingLet > 0 then
        pendingLet := pendingLet - 1
        prev := '='
        i := i + 2
      else
        let header := String.ofList (cs.extract 0 i).toList
        let body := String.ofList (cs.extract (i + 2) n).toList
        return (header, body)
    else if depth == 0 && isWordStart c then
      let mut j := i
      while j < n && isWordChar cs[j]! do
        j := j + 1
      let tok := String.ofList (cs.extract i j).toList
      if prev != '.' && letWords.contains tok then
        pendingLet := pendingLet + 1
      prev := cs[j - 1]!
      i := j
    else
      prev := c
      i := i + 1
  return (span, "")

/-- Return true if `word` appears as a standalone identifier token outside string literals. -/
def hasWordToken (text word : String) : Bool := Id.run do
  let cs := text.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  let mut inStr : Bool := false
  while i < n do
    let c := cs[i]!
    if inStr then
      if c == '\\' && i + 1 < n then
        i := i + 2
      else
        if c == '"' then inStr := false
        i := i + 1
    else if c == '"' then
      inStr := true
      i := i + 1
    else if isWordStart c then
      let mut j := i
      while j < n && isWordChar cs[j]! do
        j := j + 1
      if String.ofList (cs.extract i j).toList == word then
        return true
      i := j
    else
      i := i + 1
  return false

private def currentNamespace (stack : Array (Bool × List String)) : String := Id.run do
  let mut segs : List String := []
  for (isNs, parts) in stack do
    if isNs then
      segs := segs ++ parts
  return ".".intercalate segs

private def popScope (stack : Array (Bool × List String)) (name? : Option String) :
    Array (Bool × List String) := Id.run do
  match name? with
  | none =>
    if stack.isEmpty then stack else stack.pop
  | some rawName =>
    let mut toMatch := (rawName.splitOn ".").reverse
    let mut st := stack
    while !toMatch.isEmpty && !st.isEmpty do
      let (isNs, parts) := st.back!
      st := st.pop
      if parts.isEmpty then
        return stack
      let mut revParts := parts.reverse
      while !toMatch.isEmpty && !revParts.isEmpty && toMatch.head! == revParts.head! do
        toMatch := toMatch.tail
        revParts := revParts.tail
      if !revParts.isEmpty then
        if toMatch.isEmpty then
          return st.push (isNs, revParts.reverse)
        else
          return stack
    if toMatch.isEmpty then st else stack

private def isTopLevelBoundary (strippedLine rawLine : String) (baseIndent : Nat) : Bool :=
  let rTrim := rawLine.trimAsciiStart.toString
  if leadingWhitespaceCount rawLine > baseIndent then
    false
  else if rTrim.startsWith "/--" || rTrim.startsWith "/-!" then
    true
  else
    let sTrim := strippedLine.trimAsciiStart.toString
    if sTrim.isEmpty then
      false
    else if sTrim.startsWith "#" || sTrim.startsWith "@[" then
      true
    else
      let firstTok := (sTrim.splitOn " ").head?.getD ""
      topLevelBoundaryKeywords.contains firstTok

/-- Scan a Lean source file for declarations matching `targets`, capturing each
    matched declaration's comment-stripped header and body. -/
def scanLeanSourceForTargets (file content : String) (targets shortTargets : Std.HashSet String) :
    Array FoundDecl := Id.run do
  let rawLines := (content.splitOn "\n").toArray
  let strippedLines := stripLeanComments content
  let mut scopeStack : Array (Bool × List String) := #[]
  let mut found : Array FoundDecl := #[]
  let mut i : Nat := 0
  while i < strippedLines.size do
    let sTrim := strippedLines[i]!.trimAsciiStart.toString
    if sTrim.isEmpty then
      i := i + 1
      continue
    if sTrim.startsWith "namespace " then
      let rest := (sTrim.drop "namespace ".length).trimAsciiStart.toString
      let ns := stripTrailingDot (String.ofList (rest.toList.takeWhile isIdentChar))
      if !ns.isEmpty then
        scopeStack := scopeStack.push (true, ns.splitOn ".")
      i := i + 1
      continue
    let secRest? : Option String :=
      if sTrim == "section" then some ""
      else if sTrim.startsWith "section " then some (sTrim.drop "section ".length).trimAsciiStart.toString
      else if sTrim == "public section" then some ""
      else if sTrim.startsWith "public section " then some (sTrim.drop "public section ".length).trimAsciiStart.toString
      else none
    if let some rest := secRest? then
      let secName := stripTrailingDot (String.ofList (rest.toList.takeWhile isIdentChar))
      let parts := if secName.isEmpty then [] else secName.splitOn "."
      scopeStack := scopeStack.push (false, parts)
      i := i + 1
      continue
    if sTrim == "end" || sTrim.startsWith "end " then
      let rest := (sTrim.drop 3).trimAscii.toString
      let endName := stripTrailingDot (String.ofList (rest.toList.takeWhile isIdentChar))
      let name? := if endName.isEmpty then none else some endName
      scopeStack := popScope scopeStack name?
      i := i + 1
      continue

    let tokens := ((sTrim.splitOn " ").filter (!·.isEmpty)).toArray
    let mut idx : Nat := 0
    while idx < tokens.size do
      let t := tokens[idx]!
      if t.startsWith "@[" then
        idx := idx + 1
        if !hasSubstr t "]" then
          while idx < tokens.size && !hasSubstr tokens[idx]! "]" do
            idx := idx + 1
          if idx < tokens.size then idx := idx + 1
      else if declModifiers.contains t then
        idx := idx + 1
      else
        break
    if idx + 1 < tokens.size then
      let kw := tokens[idx]!
      if declKeywords.contains kw then
        let nameTok := tokens[idx + 1]!
        let rawName := stripTrailingDot (String.ofList (nameTok.toList.takeWhile isIdentChar))
        let lastSeg := (rawName.splitOn ".").getLast?.getD rawName
        if !rawName.isEmpty && (shortTargets.contains lastSeg || shortTargets.contains rawName) then
          let fullName :=
            if rawName.startsWith "_root_." then
              (rawName.drop "_root_.".length).toString
            else
              let ns := currentNamespace scopeStack
              if ns.isEmpty then rawName else ns ++ "." ++ rawName
          if targets.contains fullName then
            let baseIndent :=
              if i < rawLines.size then leadingWhitespaceCount rawLines[i]! else 0
            let mut j := i + 1
            while j < strippedLines.size && j < rawLines.size do
              if isTopLevelBoundary strippedLines[j]! rawLines[j]! baseIndent then
                break
              j := j + 1
            let span := "\n".intercalate (strippedLines.extract i j).toList
            let (header, body) := splitHeaderAndBody span
            found := found.push {
              fullName, kind := kw, file, line := i + 1, header, body
            }
    i := i + 1
  return found

/-- Inspect a resolved declaration for kind (`theorem`/`lemma`) and banned tokens. -/
def inspectDecl (d : FoundDecl) : Array String := Id.run do
  let mut errs : Array String := #[]
  if d.kind != "theorem" && d.kind != "lemma" then
    errs := errs.push s!"{d.file}:{d.line}: `{d.fullName}` is declared as `{d.kind}`, expected `theorem` or `lemma`"
  for (pat, label) in bannedHeaderSubstrings do
    if hasSubstr d.header pat then
      errs := errs.push s!"{d.file}:{d.line}: `{d.fullName}` statement references banned predicate `{label}`"
  let fullText := d.header ++ "\n" ++ d.body
  for tok in bannedBodyTokens do
    if hasWordToken fullText tok then
      errs := errs.push s!"{d.file}:{d.line}: `{d.fullName}` contains banned token `{tok}`"
  return errs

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

private def candidateDirsForIdent (ident : String) : List FilePath :=
  let segs := ident.splitOn "."
  let fastDir : List FilePath :=
    match segs with
    | "Ix" :: "Kernel" :: "Admission" :: _ => [FilePath.mk "IxCK/Kernel/Admission"]
    | "Ix" :: "Kernel" :: _ => [FilePath.mk "IxCK/Kernel"]
    | "Ix" :: "HostAdmission" :: _ => [FilePath.mk "Ix/HostAdmission"]
    | "Ix" :: "Cert" :: "MultiStark" :: _ => [FilePath.mk "Ix/Cert/MultiStark"]
    | "Ix" :: "Cert" :: "Aggr" :: _ => [FilePath.mk "Ix/Cert/Aggr"]
    | "Ix" :: "Cert" :: "ProgramBridge" :: _ => [FilePath.mk "Ix/Cert/ProgramBridge"]
    | "Ix" :: "Cert" :: "Security" :: _ => [FilePath.mk "Ix/Cert/Security"]
    | "Ix" :: "Cert" :: _ => [FilePath.mk "Ix/Cert"]
    | "Ix" :: "Cli" :: _ => [FilePath.mk "Ix/Cli"]
    | "Ix" :: "RoleBinding" :: _ => [FilePath.mk "Ix/RoleBinding"]
    | "Ix" :: _ => [FilePath.mk "Ix"]
    | "IxCCAiur" :: "IxVM" :: _ => [FilePath.mk "IxCCAiur/IxCCAiur/IxVM"]
    | "IxCCAiur" :: "Frontend" :: _ => [FilePath.mk "IxCCAiur/IxCCAiur/Frontend"]
    | "IxCCAiur" :: _ => [FilePath.mk "IxCCAiur/IxCCAiur"]
    | "Refine" :: "EndToEnd" :: _ => [FilePath.mk "IxCCAiur/IxCCAiur/Compression/Refine/EndToEnd"]
    | "Refine" :: _ => [FilePath.mk "IxCCAiur/IxCCAiur/Compression/Refine"]
    | "IxVM" :: "Refinement" :: "Endpoint" :: _ => [FilePath.mk "IxVM_A_Refinement/Endpoint"]
    | "IxVM" :: "Refinement" :: _ => [FilePath.mk "IxVM_A_Refinement"]
    | "IxVM_A_Refinement" :: _ => [FilePath.mk "IxVM_A_Refinement"]
    | "CertiFri" :: "P3" :: _ =>
      [ FilePath.mk ".lake/packages/certifri-proofs/Proofs/CertiFriProofs/P3",
        FilePath.mk ".lake/packages/certifri-proofs/CertiFriP3" ]
    | "CertiFri" :: _ =>
      [ FilePath.mk ".lake/packages/certifri-proofs/Proofs",
        FilePath.mk ".lake/packages/certifri-proofs/CertiFri",
        FilePath.mk ".lake/packages/certifri-proofs/CertiFriP3" ]
    | "IxCC" :: "Correct" :: _ => [FilePath.mk "IxCC/IxCCCorrect"]
    | "IxCC" :: "Recheck" :: _ => [FilePath.mk "IxCC/IxCC/Recheck"]
    | "IxCC" :: "X86" :: _ => [FilePath.mk "IxCC/IxCC/X86"]
    | "IxCC" :: _ =>
      [ FilePath.mk "IxCC/IxCC", FilePath.mk "IxCC/IxCCCorrect",
        FilePath.mk "IxCC/IxCCGrounding", FilePath.mk "IxCC/IxMP" ]
    | _ => []
  let fallback : List FilePath :=
    if ident.startsWith "Ix." then
      [FilePath.mk "Ix", FilePath.mk "IxCK/Kernel"]
    else if ident.startsWith "IxCCAiur." || ident.startsWith "Refine." then
      [FilePath.mk "IxCCAiur/IxCCAiur"]
    else if ident.startsWith "IxVM." || ident.startsWith "IxVM_A_Refinement." then
      [FilePath.mk "IxVM_A_Refinement", FilePath.mk "IxVM_A/IxVM_A"]
    else if ident.startsWith "CertiFri." then
      [ FilePath.mk ".lake/packages/certifri-proofs/Proofs",
        FilePath.mk ".lake/packages/certifri-proofs/CertiFri",
        FilePath.mk ".lake/packages/certifri-proofs/CertiFriP3" ]
    else if ident.startsWith "IxCC." then
      [ FilePath.mk "IxCC/IxCC", FilePath.mk "IxCC/IxCCCorrect",
        FilePath.mk "IxCC/IxCCGrounding", FilePath.mk "IxCC/IxMP" ]
    else
      [ FilePath.mk "Ix", FilePath.mk "IxCK", FilePath.mk "IxCC/IxCC",
        FilePath.mk "IxCC/IxCCCorrect", FilePath.mk "IxCCAiur/IxCCAiur",
        FilePath.mk "IxVM_A_Refinement", FilePath.mk "IxVM_A/IxVM_A",
        FilePath.mk "Aiur", FilePath.mk "MultiStark", FilePath.mk "Scripts" ]
  Id.run do
    let mut dedup : List FilePath := []
    for d in fastDir ++ fallback do
      if !dedup.contains d then dedup := dedup ++ [d]
    return dedup

/-- Resolve fully qualified declaration names against repository `.lean` files. -/
def resolveDeclarations (names : Array String) : IO (Std.HashMap String FoundDecl) := do
  if names.isEmpty then return {}
  let mut remaining : Std.HashSet String := {}
  let mut shortSet : Std.HashSet String := {}
  for n in names do
    remaining := remaining.insert n
    let lastSeg := (n.splitOn ".").getLast?.getD n
    shortSet := shortSet.insert lastSeg

  let mut resolved : Std.HashMap String FoundDecl := {}
  let mut scannedFiles : Std.HashSet String := {}

  let scanDir := fun (d : FilePath) (rem : Std.HashSet String)
      (res : Std.HashMap String FoundDecl) (sc : Std.HashSet String) => do
    let mut r := rem
    let mut m := res
    let mut seen := sc
    let files ← collectFiles d ".lean" [".lake", ".git", "target"]
    for f in files do
      if r.isEmpty then break
      let key := f.toString
      if seen.contains key then continue
      seen := seen.insert key
      let content ← IO.FS.readFile f
      let mut hit : Bool := false
      for s in r.toList do
        let lastSeg := (s.splitOn ".").getLast?.getD s
        if hasSubstr content lastSeg then
          hit := true
          break
      if hit then
        let hits := scanLeanSourceForTargets key content r shortSet
        for decl in hits do
          if m[decl.fullName]?.isNone then
            m := m.insert decl.fullName decl
          r := r.erase decl.fullName
    return (r, m, seen)

  let mut fastDirs : List FilePath := []
  for ident in remaining.toList do
    if let some d := (candidateDirsForIdent ident).head? then
      if !fastDirs.contains d then fastDirs := fastDirs ++ [d]
  for d in fastDirs do
    if remaining.isEmpty then break
    let (r', m', s') ← scanDir d remaining resolved scannedFiles
    remaining := r'
    resolved := m'
    scannedFiles := s'

  if !remaining.isEmpty then
    let mut fallbackDirs : List FilePath := []
    for ident in remaining.toList do
      for d in candidateDirsForIdent ident do
        if !fallbackDirs.contains d then fallbackDirs := fallbackDirs ++ [d]
    for d in fallbackDirs do
      if remaining.isEmpty then break
      let (r', m', s') ← scanDir d remaining resolved scannedFiles
      remaining := r'
      resolved := m'
      scannedFiles := s'

  return resolved

def referencedTheorems (entries : Array LedgerEntry) : Array String := Id.run do
  let mut seen : Std.HashSet String := {}
  let mut out : Array String := #[]
  for e in entries do
    if let some thm := e.theorem? then
      if !seen.contains thm then
        seen := seen.insert thm
        out := out.push thm
  return out.qsort (· < ·)

/-- Evaluate parsed ledger entries against resolved declaration info. -/
def evaluateWithResolved (entries : Array LedgerEntry) (schemaErrors : Array String)
    (resolved : Std.HashMap String FoundDecl) : EvalResult := Id.run do
  let mut invariantErrors : Array String := #[]
  let mut theoremGaps : Array String := #[]
  let mut unprovedRelease : Array LedgerEntry := #[]
  for e in entries do
    if e.disposition == "release" && e.status != "proved" then
      unprovedRelease := unprovedRelease.push e
    if let some thm := e.theorem? then
      match resolved[thm]? with
      | none =>
        let msg := s!"{e.id}: theorem `{thm}` not found as a Lean declaration in the repository"
        if e.status == "proved" then
          invariantErrors := invariantErrors.push msg
        else
          theoremGaps := theoremGaps.push msg
      | some decl =>
        for de in inspectDecl decl do
          let msg := s!"{e.id}: {de}"
          if e.status == "proved" then
            invariantErrors := invariantErrors.push msg
          else
            theoremGaps := theoremGaps.push msg
  return { entries, schemaErrors, invariantErrors, theoremGaps, unprovedRelease }

def exitCodeFor (res : EvalResult) (enforce : Bool) : UInt32 :=
  if !res.schemaErrors.isEmpty || !res.invariantErrors.isEmpty then
    1
  else if enforce && (!res.unprovedRelease.isEmpty || !res.theoremGaps.isEmpty) then
    1
  else
    0

def formatSummaryTable (entries : Array LedgerEntry) : String := Id.run do
  let mut counts : Std.HashMap (String × String) Nat := {}
  let mut dispTotals : Std.HashMap String Nat := {}
  for e in entries do
    let key := (e.disposition, e.status)
    counts := counts.insert key (counts.getD key 0 + 1)
    dispTotals := dispTotals.insert e.disposition (dispTotals.getD e.disposition 0 + 1)
  let mut lines : Array String := #[
    s!"{padRight "disposition" 16}  {padRight "status" 16}  {padLeft "count" 5}",
    s!"{padRight "--------------" 16}  {padRight "---------------" 16}  {padLeft "-----" 5}"
  ]
  for d in validDispositions do
    for s in validStatuses do
      let c := counts.getD (d, s) 0
      if c > 0 then
        lines := lines.push s!"{padRight d 16}  {padRight s 16}  {padLeft (toString c) 5}"
  lines := lines.push s!"{padRight "--------------" 16}  {padRight "---------------" 16}  {padLeft "-----" 5}"
  for d in validDispositions do
    let c := dispTotals.getD d 0
    lines := lines.push s!"{padRight d 16}  {padRight "(subtotal)" 16}  {padLeft (toString c) 5}"
  lines := lines.push s!"{padRight "TOTAL" 16}  {padRight "" 16}  {padLeft (toString entries.size) 5}"
  return "\n".intercalate lines.toList

private def replaceAt {α : Type} [Inhabited α] (xs : Array α) (idx : Nat) (v : α) : Array α :=
  Id.run do
    let mut out : Array α := #[]
    let mut i : Nat := 0
    while i < xs.size do
      out := out.push (if i == idx then v else xs[i]!)
      i := i + 1
    return out

private def mkEntryJson (id disposition status : String)
    (apRef? theorem? underlying? : Option String := none)
    (verdictFn : String := "Ix.Cli.FormalAiur.verifyWith")
    (notes : String := "Factual entry description.") : Json :=
  let optStr := fun (o : Option String) => match o with | some s => Json.str s | none => Json.null
  Json.mkObj [
    ("id", Json.str id),
    ("ap_ref", optStr apRef?),
    ("command", Json.str s!"ix verify --fixture {id}"),
    ("disposition", Json.str disposition),
    ("status", Json.str status),
    ("theorem", optStr theorem?),
    ("underlying_theorem", optStr underlying?),
    ("verdict_fn", Json.str verdictFn),
    ("blocked_on", Json.arr #[]),
    ("assumptions", Json.arr #[]),
    ("notes", Json.str notes)
  ]

private def wrapLedger (entries : Array Json) : String :=
  (Json.mkObj [
    ("format", Json.str expectedFormat),
    ("schema_version", Json.num expectedSchemaVersion),
    ("entries", Json.arr entries)
  ]).compress

private def makeBaselineEntries (firstProved : Bool) : Array Json := Id.run do
  let mut out : Array Json := #[]
  let mut i : Nat := 0
  while i < expectedEntryCount do
    let eid := formatTwoDigit "R" (i + 1)
    let item :=
      if i == 0 then
        if firstProved then
          mkEntryJson eid "release" "proved" (some "AP03")
            (some "Ix.HostAdmission.Checked.no_empty_type")
        else
          mkEntryJson eid "release" "gap_glue" (some "AP03") none
            (some "Ix.HostAdmission.Checked.no_empty_type")
      else if i == 1 then
        mkEntryJson eid "release" "proved" (some "AP30")
          (some "IxCC.Correct.shipped_of_verifyExeBytesCertified")
      else if i == 29 then
        mkEntryJson eid "zk_in_progress" "exempt_zk_0_5" (some "AP22") none none
          "Ix.Cli.FormalAggregate.verifyShrunkRawProofWith"
          "Zero-knowledge outer route; no hiding proof and no privacy claim."
      else
        mkEntryJson eid "relabel" "pending_relabel"
    out := out.push item
    i := i + 1
  return out

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"CheckLedger self-test failed: {label}"

private def scanSingle (name src : String) : Array FoundDecl :=
  let lastSeg := (name.splitOn ".").getLast?.getD name
  scanLeanSourceForTargets "SelfTest.lean" src
    (({} : Std.HashSet String).insert name)
    (({} : Std.HashSet String).insert lastSeg)

/-- Built-in self-tests for schema rejection, enforcement, and banned-predicate scanning. -/
def selfTest : IO Unit := do
  let liveResolved ← resolveDeclarations #[
    "Ix.HostAdmission.Checked.no_empty_type",
    "IxCC.Correct.shipped_of_verifyExeBytesCertified",
    "Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth",
    "Ix.Cert.DoesNotExist.bogus_ledger_thm"
  ]

  -- 1. Live repo declaration resolution and universe-param (`.{u}`) stripping.
  assertTrue "real theorem Ix.HostAdmission.Checked.no_empty_type resolves"
    liveResolved["Ix.HostAdmission.Checked.no_empty_type"]?.isSome
  assertTrue "real theorem IxCC.Correct.shipped_of_verifyExeBytesCertified resolves"
    liveResolved["IxCC.Correct.shipped_of_verifyExeBytesCertified"]?.isSome
  assertTrue "bogus theorem does not resolve"
    liveResolved["Ix.Cert.DoesNotExist.bogus_ledger_thm"]?.isNone
  match liveResolved["Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth"]? with
  | none => throw <| IO.userError "CheckLedger self-test failed: recursion theorem did not resolve"
  | some decl =>
    let errs := inspectDecl decl
    assertTrue "live recursion theorem triggers ChildKnowledgeAfter detection"
      (errs.any fun e => hasSubstr e "ChildKnowledgeAfter")

  -- 2. Report-only passes and enforce fails on valid ledger with an unproved release entry.
  let (eUnproved, sUnproved) := parseAndValidate (wrapLedger (makeBaselineEntries false))
  assertTrue "baseline ledger with unproved release passes schema" sUnproved.isEmpty
  let rUnproved := evaluateWithResolved eUnproved sUnproved liveResolved
  assertTrue "report-only exits 0 when unproved release exists" (exitCodeFor rUnproved false == 0)
  assertTrue "enforce exits 1 when unproved release exists" (exitCodeFor rUnproved true == 1)
  assertTrue "unproved release count is 1" (rUnproved.unprovedRelease.size == 1)

  -- 3. Both report-only and enforce pass when all release entries are proved with clean live theorems.
  let (eProved, sProved) := parseAndValidate (wrapLedger (makeBaselineEntries true))
  assertTrue "baseline all-proved ledger passes schema" sProved.isEmpty
  let rProved := evaluateWithResolved eProved sProved liveResolved
  assertTrue "report-only exits 0 on all-proved ledger" (exitCodeFor rProved false == 0)
  assertTrue "enforce exits 0 on all-proved ledger" (exitCodeFor rProved true == 0)

  -- 4. Duplicate ID rejected.
  let dupArr := replaceAt (makeBaselineEntries true) 1
    (mkEntryJson "R01" "relabel" "pending_relabel")
  let (_, dupErrs) := parseAndValidate (wrapLedger dupArr)
  assertTrue "duplicate ID is rejected" (dupErrs.any fun e => hasSubstr e "duplicate")

  -- 5. Missing ID / wrong entry count rejected.
  let shortArr := (makeBaselineEntries true).extract 0 83
  let (_, shortErrs) := parseAndValidate (wrapLedger shortArr)
  assertTrue "83-entry ledger is rejected" (shortErrs.any fun e => hasSubstr e "expected exactly 84")
  assertTrue "missing R84 is reported" (shortErrs.any fun e => hasSubstr e "missing entry id `R84`")

  -- 6. Out-of-order IDs rejected.
  let base := makeBaselineEntries true
  let swapped := replaceAt (replaceAt base 0 base[1]!) 1 base[0]!
  let (_, swapErrs) := parseAndValidate (wrapLedger swapped)
  assertTrue "unsorted IDs are rejected" (swapErrs.any fun e => hasSubstr e "not sorted")

  -- 7. Missing required field rejected.
  let missingFieldItem := Json.mkObj [
    ("id", Json.str "R01"),
    ("ap_ref", Json.null),
    ("command", Json.str "ix verify P"),
    ("disposition", Json.str "relabel"),
    ("status", Json.str "pending_relabel"),
    ("theorem", Json.null),
    ("underlying_theorem", Json.null),
    ("blocked_on", Json.arr #[]),
    ("assumptions", Json.arr #[]),
    ("notes", Json.str "Missing verdict_fn.")
  ]
  let (_, mfErrs) := parseAndValidate (wrapLedger (replaceAt base 0 missingFieldItem))
  assertTrue "missing required field is rejected" (mfErrs.any fun e => hasSubstr e "missing required field `verdict_fn`")

  -- 8. Unexpected extra field rejected.
  let extraFieldItem := Json.mkObj [
    ("id", Json.str "R01"),
    ("ap_ref", Json.null),
    ("command", Json.str "ix verify P"),
    ("disposition", Json.str "relabel"),
    ("status", Json.str "pending_relabel"),
    ("theorem", Json.null),
    ("underlying_theorem", Json.null),
    ("verdict_fn", Json.str "Ix.Cli.FormalAiur.verifyWith"),
    ("blocked_on", Json.arr #[]),
    ("assumptions", Json.arr #[]),
    ("notes", Json.str "Extra field."),
    ("extra", Json.num 1)
  ]
  let (_, efErrs) := parseAndValidate (wrapLedger (replaceAt base 0 extraFieldItem))
  assertTrue "unexpected extra field is rejected" (efErrs.any fun e => hasSubstr e "unexpected field `extra`")

  -- 9. Invalid enum values rejected.
  let badDisp := replaceAt base 0 (mkEntryJson "R01" "bogus_disp" "gap_glue")
  let (_, bdErrs) := parseAndValidate (wrapLedger badDisp)
  assertTrue "invalid disposition is rejected" (bdErrs.any fun e => hasSubstr e "invalid `disposition`")
  let badStat := replaceAt base 0 (mkEntryJson "R01" "release" "bogus_status")
  let (_, bsErrs) := parseAndValidate (wrapLedger badStat)
  assertTrue "invalid status is rejected" (bsErrs.any fun e => hasSubstr e "invalid `status`")
  let badAp := replaceAt base 0 (mkEntryJson "R01" "relabel" "pending_relabel" (some "AP37"))
  let (_, baErrs) := parseAndValidate (wrapLedger badAp)
  assertTrue "invalid ap_ref is rejected" (baErrs.any fun e => hasSubstr e "invalid `ap_ref`")

  -- 10. `proved` with null theorem or empty verdict_fn rejected.
  let nullThm := replaceAt base 0 (mkEntryJson "R01" "release" "proved" none none)
  let (_, ntErrs) := parseAndValidate (wrapLedger nullThm)
  assertTrue "proved release with null theorem is rejected"
    (ntErrs.any fun e => hasSubstr e "non-null `theorem`")
  let emptyVf := replaceAt base 0
    (mkEntryJson "R01" "release" "proved" none (some "Ix.HostAdmission.Checked.no_empty_type") none "   ")
  let (_, evErrs) := parseAndValidate (wrapLedger emptyVf)
  assertTrue "empty verdict_fn is rejected" (evErrs.any fun e => hasSubstr e "verdict_fn")

  -- 11. `zk_in_progress` invariants (status and no privacy claim).
  let badZkStat := replaceAt base 29
    (mkEntryJson "R30" "zk_in_progress" "gap_upstream" (some "AP22") none none
      "Ix.Cli.FormalAggregate.verifyShrunkRawProofWith" "No privacy claim.")
  let (_, bzErrs) := parseAndValidate (wrapLedger badZkStat)
  assertTrue "zk_in_progress with wrong status is rejected"
    (bzErrs.any fun e => hasSubstr e "exempt_zk_0_5")
  let badZkPriv := replaceAt base 29
    (mkEntryJson "R30" "zk_in_progress" "exempt_zk_0_5" (some "AP22") none none
      "Ix.Cli.FormalAggregate.verifyShrunkRawProofWith"
      "Guarantees privacy and hides the witness.")
  let (_, bpErrs) := parseAndValidate (wrapLedger badZkPriv)
  assertTrue "zk_in_progress with privacy claim is rejected"
    (bpErrs.any fun e => hasSubstr e "privacy or hiding claim")

  -- 12. Banned substring in `theorem` field itself rejected.
  let badThmStr := replaceAt base 0
    (mkEntryJson "R01" "release" "proved" none (some "Ix.Foo.uses_sorry_thm"))
  let (_, btsErrs) := parseAndValidate (wrapLedger badThmStr)
  assertTrue "theorem field containing sorry is rejected"
    (btsErrs.any fun e => hasSubstr e "banned substring `sorry`")

  -- 13. Synthetic source scanning: TopoShardOrdered, ChildKnowledgeAfter, hidden conjunct,
  --     sorry, axiom kind, comments ignored, namespace + section + `.{u}` handling.
  let topoHits := scanSingle "Foo.bad_topo"
    "namespace Foo\ntheorem bad_topo (h : TopoShardOrdered x) : True := by trivial\nend Foo"
  assertTrue "synthetic TopoShardOrdered resolves" (topoHits.size == 1)
  assertTrue "synthetic TopoShardOrdered is flagged"
    ((inspectDecl topoHits[0]!).any fun e => hasSubstr e "TopoShardOrdered")

  let childHits := scanSingle "Foo.bad_child"
    "namespace Foo\ntheorem bad_child : let r := 1; ChildKnowledgeAfter r -> True := by intro _; trivial\nend Foo"
  assertTrue "synthetic ChildKnowledgeAfter after let resolves" (childHits.size == 1)
  assertTrue "synthetic ChildKnowledgeAfter after let is flagged"
    ((inspectDecl childHits[0]!).any fun e => hasSubstr e "ChildKnowledgeAfter")

  let hiddenHits := scanSingle "Foo.bad_hidden"
    "namespace Foo\ntheorem bad_hidden : PcdCompiledLeafShardedTopoFails -> True := by intro _; trivial\nend Foo"
  assertTrue "synthetic PcdCompiledLeafShardedTopoFails resolves" (hiddenHits.size == 1)
  assertTrue "synthetic PcdCompiledLeafShardedTopoFails is flagged"
    ((inspectDecl hiddenHits[0]!).any fun e => hasSubstr e "PcdCompiledLeafShardedTopoFails")

  let sorryHits := scanSingle "Foo.bad_sorry"
    "namespace Foo\ntheorem bad_sorry : True := by\n  sorry\nend Foo"
  assertTrue "synthetic sorry resolves" (sorryHits.size == 1)
  assertTrue "synthetic sorry is flagged"
    ((inspectDecl sorryHits[0]!).any fun e => hasSubstr e "sorry")

  let axiomHits := scanSingle "Foo.bad_ax"
    "namespace Foo\naxiom bad_ax : True\nend Foo"
  assertTrue "synthetic axiom resolves" (axiomHits.size == 1)
  assertTrue "synthetic axiom is rejected as non-theorem"
    ((inspectDecl axiomHits[0]!).any fun e => hasSubstr e "declared as `axiom`")

  let cleanHits := scanSingle "A.B.ok"
    "namespace A.B\nsection\nend\n/-- zero sorry, no TopoShardOrdered, no ChildKnowledgeAfter -/\ntheorem ok.{u} : True := by\n  let _ := admitBinding\n  trivial\nend A.B"
  assertTrue "synthetic clean theorem resolves across namespace/section/.{u}" (cleanHits.size == 1)
  assertTrue "synthetic clean theorem has zero errors" (inspectDecl cleanHits[0]!).isEmpty

  -- 14. Proved entry referencing bogus theorem fails both modes; non-proved fails enforce only.
  let bogusProved := replaceAt base 0
    (mkEntryJson "R01" "release" "proved" none (some "Ix.Cert.DoesNotExist.bogus_ledger_thm"))
  let (eBp, sBp) := parseAndValidate (wrapLedger bogusProved)
  assertTrue "bogus proved passes pure schema" sBp.isEmpty
  let rBp := evaluateWithResolved eBp sBp liveResolved
  assertTrue "bogus proved fails report-only" (exitCodeFor rBp false == 1)
  assertTrue "bogus proved fails enforce" (exitCodeFor rBp true == 1)

  let childProved := replaceAt base 0
    (mkEntryJson "R01" "release" "proved" none
      (some "Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth"))
  let (eCp, sCp) := parseAndValidate (wrapLedger childProved)
  let rCp := evaluateWithResolved eCp sCp liveResolved
  assertTrue "ChildKnowledgeAfter proved theorem fails enforce" (exitCodeFor rCp true == 1)

  let childGap := replaceAt base 0
    (mkEntryJson "R01" "relabel" "pending_relabel" none
      (some "Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth"))
  let (eCg, sCg) := parseAndValidate (wrapLedger childGap)
  let rCg := evaluateWithResolved eCg sCg liveResolved
  assertTrue "ChildKnowledgeAfter on non-proved entry reports gap in report-only (exit 0)"
    (exitCodeFor rCg false == 0 && !rCg.theoremGaps.isEmpty)
  assertTrue "ChildKnowledgeAfter on non-proved entry fails enforce (exit 1)"
    (exitCodeFor rCg true == 1)

structure CliConfig where
  mode? : Option Bool := none
  runSelfTest : Bool := false
  ledgerPath : FilePath := defaultLedgerPath

private def parseArgs (args : List String) : Except String CliConfig :=
  let rec go (cfg : CliConfig) : List String → Except String CliConfig
    | [] => .ok cfg
    | "--report-only" :: rest =>
      if cfg.mode? == some true then
        .error "cannot pass both --report-only and --enforce"
      else
        go { cfg with mode? := some false } rest
    | "--enforce" :: rest =>
      if cfg.mode? == some false then
        .error "cannot pass both --report-only and --enforce"
      else
        go { cfg with mode? := some true } rest
    | "--self-test" :: rest =>
      go { cfg with runSelfTest := true } rest
    | "--ledger" :: p :: rest =>
      go { cfg with ledgerPath := FilePath.mk p } rest
    | ["--ledger"] =>
      .error "--ledger requires a file path argument"
    | other :: _ =>
      .error s!"unknown argument `{other}` (expected --report-only, --enforce, --self-test, or --ledger <path>)"
  go { mode? := none, runSelfTest := false, ledgerPath := defaultLedgerPath } args

end CheckLedger

open CheckLedger in
def main (args : List String) : IO UInt32 := do
  let cfg ← match parseArgs args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"CheckLedger usage error: {e}"
      return 2

  if cfg.runSelfTest then
    try
      selfTest
      IO.println "CheckLedger self-test OK."
    catch e =>
      IO.eprintln s!"{e}"
      return 1
    if cfg.mode?.isNone then
      return 0

  let enforce := cfg.mode?.getD false
  if !(← cfg.ledgerPath.pathExists) then
    IO.eprintln s!"CheckLedger error: ledger file not found: {cfg.ledgerPath}"
    return 1

  let text ← IO.FS.readFile cfg.ledgerPath
  let (entries, schemaErrors) := parseAndValidate text
  let thms := if schemaErrors.isEmpty then referencedTheorems entries else #[]
  let resolved ← resolveDeclarations thms
  let res := evaluateWithResolved entries schemaErrors resolved

  IO.println (formatSummaryTable res.entries)
  IO.println ""

  for e in res.schemaErrors do
    IO.eprintln s!"[schema] {e}"
  for e in res.invariantErrors do
    IO.eprintln s!"[invariant] {e}"
  for g in res.theoremGaps do
    IO.eprintln s!"[theorem-gap] {g}"

  if res.schemaErrors.isEmpty && res.invariantErrors.isEmpty then
    if !res.unprovedRelease.isEmpty then
      IO.println s!"Unproved release entries ({res.unprovedRelease.size}):"
      for e in res.unprovedRelease do
        let ap := match e.apRef? with | some a => s!" ({a})" | none => ""
        let ut := match e.underlyingTheorem? with | some u => s!" [underlying: {u}]" | none => ""
        let blkList := ",".intercalate e.blockedOn.toList
        let blk := if e.blockedOn.isEmpty then "" else s!" blocked_on=[{blkList}]"
        IO.println s!"  {e.id}{ap}  {padRight e.status 12}  {e.verdictFn}{blk}{ut}"
      IO.println ""

  let code := exitCodeFor res enforce
  if code != 0 then
    let modeStr := if enforce then "enforce" else "report-only"
    IO.eprintln s!"CheckLedger FAILED ({modeStr}): {res.schemaErrors.size} schema error(s), {res.invariantErrors.size} invariant error(s), {res.theoremGaps.size} theorem gap(s), {res.unprovedRelease.size} unproved release entry/entries."
  else
    let modeStr := if enforce then "enforce" else "report-only"
    IO.println s!"CheckLedger OK ({modeStr}): {res.entries.size} entries checked, {res.unprovedRelease.size} unproved release entry/entries, {res.theoremGaps.size} theorem gap(s)."
  return code
