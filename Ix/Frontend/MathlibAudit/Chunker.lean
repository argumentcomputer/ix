/-
  Ix.Frontend.MathlibAudit.Chunker: Comment-Aware Lean 4 Source Preprocessor
  and Top-Level Declaration Chunker for Empirical Coverage Audits.

  Provides:
  1. `stripCommentsAndStrings`: preserves newlines & column alignments while masking
     nested `/- ... -/` comments, `-- ...` line comments, and string/char literals.
  2. `stripModuleHeader`: removes only Lean 4.22+ module-system boilerplate lines
     (`module`, `public/meta import [all]`, `@[expose] public section`, `public section`,
     `meta section`) to expose parser coverage beyond line 1.
  3. `splitTopLevelChunks`: splits a file into top-level commands/declarations for
     resilient per-declaration parsing and elaboration auditing.
  4. `toTheoremAxiomStub`: converts a `theorem`/`lemma` chunk into an `axiom` header
     (stripping the proof body) for Tier-1 statement-only elaboration measurement.
-/

set_option autoImplicit false

namespace Ix.Frontend.MathlibAudit

/-- A single top-level command or declaration chunk extracted from a Lean 4 file. -/
structure SourceChunk where
  startLine : Nat
  declKw    : String
  isDecl    : Bool
  isTheorem : Bool
  isScope   : Bool
  rawText   : String
  cleanText : String
  deriving Repr, Inhabited

/-- True if `c` can continue a Lean identifier. -/
private def isIdChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c == '?' || c == '!' || c.toNat >= 0x0370

/-- Replace comments (`/- ... -/` nestable, `-- ...`) and string/char literal interiors
    with spaces while preserving every `'\n'` so line and column numbers stay exact. -/
def stripCommentsAndStrings (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let n := cs.size
  let mut out : Array Char := Array.mkEmpty n
  let mut i : Nat := 0
  while i < n do
    let c := cs[i]!
    -- Nested block comment `/- ... -/`
    if c == '/' && i + 1 < n && cs[i + 1]! == '-' then
      let mut depth : Nat := 1
      out := out.push ' '
      out := out.push ' '
      i := i + 2
      while i < n && depth > 0 do
        let ch := cs[i]!
        if ch == '/' && i + 1 < n && cs[i + 1]! == '-' then
          depth := depth + 1
          out := out.push ' '
          out := out.push ' '
          i := i + 2
        else if ch == '-' && i + 1 < n && cs[i + 1]! == '/' then
          depth := depth - 1
          out := out.push ' '
          out := out.push ' '
          i := i + 2
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    -- Line comment `-- ...`
    else if c == '-' && i + 1 < n && cs[i + 1]! == '-' then
      while i < n && cs[i]! != '\n' do
        out := out.push ' '
        i := i + 1
    -- Escaped identifier `«...»`
    else if c == '«' then
      out := out.push c
      i := i + 1
      while i < n && cs[i]! != '»' do
        out := out.push cs[i]!
        i := i + 1
      if i < n then
        out := out.push '»'
        i := i + 1
    -- String literal `"..."`
    else if c == '"' then
      out := out.push '"'
      i := i + 1
      let mut closed := false
      while i < n && !closed do
        let ch := cs[i]!
        if ch == '\\' && i + 1 < n then
          out := out.push ' '
          out := out.push (if cs[i + 1]! == '\n' then '\n' else ' ')
          i := i + 2
        else if ch == '"' then
          out := out.push '"'
          i := i + 1
          closed := true
        else
          out := out.push (if ch == '\n' then '\n' else ' ')
          i := i + 1
    -- Character literal `'x'` / `'\n'` (only when not following an identifier char)
    else if c == '\'' then
      let prevIsId := if i > 0 then isIdChar cs[i - 1]! else false
      if !prevIsId && i + 2 < n && cs[i + 1]! == '\\' then
        let mut j := i + 2
        while j < n && j < i + 8 && cs[j]! != '\'' && cs[j]! != '\n' do
          j := j + 1
        if j < n && cs[j]! == '\'' then
          out := out.push '\''
          for _ in [i + 1 : j] do
            out := out.push ' '
          out := out.push '\''
          i := j + 1
        else
          out := out.push c
          i := i + 1
      else if !prevIsId && i + 2 < n && cs[i + 1]! != '\n' && cs[i + 1]! != '\'' && cs[i + 2]! == '\'' then
        out := out.push '\''
        out := out.push ' '
        out := out.push '\''
        i := i + 3
      else
        out := out.push c
        i := i + 1
    else
      out := out.push c
      i := i + 1
  return String.ofList out.toList

/-- Trim ASCII leading/trailing whitespace. -/
def trimStr (s : String) : String := s.trimAscii.toString

/-- Trim ASCII leading whitespace only. -/
def ltrimStr (s : String) : String := s.trimAsciiStart.toString

/-- Count leading space characters on a line. -/
def leadingSpaces (line : String) : Nat :=
  let rec go : List Char → Nat → Nat
    | ' ' :: rest, acc => go rest (acc + 1)
    | '\t' :: rest, acc => go rest (acc + 2)
    | _, acc => acc
  go line.toList 0

/-- Extract the first whitespace-delimited token of a trimmed string. -/
def firstWord (s : String) : String :=
  let s := ltrimStr s
  let rec go : List Char → List Char → String
    | [], acc => String.ofList acc.reverse
    | c :: rest, acc =>
      if c == ' ' || c == '\t' || c == '\n' || c == '\r' then String.ofList acc.reverse
      else go rest (c :: acc)
  go s.toList []

/-- True if `s` starts with prefix `pre`. -/
def hasPrefix (s pre : String) : Bool :=
  s.startsWith pre

/-- True if `haystack` contains substring `needle`. -/
def hasSubstr (haystack needle : String) : Bool :=
  if needle.isEmpty then true else (haystack.splitOn needle).length > 1

/-- Check if a single trimmed comment-stripped line is Lean 4.22+ module-system boilerplate. -/
private def isModuleBoilerplateLine (cleanTrimmed : String) : Bool :=
  cleanTrimmed == "module" ||
  cleanTrimmed == "prelude" ||
  cleanTrimmed == "public section" ||
  cleanTrimmed == "@[expose] public section" ||
  cleanTrimmed == "meta section" ||
  hasPrefix cleanTrimmed "public import " ||
  hasPrefix cleanTrimmed "meta import " ||
  hasPrefix cleanTrimmed "public meta import " ||
  hasPrefix cleanTrimmed "import all " ||
  hasPrefix cleanTrimmed "public import all " ||
  hasPrefix cleanTrimmed "meta import all "

/-- Strip ONLY Lean 4.22+ module-system boilerplate lines (`module`, `public/meta import`,
    `@[expose] public section`, `public section`, `meta section`) while preserving line numbers. -/
def stripModuleHeader (src : String) : String := Id.run do
  let clean := stripCommentsAndStrings src
  let rawLines := src.splitOn "\n"
  let cleanLines := clean.splitOn "\n"
  let mut out : Array String := #[]
  let n := rawLines.length
  let rawArr := rawLines.toArray
  let cleanArr := cleanLines.toArray
  for i in [0 : n] do
    let r := rawArr[i]!
    let c := if i < cleanArr.size then trimStr cleanArr[i]! else ""
    if isModuleBoilerplateLine c then
      out := out.push ""
    else
      out := out.push r
  return String.intercalate "\n" out.toList

private def declKeywords : List String :=
  ["theorem", "lemma", "def", "abbrev", "structure", "inductive", "coinductive",
   "class", "instance", "axiom", "opaque", "example"]

private def modKeywords : List String :=
  ["private", "protected", "noncomputable", "partial", "unsafe", "public",
   "meta", "scoped", "local", "nonrec"]

private def scopeKeywords : List String :=
  ["namespace", "section", "end", "open", "variable", "universe", "notation",
   "infix", "infixl", "infixr", "prefix", "postfix", "macro", "macro_rules", "syntax"]

private def continuationStarts : List String :=
  ["|", "where", "deriving", ":=", "=>", "↦", "extends", "with", "in", "by",
   "termination_by", "decreasing_by"]

/-- Net bracket depth change on a comment-stripped line. -/
private def lineBracketDelta (cleanLine : String) : Int :=
  cleanLine.toList.foldl (fun d ch =>
    if ch == '(' || ch == '[' || ch == '{' || ch == '⦃' || ch == '⟨' then d + 1
    else if ch == ')' || ch == ']' || ch == '}' || ch == '⦄' || ch == '⟩' then d - 1
    else d) 0

/-- Consume leading `@[...]` blocks and modifier words from a comment-stripped chunk,
    returning `(leadingKeywordAfterMods, charOffsetAfterMods, hasMods)`. -/
def skipLeadingModifiers (clean : String) : String × Nat × Bool := Id.run do
  let cs := clean.toList.toArray
  let n := cs.size
  let mut i : Nat := 0
  let mut hasMods : Bool := false
  while i < n do
    while i < n && (cs[i]! == ' ' || cs[i]! == '\t' || cs[i]! == '\n' || cs[i]! == '\r') do
      i := i + 1
    if i >= n then break
    if cs[i]! == '@' && i + 1 < n && cs[i + 1]! == '[' then
      hasMods := true
      let mut d : Nat := 0
      while i < n do
        if cs[i]! == '[' then d := d + 1
        else if cs[i]! == ']' then
          d := d - 1
          if d == 0 then
            i := i + 1
            break
        i := i + 1
    else
      -- Scan an identifier word
      let start := i
      let mut j := i
      if cs[j]! == '#' then
        j := j + 1
      while j < n && isIdChar cs[j]! do
        j := j + 1
      let word := String.ofList (cs.extract start j).toList
      if word.isEmpty then
        break
      if modKeywords.contains word then
        -- Peek next word to keep `public section` / `public import` / `meta import` intact
        let mut k := j
        while k < n && (cs[k]! == ' ' || cs[k]! == '\t' || cs[k]! == '\n' || cs[k]! == '\r') do
          k := k + 1
        let mut k2 := k
        while k2 < n && isIdChar cs[k2]! do
          k2 := k2 + 1
        let nextWord := String.ofList (cs.extract k k2).toList
        if (word == "public" || word == "meta") && (nextWord == "section" || nextWord == "import") then
          return (word ++ " " ++ nextWord, start, hasMods)
        hasMods := true
        i := j
      else
        return (word, start, hasMods)
  return ("", i, hasMods)

/-- True if `cleanText` contains ONLY leading `@[...]` / modifier keywords waiting for its declaration. -/
private def isPureModifierPrefix (cleanText : String) : Bool :=
  let (kw, _, hasMods) := skipLeadingModifiers cleanText
  hasMods && kw.isEmpty

/-- Split a Lean 4 source file into top-level commands and declarations. -/
def splitTopLevelChunks (src : String) : Array SourceChunk := Id.run do
  let clean := stripCommentsAndStrings src
  let rawLines := (src.splitOn "\n").toArray
  let cleanLines := (clean.splitOn "\n").toArray
  let n := rawLines.size
  let mut chunks : Array SourceChunk := #[]
  let mut curRaw : Array String := #[]
  let mut curClean : Array String := #[]
  let mut curStart : Nat := 1
  let mut inMutual : Bool := false
  let mut depth : Int := 0

  let pushCurrent := fun (chunks : Array SourceChunk) (curRaw curClean : Array String) (curStart : Nat) =>
    let rawT := String.intercalate "\n" curRaw.toList
    let cleanT := String.intercalate "\n" curClean.toList
    if (trimStr cleanT).isEmpty then chunks
    else
      let (kw, _, _) := skipLeadingModifiers cleanT
      let isDecl := declKeywords.contains kw
      let isThm := kw == "theorem" || kw == "lemma"
      let isScope := scopeKeywords.contains kw
      chunks.push {
        startLine := curStart
        declKw := kw
        isDecl := isDecl
        isTheorem := isThm
        isScope := isScope
        rawText := rawT
        cleanText := cleanT
      }

  for idx in [0 : n] do
    let rLine := rawLines[idx]!
    let cLine := if idx < cleanLines.size then cleanLines[idx]! else ""
    let trimmed := trimStr cLine
    if trimmed.isEmpty then
      if !curRaw.isEmpty then
        curRaw := curRaw.push rLine
        curClean := curClean.push cLine
    else
      let indent := leadingSpaces cLine
      let fw := firstWord trimmed
      let mut startsNew := false
      if depth <= 0 then
        if indent == 0 then
          if continuationStarts.contains fw || (hasPrefix fw "|" && !hasPrefix fw "|>") then
            startsNew := false
          else
            startsNew := true
        else if inMutual && indent <= 2 then
          if declKeywords.contains fw || modKeywords.contains fw || hasPrefix fw "@[" then
            startsNew := true
      if startsNew && !curRaw.isEmpty then
        let accClean := String.intercalate "\n" curClean.toList
        if isPureModifierPrefix accClean then
          curRaw := curRaw.push rLine
          curClean := curClean.push cLine
          let nextD := depth + lineBracketDelta cLine
          depth := if nextD < 0 then 0 else nextD
        else
          chunks := pushCurrent chunks curRaw curClean curStart
          let (prevKw, _, _) := skipLeadingModifiers accClean
          if prevKw == "mutual" then inMutual := true
          else if prevKw == "end" && inMutual then inMutual := false
          curRaw := #[rLine]
          curClean := #[cLine]
          curStart := idx + 1
          let nextD := lineBracketDelta cLine
          depth := if nextD < 0 then 0 else nextD
      else
        if curRaw.isEmpty then
          curStart := idx + 1
        curRaw := curRaw.push rLine
        curClean := curClean.push cLine
        let nextD := depth + lineBracketDelta cLine
        depth := if nextD < 0 then 0 else nextD

  if !curRaw.isEmpty then
    chunks := pushCurrent chunks curRaw curClean curStart
  return chunks

/-- Convert a `theorem` or `lemma` declaration into an `axiom` signature stub
    by replacing the `theorem`/`lemma` keyword with `axiom` and dropping the
    top-level proof body (`:= ...` or pattern-matching `| ...` at bracket depth 0).
    Used to measure Tier-1 statement-only parsing and elaboration cleanly. -/
def toTheoremAxiomStub (rawDecl : String) : Option String := Id.run do
  let clean := stripCommentsAndStrings rawDecl
  let (kw, kwIdx, _) := skipLeadingModifiers clean
  if kw != "theorem" && kw != "lemma" then
    return none
  let rawCs := rawDecl.toList.toArray
  let cleanCs := clean.toList.toArray
  let n := min rawCs.size cleanCs.size
  if kwIdx + kw.length > n then return none
  -- Find depth-0 `:=` or pattern-matching `|` after `kwIdx + kw.length`
  let mut i := kwIdx + kw.length
  let mut depth : Nat := 0
  let mut seenColon := false
  let mut splitPos : Option Nat := none
  while i < n do
    let ch := cleanCs[i]!
    if ch == '(' || ch == '[' || ch == '{' || ch == '⦃' || ch == '⟨' then
      depth := depth + 1
      i := i + 1
    else if ch == ')' || ch == ']' || ch == '}' || ch == '⦄' || ch == '⟩' then
      depth := depth - 1
      i := i + 1
    else if depth == 0 then
      if ch == ':' && i + 1 < n && cleanCs[i + 1]! == '=' then
        splitPos := some i
        break
      else if ch == ':' && (i == 0 || cleanCs[i - 1]! != ':') then
        seenColon := true
        i := i + 1
      else if ch == '|' && (i + 1 >= n || cleanCs[i + 1]! != '|') && (i == 0 || cleanCs[i - 1]! != '|') then
        if seenColon then
          splitPos := some i
          break
        i := i + 1
      else
        i := i + 1
    else
      i := i + 1
  let endPos := splitPos.getD n
  if !seenColon then
    return none
  let pre := String.ofList (rawCs.extract 0 kwIdx).toList
  let rest := String.ofList (rawCs.extract (kwIdx + kw.length) endPos).toList
  return some (pre ++ "axiom" ++ rest)

/-- Extract a compact 1-line snippet around 1-based line `lineNo`. -/
def extractLineSnippet (src : String) (lineNo : Nat) (maxLen : Nat := 115) : String :=
  let lines := (src.splitOn "\n").toArray
  let idx := if lineNo > 0 then lineNo - 1 else 0
  let rawLine := if idx < lines.size then trimStr lines[idx]! else ""
  if rawLine.length <= maxLen then rawLine
  else String.ofList (rawLine.toList.take maxLen) ++ "…"

/-- Parse `<input>:<line>:<col>: <msg>` from `Ix.Frontend.Parser`'s formatted error string. -/
def parseParserErrLoc (err : String) : Nat × Nat × String :=
  match err.splitOn ":" with
  | _ :: lineStr :: colStr :: rest =>
    let ln := lineStr.toNat?.getD 1
    let col := colStr.toNat?.getD 1
    let msg := trimStr (String.intercalate ":" rest)
    (ln, col, msg)
  | _ => (1, 1, err)

/-- Extract the short token / characters starting at 1-based `(lineNo, colNo)` in `src`.
    If `(lineNo, colNo)` points past the end of `lineNo`, peeks the first non-space token
    on the next non-empty line so multi-line parse errors report the true offending token. -/
def extractTokenAtLineCol (src : String) (lineNo colNo : Nat) : String := Id.run do
  let lines := (src.splitOn "\n").toArray
  let lIdx := if lineNo > 0 then lineNo - 1 else 0
  if lIdx >= lines.size then return "<EOF>"
  let scanFrom (cs : Array Char) (startCol : Nat) : Option String := Id.run do
    let mut i := startCol
    while i < cs.size && (cs[i]! == ' ' || cs[i]! == '\t') do
      i := i + 1
    if i >= cs.size then return none
    let c0 := cs[i]!
    if isIdChar c0 || c0 == '#' then
      let mut j := i + 1
      while j < cs.size && (isIdChar cs[j]! || cs[j]! == '.') do
        j := j + 1
      return some (String.ofList (cs.extract i (min j (i + 32))).toList)
    else
      let mut j := i + 1
      while j < cs.size && j < i + 6 && cs[j]! != ' ' && cs[j]! != '\t' && !isIdChar cs[j]! do
        j := j + 1
      return some (String.ofList (cs.extract i j).toList)
  let cIdx := if colNo > 0 then colNo - 1 else 0
  if let some tok := scanFrom lines[lIdx]!.toList.toArray cIdx then
    return tok
  -- Peek next non-empty line when parser reported error at end-of-line
  for k in [lIdx + 1 : min (lIdx + 4) lines.size] do
    if let some tok := scanFrom lines[k]!.toList.toArray 0 then
      return tok
  return "<EOL>"

/-- True if 1-based column `colNo` on `line` lies inside an `@[...]` attribute list. -/
def isColInsideAttr (line : String) (colNo : Nat) : Bool := Id.run do
  let cs := line.toList.toArray
  let stop := min (if colNo > 0 then colNo else 1) cs.size
  let mut i : Nat := 0
  let mut depth : Nat := 0
  while i < stop do
    if depth == 0 && cs[i]! == '@' && i + 1 < cs.size && cs[i + 1]! == '[' then
      depth := 1
      i := i + 2
    else if depth > 0 then
      if cs[i]! == '[' then depth := depth + 1
      else if cs[i]! == ']' then depth := depth - 1
      i := i + 1
    else
      i := i + 1
  return depth > 0

/-- Extract raw 1-based line `lineNo` from `src`. -/
def getRawLine (src : String) (lineNo : Nat) : String :=
  let lines := (src.splitOn "\n").toArray
  let idx := if lineNo > 0 then lineNo - 1 else 0
  if idx < lines.size then lines[idx]! else ""

/-- Extract the token at byte offset `bytePos` in `src` (for `ElabError.pos?`). -/
def extractTokenAtBytePos (src : String) (bytePos : Nat) : Nat × String := Id.run do
  let bytes := src.toUTF8
  let stop := min bytePos bytes.size
  let mut lineNo : Nat := 1
  let mut lastNl : Nat := 0
  for idx in [0 : stop] do
    if bytes[idx]! == 10 then
      lineNo := lineNo + 1
      lastNl := idx + 1
  let colApprox := stop - lastNl + 1
  return (lineNo, extractTokenAtLineCol src lineNo colApprox)

end Ix.Frontend.MathlibAudit
