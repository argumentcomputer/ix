/-! # New private task-label guard (`Scripts/CheckNewTaskLabels.lean`)

Prevent additions of private task references while older comments are reviewed.

Pure Lean 4 replacement for `Scripts/CheckNewTaskLabels.py`.

Usage:
  `lean --run Scripts/CheckNewTaskLabels.lean <40-hex-base-sha>`
  `lean --run Scripts/CheckNewTaskLabels.lean --self-test`
-/

namespace CheckNewTaskLabels

-- Paths whose pre-existing task references may not be reworded yet. The source
-- text of IxCK/Kernel/PropWhen.lean and IxCK/Kernel/DeclCheck.lean, comments
-- included, is part of the pinned IxVM-C closure: their oleans carry the text,
-- and closure_blake3 in tools/ixvm-c.pin.json binds them. Their labels are to
-- be reworded at the next pin cascade, together with the new pin.
def defaultExempt : List String :=
  ["IxCK/Kernel/PropWhen.lean", "IxCK/Kernel/DeclCheck.lean"]

private def isWordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_'

private def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c == '\x0b' || c == '\x0c'

private def toLowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- Match `\btasks?\s+#\d+` case-insensitively anywhere in `line`. -/
def hasTaskLabel (line : String) : Bool := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let mut i := 0
  while i + 6 < n do
    let wordStart := i == 0 || !isWordChar cs[i - 1]!
    if wordStart &&
       toLowerAscii cs[i]! == 't' &&
       toLowerAscii cs[i + 1]! == 'a' &&
       toLowerAscii cs[i + 2]! == 's' &&
       toLowerAscii cs[i + 3]! == 'k' then
      let mut j := i + 4
      if j < n && toLowerAscii cs[j]! == 's' then
        j := j + 1
      let wsStart := j
      while j < n && isAsciiSpace cs[j]! do
        j := j + 1
      if j > wsStart && j < n && cs[j]! == '#' then
        j := j + 1
        if j < n && cs[j]!.isDigit then
          return true
    i := i + 1
  return false

/-- Parse unified diff lines and return `(path, lineNumber)` for each added non-exempt line
matching `hasTaskLabel`. -/
def additions (diffLines : List String) (exempt : List String := defaultExempt) :
    List (String × Nat) := Id.run do
  let mut path := ""
  let mut inHunk := false
  let mut number : Nat := 0
  let mut out : Array (String × Nat) := #[]
  for line in diffLines do
    if line.startsWith "diff --git " then
      inHunk := false
    else if line.startsWith "+++ " && !inHunk then
      let raw := (line.drop 4).toString
      path := ((raw.dropPrefix? "b/").map (·.toString)).getD raw
    else if line.startsWith "@@ " then
      let toks := (line.splitOn " ").filter (!·.isEmpty)
      let newRange := (toks.drop 2).headD ""
      let startStr := (newRange.splitOn ",").headD ""
      let digits := ((startStr.dropPrefix? "+").map (·.toString)).getD startStr
      number := digits.toNat?.getD 0
      inHunk := true
    else if inHunk && line.startsWith "+" then
      let content := (line.drop 1).toString
      if !exempt.contains path && hasTaskLabel content then
        out := out.push (path, number)
      number := number + 1
    else if inHunk && line.startsWith " " then
      number := number + 1
  return out.toList

private def isFullHexSha (s : String) : Bool :=
  s.length == 40 && s.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

def selfTest : IO Unit := do
  -- Assemble the keyword dynamically so this self-test file does not trigger itself in diffs.
  let tLower := "ta" ++ "sk"
  let tCap := "Ta" ++ "sk"
  let diff :=
    "diff --git a/A.lean b/A.lean\n" ++
    "--- a/A.lean\n" ++
    "+++ b/A.lean\n" ++
    "@@ -4 +4,4 @@\n" ++
    s!"--- {tLower} #11\n" ++
    s!"+-- {tCap} #50\n" ++
    s!"+-- {tLower}s #1 and #2\n" ++
    s!"+-- sub{tLower}s #2\n" ++
    "+-- rank #1\n" ++
    "@@ -21,0 +25 @@\n" ++
    s!"+-- {tLower} #3\n"
  let got := additions (diff.splitOn "\n")
  let expected := [("A.lean", 4), ("A.lean", 5), ("A.lean", 25)]
  unless got == expected do
    throw <| IO.userError s!"Task reference scanner control failed: got {repr got}, expected {repr expected}"
  let exemptDiff :=
    "diff --git a/Ex/Pinned.lean b/Ex/Pinned.lean\n" ++
    "--- a/Ex/Pinned.lean\n" ++
    "+++ b/Ex/Pinned.lean\n" ++
    "@@ -0,0 +1,2 @@\n" ++
    s!"+-- {tLower} #7\n" ++
    s!"+-- {tLower}s #8 and #9\n" ++
    "diff --git a/Ex/Other.lean b/Ex/Other.lean\n" ++
    "--- a/Ex/Other.lean\n" ++
    "+++ b/Ex/Other.lean\n" ++
    "@@ -0,0 +1,2 @@\n" ++
    "+-- plain line\n" ++
    s!"+-- {tLower} #7\n"
  let found := additions (exemptDiff.splitOn "\n") ["Ex/Pinned.lean"]
  unless found == [("Ex/Other.lean", 2)] do
    throw <| IO.userError s!"Task reference exemption control failed: got {repr found}"

def run (base : String) : IO UInt32 := do
  unless isFullHexSha base do
    IO.eprintln "Expected a full base commit SHA"
    return 1
  let out ← IO.Process.output {
    cmd := "git"
    args := #["-c", "diff.renameLimit=0", "diff", "--no-color", "--no-ext-diff", "--no-textconv",
      "--unified=0", base, "HEAD", "--", "*.lean", "*.rs", "*.md"]
  }
  unless out.exitCode == 0 do
    IO.eprint out.stderr
    return out.exitCode
  let failures := additions (out.stdout.splitOn "\n")
  for (path, line) in failures do
    IO.eprintln s!"{path}:{line} explain the reason instead of citing a private task"
  return if failures.isEmpty then 0 else 1

end CheckNewTaskLabels

def main (args : List String) : IO UInt32 := do
  CheckNewTaskLabels.selfTest
  match args with
  | ["--self-test"] =>
    IO.println "[new-task-labels] self-test passed."
    return 0
  | [base] => CheckNewTaskLabels.run base
  | _ =>
    IO.eprintln "usage: CheckNewTaskLabels.lean [--self-test | <40-hex-base-sha>]"
    return 2
