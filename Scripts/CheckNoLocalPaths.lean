import Lean

/-! # No local absolute paths in tracked files (`Scripts/CheckNoLocalPaths.lean`)

A tracked file must not name a path of the machine it was written on: a home directory
(`/home/<user>/…`, `/Users/<user>/…`). Such a path works on one machine only, so a test or a
script that reads it is silently skipped or broken everywhere else, and a document that
cites it cites nothing. Inputs that live outside the repository are passed as arguments or
environment variables instead.

Every tracked text file is checked (`git grep` selects the candidates; binary files are
skipped), except those under `plans/`, the working-notes directory `AGENTS.md` keeps out of
the shipped tree (it is in `.gitignore`).
Exit 0 when no file names such a path, 1 with one line per occurrence otherwise, and 2 when
the file list cannot be read. Run from the repository root:

```
lean --run Scripts/CheckNoLocalPaths.lean
lean --run Scripts/CheckNoLocalPaths.lean --self-test
```
-/

namespace CheckNoLocalPaths

/-- Directories whose files are not checked. -/
def exempt : List String := ["plans/"]

def isLower (b : UInt8) : Bool := b ≥ 'a'.toNat.toUInt8 && b ≤ 'z'.toNat.toUInt8
def isAlpha (b : UInt8) : Bool := isLower b || (b ≥ 'A'.toNat.toUInt8 && b ≤ 'Z'.toNat.toUInt8)

def homePrefixes : List (List UInt8 × (UInt8 → Bool)) :=
  [("/home/".toUTF8.toList, isLower), ("/Users/".toUTF8.toList, isAlpha)]

/-- Whether `bytes` at offset `i` starts a home-directory path. -/
def homePathAt (bytes : ByteArray) (i : Nat) : Bool :=
  homePrefixes.any fun (pre, next) =>
    (pre.zipIdx.all fun (b, j) => bytes.get! (i + j) == b) &&
      i + pre.length < bytes.size && next (bytes.get! (i + pre.length))

/-- The 1-based line numbers of `bytes` that contain a home-directory path. -/
def offendingLines (bytes : ByteArray) : Array Nat := Id.run do
  let mut out := #[]
  let mut line := 1
  let mut lastReported := 0
  for i in [0:bytes.size] do
    let b := bytes.get! i
    if b == '\n'.toNat.toUInt8 then
      line := line + 1
    else if b == '/'.toNat.toUInt8 && line != lastReported && homePathAt bytes i then
      out := out.push line
      lastReported := line
  return out

def selfTest : IO Unit := do
  -- the controls are assembled so that this file itself names no such path
  let home := "/ho" ++ "me/"
  let users := "/Us" ++ "ers/"
  for bad in [s!"see {home}alice/src/x.lean", s!"{users}Bob/x", s!"a\nb {home}c/d"] do
    if (offendingLines bad.toUTF8).isEmpty then
      throw (IO.userError s!"no-local-paths: control not detected: {bad}")
  for good in ["/home/", "/homework/x", "/home/X", "$HOME/x", "~/repos/x", "/tmp/x", "/Users/"] do
    unless (offendingLines good.toUTF8).isEmpty do
      throw (IO.userError s!"no-local-paths: ordinary text flagged: {good}")

/-- The tracked text files that contain `/home/` or `/Users/` at all (`git grep` skips
binary files), outside the exempt directories: the candidates `offendingLines` decides on. -/
def candidates : IO (Option (Array String)) := do
  let args := #["grep", "-l", "-z", "-I", "-F", "-e", "/home/", "-e", "/Users/", "--", "."] ++
    exempt.toArray.map (s!":!{·}")
  let out ← IO.Process.output { cmd := "git", args }
  -- `git grep` exits 1 when nothing matches
  if out.exitCode > 1 then
    IO.eprintln s!"no-local-paths: git grep failed: {out.stderr}"
    return none
  return some ((out.stdout.splitOn "\u0000").filter (!·.isEmpty)).toArray

def check : IO UInt32 := do
  let some files ← candidates | return 2
  let mut hits := 0
  for f in files do
    for line in offendingLines (← IO.FS.readBinFile f) do
      IO.eprintln s!"{f}:{line}: a home-directory path"
      hits := hits + 1
  if hits == 0 then
    IO.println "no-local-paths: no tracked file names a home-directory path."
    return 0
  IO.eprintln s!"no-local-paths: {hits} lines name a home-directory path."
  return 1

end CheckNoLocalPaths

def main (args : List String) : IO UInt32 := do
  CheckNoLocalPaths.selfTest
  if args == ["--self-test"] then
    IO.println "no-local-paths: scanner controls passed."
    return 0
  CheckNoLocalPaths.check
