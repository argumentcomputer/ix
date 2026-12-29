import Ix.Address
import IxDE.AgentM.Wire
import IxDE.Wiki.Wire

/-!
# `IxDE.Git.Plumbing` — Pure Lean Real-`git` Plumbing Wrapper (Binary-Safe, Zero Shell, Atomic CAS)

Wraps real `git` plumbing (`init`, `hash-object -w --stdin`, `mktree -z`, `commit-tree`,
`update-ref --stdin`, `cat-file --batch`, `cat-file -t`, `cat-file -s`, `ls-tree -z`,
`for-each-ref`, `rev-parse`, `fsck --full --strict`) strictly via direct `argv` arrays
through `IO.Process.output` / `IO.Process.spawn`:
- **ZERO shell interpolation:** every argument is validated for embedded NUL bytes and passed
  directly via `argv`.
- **Format-agnostic:** defaults to `--object-format=sha256 --ref-format=reftable` for fresh
  IxDE 0.7 repos, while transparently opening and operating on both SHA-256 and SHA-1
  repositories and both `reftable` and `files` reference backends.
- **100% binary-safe blob I/O:** raw `ByteArray` pipes (`hash-object -w --stdin` and
  `cat-file --batch`); binary blobs NEVER roundtrip through UTF-8 `String`!
- **Atomic CAS `update-ref --stdin`:** explicit `start` / `update` / `delete` / `verify` /
  `prepare` / `commit` transactions with zero-OID create-only and exact `oldoid` CAS,
  returning typed `GitError.refConflict` fail-closed on stale `oldoid`.
- **Canonical Git tree-entry sorting:** matches `git fsck --full --strict` (`/` virtual suffix
  for `TreeMode.tree` entries).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Git

open IxDE.AgentM.Wire
open IxDE.Wiki.Wire

export IxDE.Wiki.Wire (GitObjectFormat GitOid)

/-! ## 1. Format & Error Types -/

/-- Git reference storage backend format. -/
inductive RefFormat where
  | files
  | reftable
  deriving BEq, DecidableEq, Repr, Inhabited

namespace RefFormat

def asGitArg : RefFormat → String
  | .files => "files"
  | .reftable => "reftable"

def ofGitArg? : String → Option RefFormat
  | "files" => some .files
  | "reftable" => some .reftable
  | _ => none

end RefFormat

def _root_.IxDE.Wiki.Wire.GitObjectFormat.asGitArg : GitObjectFormat → String
  | .sha1 => "sha1"
  | .sha256 => "sha256"

def _root_.IxDE.Wiki.Wire.GitObjectFormat.ofGitArg? : String → Option GitObjectFormat
  | "sha1" => some .sha1
  | "sha256" => some .sha256
  | _ => none

def _root_.IxDE.Wiki.Wire.GitObjectFormat.byteLen : GitObjectFormat → Nat
  | .sha1 => 20
  | .sha256 => 32

def _root_.IxDE.Wiki.Wire.GitObjectFormat.hexLen (fmt : GitObjectFormat) : Nat :=
  fmt.byteLen * 2

def _root_.IxDE.Wiki.Wire.GitOid.zero : GitObjectFormat → GitOid
  | .sha1 => GitOid.zeroSha1
  | .sha256 => GitOid.zeroSha256

/-- Structured fail-closed error type for all `IxDE.Git` operations. -/
inductive GitError where
  | unsupportedObjectFormat (found hint : String)
  | integrityMismatch (address : Address) (expected actual : String)
  | b2m16VerificationFailed (address : Address) (chunkIndex : Nat) (reason : String)
  | invalidPointer (reason : String)
  | wireFormat (reason : String)
  | objectNotFound (address : Address)
  | refConflict (refName : String) (expected actual : Option GitOid)
  | contention (attempts : Nat)
  | invalidRefName (refName reason : String)
  | invalidIdentifier (kind value reason : String)
  | corruptRepository (reason : String)
  | gitCommandFailed (cmd : String) (exitCode : UInt32) (stderr : String)
  | ioError (msg : String)
  deriving BEq, Repr

namespace GitError

def toMessage : GitError → String
  | .unsupportedObjectFormat found hint =>
    s!"unsupported Git object format '{found}'; {hint}"
  | .integrityMismatch addr exp act =>
    s!"B2M16 integrity mismatch for {hex128OfAddr addr}: expected {exp}, got {act}"
  | .b2m16VerificationFailed addr idx reason =>
    s!"B2M16 streaming verification failed for {hex128OfAddr addr} at chunk #{idx}: {reason}"
  | .invalidPointer reason =>
    s!"invalid IXPT v1.0 pointer record: {reason}"
  | .wireFormat reason =>
    s!"invalid binary wire record: {reason}"
  | .objectNotFound addr =>
    s!"object not found: {hex128OfAddr addr}"
  | .refConflict ref exp act =>
    s!"ref CAS conflict on '{ref}': expected {exp.map GitOid.toHex}, actual {act.map GitOid.toHex}"
  | .contention attempts =>
    s!"CAS contention exhausted after {attempts} attempts"
  | .invalidRefName ref reason =>
    s!"invalid Git ref name '{ref}': {reason}"
  | .invalidIdentifier kind val reason =>
    s!"invalid {kind} '{val}': {reason}"
  | .corruptRepository reason =>
    s!"corrupt repository state: {reason}"
  | .gitCommandFailed cmd code stderr =>
    s!"git command '{cmd}' failed (exit {code}): {stderr}"
  | .ioError msg =>
    s!"I/O error: {msg}"

instance : ToString GitError := ⟨GitError.toMessage⟩

end GitError

/-! ## 2. Strict Lowercase Hex OID Parsing -/

private def parseLowerHexPairsAux : List Char → List UInt8 → Option (List UInt8)
  | [], acc => some acc.reverse
  | c1 :: c2 :: rest, acc =>
    match IxDE.Wiki.Wire.hexValLower? c1, IxDE.Wiki.Wire.hexValLower? c2 with
    | some h1, some h2 => parseLowerHexPairsAux rest (((h1 <<< 4) ||| h2) :: acc)
    | _, _ => none
  | [_], _ => none

/-- Decode a strict 40-char (SHA-1) or 64-char (SHA-256) lowercase hex string into a `GitOid`. -/
def _root_.IxDE.Wiki.Wire.GitOid.fromHex? (s : String) : Option GitOid :=
  let cs := s.toList
  if cs.length == 40 then
    match parseLowerHexPairsAux cs [] with
    | some bs => if bs.length == 20 then some (.sha1 (ByteArray.mk bs.toArray)) else none
    | none => none
  else if cs.length == 64 then
    match parseLowerHexPairsAux cs [] with
    | some bs => if bs.length == 32 then some (.sha256 (ByteArray.mk bs.toArray)) else none
    | none => none
  else
    none

/-- Decode lowercase hex enforcing an exact repository `GitObjectFormat`. -/
def _root_.IxDE.Wiki.Wire.GitOid.fromHexForFormat (s : String) (fmt : GitObjectFormat) :
    Except GitError GitOid :=
  match GitOid.fromHex? s with
  | none =>
    .error (.corruptRepository s!"expected {fmt.hexLen} lowercase hex chars for {fmt.asGitArg} OID, got '{s}'")
  | some oid =>
    if oid.format != fmt then
      .error (.unsupportedObjectFormat oid.format.asGitArg s!"repository uses '{fmt.asGitArg}' object format")
    else
      .ok oid

/-! ## 3. Pure Ref-Name, Embedded-NUL, & Canonical Git Tree-Entry Sorting -/

/-- True iff `s` contains an embedded NUL (`\x00`) character. -/
def hasNulChar (s : String) : Bool :=
  s.toList.any (· == '\x00')

/-- Reject strings containing embedded NUL bytes before passing to OS process argv. -/
def validateNoNul (label value : String) : Except GitError Unit :=
  if hasNulChar value then
    .error (.invalidIdentifier label value "contains embedded NUL byte")
  else
    .ok ()

/-- True iff `cs` contains the consecutive two-character sequence `[c1, c2]`. -/
def containsConsecutive (c1 c2 : Char) : List Char → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest => (a == c1 && b == c2) || containsConsecutive c1 c2 (b :: rest)

private def isForbiddenRefByte (b : UInt8) : Bool :=
  b ≤ 0x20 || b == 0x7f ||
  b == 0x7e || -- '~'
  b == 0x5e || -- '^'
  b == 0x3a || -- ':'
  b == 0x3f || -- '?'
  b == 0x2a || -- '*'
  b == 0x5b || -- '['
  b == 0x5c    -- '\\'

/-- Strict fail-closed validation of a full Git ref name under `refs/`.
    Rejects NUL bytes, missing `refs/` prefix, trailing `/`, `.`, `.lock`, forbidden
    sequences (`//`, `..`, `@{`), empty or dot-bounded path components, and control/glob bytes. -/
def validateRefName (name : String) : Except GitError Unit :=
  if hasNulChar name then
    .error (.invalidRefName name "ref name contains embedded NUL byte")
  else if !name.startsWith "refs/" || name.length ≤ 5 then
    .error (.invalidRefName name "ref name must start with `refs/` and be non-empty")
  else if name.endsWith "/" || name.endsWith "." || name.endsWith ".lock" then
    .error (.invalidRefName name "ref name cannot end with `/`, `.`, or `.lock`")
  else if containsConsecutive '/' '/' name.toList ||
          containsConsecutive '.' '.' name.toList ||
          containsConsecutive '@' '{' name.toList then
    .error (.invalidRefName name "ref name contains forbidden sequence (`//`, `..`, `@{`)")
  else
    let comps := name.splitOn "/"
    if !comps.all (fun comp =>
      !comp.isEmpty && !comp.startsWith "." && !comp.endsWith "." && !comp.endsWith ".lock") then
      .error (.invalidRefName name "invalid ref path component")
    else if name.toUTF8.data.toList.any isForbiddenRefByte then
      .error (.invalidRefName name "ref name contains forbidden control or glob character")
    else
      .ok ()

/-- Validate a single Git tree entry filename (no NUL, no `/`, non-empty, not `.` or `..`). -/
def validateTreeEntryName (name : String) : Except GitError Unit :=
  if name.isEmpty || name == "." || name == ".." then
    .error (.invalidIdentifier "tree entry" name "cannot be empty, `.`, or `..`")
  else if hasNulChar name || name.toList.any (· == '/') then
    .error (.invalidIdentifier "tree entry" name "cannot contain NUL or `/`")
  else
    .ok ()

/-- Git tree entry file mode. -/
inductive TreeMode where
  | blob     -- 100644
  | blobExec -- 100755
  | tree     -- 040000
  | symlink  -- 120000
  | commit   -- 160000
  deriving BEq, DecidableEq, Repr, Inhabited

namespace TreeMode

def modeString : TreeMode → String
  | .blob => "100644"
  | .blobExec => "100755"
  | .tree => "040000"
  | .symlink => "120000"
  | .commit => "160000"

def typeString : TreeMode → String
  | .blob => "blob"
  | .blobExec => "blob"
  | .tree => "tree"
  | .symlink => "blob"
  | .commit => "commit"

def ofModeString? : String → Option TreeMode
  | "100644" => some .blob
  | "100755" => some .blobExec
  | "040000" | "40000" => some .tree
  | "120000" => some .symlink
  | "160000" => some .commit
  | _ => none

end TreeMode

/-- One entry in a Git tree object. -/
structure TreeEntry where
  mode : TreeMode
  name : String
  oid  : GitOid
  deriving BEq, Repr, Inhabited

private def cmpGitTreeEntryAux (aBytes bBytes : ByteArray) (aIsTree bIsTree : Bool) (i : Nat) :
    Ordering :=
  let minLen := min aBytes.size bBytes.size
  if h : i < minLen then
    let ab := aBytes[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_left _ _))
    let bb := bBytes[i]'(Nat.lt_of_lt_of_le h (Nat.min_le_right _ _))
    if ab < bb then .lt
    else if bb < ab then .gt
    else cmpGitTreeEntryAux aBytes bBytes aIsTree bIsTree (i + 1)
  else
    let aNext : Option UInt8 :=
      if ha : minLen < aBytes.size then some (aBytes[minLen]'ha)
      else if aIsTree then some 0x2F
      else none
    let bNext : Option UInt8 :=
      if hb : minLen < bBytes.size then some (bBytes[minLen]'hb)
      else if bIsTree then some 0x2F
      else none
    match aNext, bNext with
    | none, none => .eq
    | none, some _ => .lt
    | some _, none => .gt
    | some x, some y => compare x y
termination_by min aBytes.size bBytes.size - i

/-- Canonical Git tree-entry comparator matching `git fsck --full --strict`:
    compares UTF-8 name bytes, treating a directory (`TreeMode.tree`) as if followed by `'/'` (`0x2F`). -/
def cmpGitTreeEntry (a b : TreeEntry) : Ordering :=
  cmpGitTreeEntryAux a.name.toUTF8 b.name.toUTF8 (a.mode == .tree) (b.mode == .tree) 0

private def insertSortedTreeEntry (e : TreeEntry) : List TreeEntry → List TreeEntry
  | [] => [e]
  | x :: rest =>
    match cmpGitTreeEntry e x with
    | .lt => e :: x :: rest
    | .eq => e :: x :: rest
    | .gt => x :: insertSortedTreeEntry e rest

/-- Sort `TreeEntry` items in exact canonical Git tree order (`git fsck --full --strict`). -/
def sortTreeEntries (entries : List TreeEntry) : List TreeEntry :=
  entries.foldl (fun acc e => insertSortedTreeEntry e acc) []

/-- One compare-and-swap update inside an atomic `update-ref --stdin` transaction. -/
structure RefUpdate where
  refName     : String
  expectedOld : Option GitOid
  newOid      : Option GitOid
  deriving BEq, Repr, Inhabited

namespace RefUpdate

def create (refName : String) (newOid : GitOid) : RefUpdate :=
  { refName, expectedOld := none, newOid := some newOid }

def update (refName : String) (expectedOld : Option GitOid) (newOid : GitOid) : RefUpdate :=
  { refName, expectedOld, newOid := some newOid }

def delete (refName : String) (expectedOld : GitOid) : RefUpdate :=
  { refName, expectedOld := some expectedOld, newOid := none }

end RefUpdate

/-- Decoded Git commit metadata. -/
structure CommitInfo where
  oid               : GitOid
  tree              : GitOid
  parents           : List GitOid
  message           : String
  commitTimeSeconds : Int
  deriving BEq, Repr, Inhabited

/-- Handle to an initialized or opened Git repository (SHA-256 or SHA-1, `reftable` or `files`). -/
structure GitRepo where
  gitDir       : System.FilePath
  commonDir    : System.FilePath
  worktreeDir? : Option System.FilePath
  objectFormat : GitObjectFormat
  refFormat    : RefFormat
  deriving Repr, Inhabited

/-! ## 4. Canonical `.gitattributes` Helper -/

/-- Canonical `.gitattributes` rules matching `crates/ixde-git/src/repo.rs`. -/
def ixdeGitattributesLines : List String := [
  "*.ix merge=ixvcs",
  "*.ixp -delta",
  "*.ixs -delta",
  "*.ixsp -delta",
  "*.ixe -delta"
]

/-- Ensure `.gitattributes` in `worktreeRoot` contains all canonical IxDE rules
    without clobbering existing lines. -/
def ensureGitattributes (worktreeRoot : System.FilePath) : IO (Except GitError Unit) := do
  let path := worktreeRoot / ".gitattributes"
  let existing ← do
    if ← path.pathExists then
      match ← (IO.FS.readFile path).toBaseIO with
      | .ok s => pure s
      | .error e => return .error (.ioError s!"reading {path}: {e}")
    else
      pure ""
  let existingLines := (existing.splitOn "\n").map (fun l => l.trimAscii.toString)
  let mut updated := existing
  if !updated.isEmpty && !updated.endsWith "\n" then
    updated := updated ++ "\n"
  for rule in ixdeGitattributesLines do
    if !existingLines.contains rule then
      updated := updated ++ rule ++ "\n"
  match ← (IO.FS.writeFile path updated).toBaseIO with
  | .ok () => return .ok ()
  | .error e => return .error (.ioError s!"writing {path}: {e}")

/-! ## 5. Binary-Safe Process Execution Helpers (Direct `argv`, Zero Shell) -/

private def validateArgsNoNul (args : Array String) : Except GitError Unit := do
  for a in args do
    validateNoNul "git argv" a

private def concatByteArrays (chunks : Array ByteArray) : ByteArray := Id.run do
  let total := chunks.foldl (fun acc c => acc + c.size) 0
  let mut out := ByteArray.emptyWithCapacity total
  for c in chunks do
    out := out ++ c
  return out

/-- Default maximum stdout byte cap for binary `git` pipe reads (`128 MiB`, `P2-3`). -/
def DEFAULT_MAX_PIPE_BYTES : Nat := 128 * 1024 * 1024

private def readHandleAllAux (h : IO.FS.Handle) (maxBytes soFar : Nat) (acc : Array ByteArray) :
    Nat → IO (Except GitError (Array ByteArray))
  | 0 => return .error (.ioError s!"pipe read fuel exhausted before EOF ({soFar} bytes read)")
  | fuel + 1 => do
    let chunk ← h.read 65536
    if chunk.isEmpty then
      return .ok acc
    else
      let nextTotal := soFar + chunk.size
      if nextTotal > maxBytes then
        return .error (.ioError s!"pipe output exceeded maxBytes cap ({nextTotal} > {maxBytes})")
      readHandleAllAux h maxBytes nextTotal (acc.push chunk) fuel

/-- Total bounded binary read-to-EOF from an `IO.FS.Handle` (`P2-3`: fails closed on
    `maxBytes` or fuel exhaustion instead of silently truncating!). -/
def readHandleAll (h : IO.FS.Handle) (maxBytes : Nat := DEFAULT_MAX_PIPE_BYTES) :
    IO (Except GitError ByteArray) := do
  let fuel := (maxBytes / 65536) + 4096
  match ← readHandleAllAux h maxBytes 0 #[] fuel with
  | .error e => return .error e
  | .ok chunks => return .ok (concatByteArrays chunks)

private def writeAndCloseStdin (stdin : IO.FS.Handle) (data : ByteArray) : IO Unit := do
  if !data.isEmpty then
    stdin.write data
  stdin.flush

/-- Execute `git` with direct `argv` and capture UTF-8 stdout (for ASCII plumbing outputs). -/
def runGitText (args : Array String) (cwd? : Option System.FilePath := none)
    (env : Array (String × Option String) := #[]) : IO (Except GitError String) := do
  match validateArgsNoNul args with
  | .error e => return .error e
  | .ok () =>
    match ← (IO.Process.output { cmd := "git", args, cwd := cwd?, env }).toBaseIO with
    | .error e => return .error (.ioError s!"spawning git: {e}")
    | .ok out =>
      if out.exitCode != 0 then
        let cmdLabel := "git " ++ " ".intercalate args.toList
        return .error (.gitCommandFailed cmdLabel out.exitCode out.stderr.trimAscii.toString)
      return .ok out.stdout

/-- Execute `git` with direct `argv`, raw `ByteArray` stdin, and raw `ByteArray` stdout
    (NEVER roundtrips binary data through UTF-8 `String`!).
    Drains stdout and stderr CONCURRENTLY with writing stdin (`P2-3`: prevents pipe deadlock
    when `stdinData > 64 KiB` and `git` emits early stdout/stderr!) and enforces `maxStdoutBytes`. -/
def runGitBinary (args : Array String) (stdinData : ByteArray)
    (cwd? : Option System.FilePath := none)
    (env : Array (String × Option String) := #[])
    (maxStdoutBytes : Nat := DEFAULT_MAX_PIPE_BYTES) : IO (Except GitError ByteArray) := do
  match validateArgsNoNul args with
  | .error e => return .error e
  | .ok () =>
    let res ← (do
      let child ← IO.Process.spawn {
        cmd := "git"
        args
        cwd := cwd?
        env
        stdin := .piped
        stdout := .piped
        stderr := .piped
      }
      let (stdin, child) ← child.takeStdin
      let stdoutTask ← IO.asTask (prio := .dedicated) (readHandleAll child.stdout maxStdoutBytes)
      let stderrTask ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
      -- Write & drop stdin handle (ignore EPIPE here so real git stderr/exitCode surfaces cleanly!)
      let writeRes ← (writeAndCloseStdin stdin stdinData).toBaseIO
      let stdoutRes ← match ← IO.wait stdoutTask with
        | .ok r => pure r
        | .error e => pure (.error (.ioError s!"reading git stdout: {e}"))
      let stderrStr ← match ← IO.wait stderrTask with
        | .ok s => pure s
        | .error _ => pure ""
      let exitCode ← child.wait
      pure (exitCode, stdoutRes, stderrStr, writeRes)).toBaseIO
    match res with
    | .error e => return .error (.ioError s!"running git binary pipe: {e}")
    | .ok (exitCode, stdoutRes, stderrStr, writeRes) =>
      if exitCode != 0 then
        let cmdLabel := "git " ++ " ".intercalate args.toList
        return .error (.gitCommandFailed cmdLabel exitCode stderrStr.trimAscii.toString)
      match writeRes with
      | .error e => return .error (.ioError s!"writing git stdin: {e}")
      | .ok () => return stdoutRes

private def resolvePathRelativeTo (base : System.FilePath) (raw : String) : System.FilePath :=
  let p := System.FilePath.mk raw
  if p.isAbsolute then p else base / p

/-! ## 6. Repository Initialization, Opening, & `fsck` -/

/-- Open an existing Git repository format-agnostically (SHA-256 or SHA-1, `reftable` or `files`). -/
def openRepo (path : System.FilePath) : IO (Except GitError GitRepo) := do
  let outRes ← runGitText
    #["-C", path.toString, "rev-parse",
      "--git-dir", "--git-common-dir", "--is-bare-repository",
      "--show-object-format", "--show-ref-format"]
  match outRes with
  | .error e => return .error e
  | .ok stdout =>
    let lines := (stdout.splitOn "\n").map (fun l => l.trimAscii.toString) |>.filter (!·.isEmpty)
    match lines with
    | [gitDirRaw, commonDirRaw, isBareRaw, objFmtRaw, refFmtRaw] =>
      let some objectFormat := GitObjectFormat.ofGitArg? objFmtRaw
        | return .error (.unsupportedObjectFormat objFmtRaw "expected `sha256` or `sha1`")
      let some refFormat := RefFormat.ofGitArg? refFmtRaw
        | return .error (.corruptRepository s!"unsupported ref format '{refFmtRaw}'")
      let gitDir := resolvePathRelativeTo path gitDirRaw
      let commonDir := resolvePathRelativeTo path commonDirRaw
      let worktreeDir? ←
        if isBareRaw == "true" then
          pure none
        else
          match ← runGitText #["-C", path.toString, "rev-parse", "--show-toplevel"] with
          | .ok top => pure (some (System.FilePath.mk top.trimAscii.toString))
          | .error _ => pure (some path)
      return .ok { gitDir, commonDir, worktreeDir?, objectFormat, refFormat }
    | _ =>
      return .error (.corruptRepository s!"unexpected `git rev-parse` output: {stdout}")

/-- Initialize a new Git repository (defaulting to `--object-format=sha256 --ref-format=reftable`)
    and write canonical `.gitattributes` when non-bare. Passes `--` before `path` (`P2-1`) and
    validates against embedded NUL bytes. -/
def initRepo (path : System.FilePath) (objectFormat : GitObjectFormat := .sha256)
    (refFormat : RefFormat := .reftable) (bare : Bool := false) :
    IO (Except GitError GitRepo) := do
  match validateNoNul "repo path" path.toString with
  | .error e => return .error e
  | .ok () =>
    match ← (IO.FS.createDirAll path).toBaseIO with
    | .error e => return .error (.ioError s!"creating repo dir {path}: {e}")
    | .ok () =>
      let mut args : Array String := #[
        "init", "--quiet",
        s!"--object-format={objectFormat.asGitArg}",
        s!"--ref-format={refFormat.asGitArg}"
      ]
      if bare then
        args := args.push "--bare"
      args := args.push "--"
      args := args.push path.toString
      match ← runGitText args with
      | .error e => return .error e
      | .ok _ =>
        if !bare then
          match ← ensureGitattributes path with
          | .error e => return .error e
          | .ok () => pure ()
        openRepo path

/-- Run `git fsck --full --strict` against `repo`, failing closed on any integrity error. -/
def fsck (repo : GitRepo) : IO (Except GitError Unit) := do
  match ← runGitText #["--git-dir", repo.commonDir.toString, "fsck", "--full", "--strict"] with
  | .ok _ => return .ok ()
  | .error e => return .error e

/-! ## 7. Binary-Safe ODB Plumbing (`hash-object`, `cat-file`, `mktree`, `ls-tree`, `commit-tree`) -/

private def checkOidFormat (repo : GitRepo) (oid : GitOid) : Except GitError Unit :=
  if oid.format != repo.objectFormat then
    .error (.unsupportedObjectFormat oid.format.asGitArg
      s!"repository uses '{repo.objectFormat.asGitArg}' object format")
  else
    .ok ()

/-- Write a raw binary blob into Git's ODB via `git hash-object -w --stdin` (100% binary-safe). -/
def hashObjectWrite (repo : GitRepo) (data : ByteArray) : IO (Except GitError GitOid) := do
  match ← runGitBinary
      #["--git-dir", repo.commonDir.toString, "hash-object", "-w", "--stdin"] data with
  | .error e => return .error e
  | .ok outBytes =>
    match String.fromUTF8? outBytes with
    | none => return .error (.corruptRepository "non-UTF-8 OID output from `git hash-object`")
    | some s => return GitOid.fromHexForFormat s.trimAscii.toString repo.objectFormat

/-- Read the Git object type string (`blob`, `tree`, `commit`, `tag`) via `cat-file -t`. -/
def catFileType (repo : GitRepo) (oid : GitOid) : IO (Except GitError String) := do
  match checkOidFormat repo oid with
  | .error e => return .error e
  | .ok () =>
    match ← runGitText #["--git-dir", repo.commonDir.toString, "cat-file", "-t", oid.toHex] with
    | .error e => return .error e
    | .ok s => return .ok s.trimAscii.toString

/-- Read the exact uncompressed object byte size via `cat-file -s` WITHOUT reading the body. -/
def catFileSize (repo : GitRepo) (oid : GitOid) : IO (Except GitError Nat) := do
  match checkOidFormat repo oid with
  | .error e => return .error e
  | .ok () =>
    match ← runGitText #["--git-dir", repo.commonDir.toString, "cat-file", "-s", oid.toHex] with
    | .error e => return .error e
    | .ok s =>
      match s.trimAscii.toString.toNat? with
      | some n => return .ok n
      | none => return .error (.corruptRepository s!"invalid size from `git cat-file -s`: '{s}'")

/-- Verify `oid` is a Git `blob` and return its exact uncompressed byte length without reading its body. -/
def blobSize (repo : GitRepo) (oid : GitOid) : IO (Except GitError Nat) := do
  match ← catFileType repo oid with
  | .error e => return .error e
  | .ok ty =>
    if ty != "blob" then
      return .error (.corruptRepository s!"expected blob for {oid.toHex}, found '{ty}'")
    catFileSize repo oid

private def findByteFrom (bs : ByteArray) (target : UInt8) (start : Nat) : Option Nat :=
  let rec go (i : Nat) : Option Nat :=
    if h : i < bs.size then
      if bs[i]'h == target then some i else go (i + 1)
    else
      none
  termination_by bs.size - i
  go start

/-- Read a single Git object `(type, rawBytes)` via `git cat-file --batch` (100% binary-safe),
    enforcing optional `maxBytes?` ceiling during pipe read AND header validation (`P2-3`). -/
def catFileBatchOne (repo : GitRepo) (oid : GitOid) (maxBytes? : Option Nat := none) :
    IO (Except GitError (String × ByteArray)) := do
  match checkOidFormat repo oid with
  | .error e => return .error e
  | .ok () =>
    let req := (oid.toHex ++ "\n").toUTF8
    let pipeCap := match maxBytes? with
      | some cap => cap + 512
      | none => DEFAULT_MAX_PIPE_BYTES
    match ← runGitBinary #["--git-dir", repo.commonDir.toString, "cat-file", "--batch"] req
        none #[] pipeCap with
    | .error e => return .error e
    | .ok raw =>
      let some nlIdx := findByteFrom raw 0x0A 0
        | return .error (.corruptRepository s!"malformed `cat-file --batch` header for {oid.toHex}")
      let hdrBytes := raw.extract 0 nlIdx
      let some hdrStr := String.fromUTF8? hdrBytes
        | return .error (.corruptRepository s!"non-UTF-8 `cat-file --batch` header for {oid.toHex}")
      let parts := hdrStr.splitOn " "
      match parts with
      | [_, "missing"] =>
        return .error (.corruptRepository s!"missing Git object {oid.toHex}")
      | [gotOid, objType, sizeStr] =>
        if gotOid != oid.toHex then
          return .error (.corruptRepository s!"`cat-file --batch` OID mismatch: expected {oid.toHex}, got {gotOid}")
        let some expectedSize := sizeStr.toNat?
          | return .error (.corruptRepository s!"invalid `cat-file --batch` size '{sizeStr}'")
        if let some cap := maxBytes? then
          if expectedSize > cap then
            return .error (.corruptRepository
              s!"Git object {oid.toHex} size {expectedSize} exceeds maxBytes cap {cap}")
        let bodyStart := nlIdx + 1
        let bodyEnd := bodyStart + expectedSize
        if bodyEnd + 1 != raw.size then
          return .error (.corruptRepository
            s!"`cat-file --batch` payload size mismatch: expected {expectedSize}, raw total {raw.size}")
        if raw[bodyEnd]! != 0x0A then
          return .error (.corruptRepository "missing trailing newline in `cat-file --batch` output")
        return .ok (objType, raw.extract bodyStart bodyEnd)
      | _ =>
        return .error (.corruptRepository s!"unrecognized `cat-file --batch` header: '{hdrStr}'")

/-- Read raw binary blob bytes from Git's ODB via `cat-file --batch` (NEVER UTF-8 roundtripped),
    with optional `maxBytes?` ceiling enforced fail-closed (`P2-3`). -/
def readBlob (repo : GitRepo) (oid : GitOid) (maxBytes? : Option Nat := none) :
    IO (Except GitError ByteArray) := do
  match ← catFileBatchOne repo oid maxBytes? with
  | .error e => return .error e
  | .ok (objType, bytes) =>
    if objType != "blob" then
      return .error (.corruptRepository s!"expected blob for {oid.toHex}, found '{objType}'")
    return .ok bytes

private def parseLsTreeZAux (raw : ByteArray) (fmt : GitObjectFormat) (pos : Nat)
    (acc : List TreeEntry) : Nat → Except GitError (List TreeEntry)
  | 0 => .error (.corruptRepository "ls-tree -z entry limit exceeded")
  | fuel + 1 =>
    if pos ≥ raw.size then
      .ok acc.reverse
    else
      match findByteFrom raw 0x00 pos with
      | none => .error (.corruptRepository "unterminated record in `git ls-tree -z`")
      | some nulIdx =>
        let recBytes := raw.extract pos nulIdx
        match findByteFrom recBytes 0x09 0 with
        | none => .error (.corruptRepository "missing tab separator in `git ls-tree -z`")
        | some tabIdx =>
          let metaBytes := recBytes.extract 0 tabIdx
          let nameBytes := recBytes.extract (tabIdx + 1) recBytes.size
          match String.fromUTF8? metaBytes, String.fromUTF8? nameBytes with
          | some metaStr, some nameStr =>
            match metaStr.splitOn " " with
            | [modeStr, _tyStr, oidHex] =>
              match TreeMode.ofModeString? modeStr, GitOid.fromHexForFormat oidHex fmt with
              | some mode, .ok oid =>
                parseLsTreeZAux raw fmt (nulIdx + 1) ({ mode, name := nameStr, oid } :: acc) fuel
              | none, _ =>
                .error (.corruptRepository s!"unknown Git tree mode '{modeStr}'")
              | _, .error e => .error e
            | _ => .error (.corruptRepository s!"malformed `ls-tree -z` metadata '{metaStr}'")
          | _, _ => .error (.corruptRepository "non-UTF-8 entry in `git ls-tree -z`")

/-- Read direct entries of a Git tree via `git ls-tree -z`. -/
def lsTree (repo : GitRepo) (treeOid : GitOid) : IO (Except GitError (List TreeEntry)) := do
  match checkOidFormat repo treeOid with
  | .error e => return .error e
  | .ok () =>
    match ← runGitBinary
        #["--git-dir", repo.commonDir.toString, "ls-tree", "-z", treeOid.toHex] ByteArray.empty with
    | .error e => return .error e
    | .ok raw => return parseLsTreeZAux raw repo.objectFormat 0 [] (raw.size + 1)

/-- Write a canonically sorted Git tree via `git mktree -z`, validating names and duplicate entries. -/
def mkTree (repo : GitRepo) (entries : List TreeEntry) : IO (Except GitError GitOid) := do
  let sorted := sortTreeEntries entries
  let mut seenNames : List String := []
  let mut chunks : Array ByteArray := Array.mkEmpty sorted.length
  for e in sorted do
    match validateTreeEntryName e.name, checkOidFormat repo e.oid with
    | .error err, _ => return .error err
    | _, .error err => return .error err
    | .ok (), .ok () =>
      if seenNames.contains e.name then
        return .error (.corruptRepository s!"duplicate tree entry name '{e.name}'")
      seenNames := e.name :: seenNames
      let line := s!"{e.mode.modeString} {e.mode.typeString} {e.oid.toHex}\t{e.name}"
      chunks := chunks.push (line.toUTF8.push 0x00)
  let payload := concatByteArrays chunks
  match ← runGitBinary #["--git-dir", repo.commonDir.toString, "mktree", "-z"] payload with
  | .error e => return .error e
  | .ok outBytes =>
    match String.fromUTF8? outBytes with
    | none => return .error (.corruptRepository "non-UTF-8 OID output from `git mktree`")
    | some s => return GitOid.fromHexForFormat s.trimAscii.toString repo.objectFormat

/-- Replace or insert an entry by exact filename in a `TreeEntry` list. -/
def upsertTreeEntry (entries : List TreeEntry) (entry : TreeEntry) : List TreeEntry :=
  let filtered := entries.filter (fun e => e.name != entry.name)
  sortTreeEntries (entry :: filtered)

/-- Look up a direct child by exact filename in a `TreeEntry` list. -/
def findTreeEntry (entries : List TreeEntry) (name : String) : Option TreeEntry :=
  entries.find? (fun e => e.name == name)

/-- Read a blob at a nested relative path `parts` under `rootTree` (binary-safe), enforcing
    optional `maxBytes?` pre-read size cap (`blobSize` + bounded `readBlob`, `P2-13`). -/
def readTreePathBlob (repo : GitRepo) (rootTree : GitOid) (parts : List String)
    (maxBytes? : Option Nat := none) :
    IO (Except GitError (Option (GitOid × ByteArray))) := do
  let rec walk (curTree : GitOid) : List String → IO (Except GitError (Option (GitOid × ByteArray)))
    | [] => return .ok none
    | [leaf] => do
      match ← lsTree repo curTree with
      | .error e => return .error e
      | .ok entries =>
        match findTreeEntry entries leaf with
        | none => return .ok none
        | some e =>
          if e.mode != .blob && e.mode != .blobExec then
            return .error (.corruptRepository s!"expected blob at '{leaf}'")
          if let some cap := maxBytes? then
            match ← blobSize repo e.oid with
            | .error err => return .error err
            | .ok sz =>
              if sz > cap then
                return .error (.corruptRepository
                  s!"blob at '{leaf}' ({sz} bytes) exceeds maxBytes cap ({cap})")
          match ← readBlob repo e.oid maxBytes? with
          | .error err => return .error err
          | .ok bs => return .ok (some (e.oid, bs))
    | dir :: rest => do
      match ← lsTree repo curTree with
      | .error e => return .error e
      | .ok entries =>
        match findTreeEntry entries dir with
        | none => return .ok none
        | some e =>
          if e.mode != .tree then
            return .error (.corruptRepository s!"expected subtree at '{dir}'")
          walk e.oid rest
  walk rootTree parts

/-- Write a single blob into a nested path (e.g. `["a", "b", "file.ixon"]`) on top of an
    optional existing root tree, returning `(newRootTreeOid, blobOid)`. -/
def putTreePathBlob (repo : GitRepo) (baseTree? : Option GitOid) (parts : List String)
    (data : ByteArray) : IO (Except GitError (GitOid × GitOid)) := do
  if parts.isEmpty then
    return .error (.invalidIdentifier "tree path" "" "path cannot be empty")
  for p in parts do
    match validateTreeEntryName p with
    | .error e => return .error e
    | .ok () => pure ()
  match ← hashObjectWrite repo data with
  | .error e => return .error e
  | .ok blobOid =>
    let rec updateLevel (curTree? : Option GitOid) : List String → IO (Except GitError GitOid)
      | [] => return .error (.invalidIdentifier "tree path" "" "empty path")
      | [leaf] => do
        let entries ← match curTree? with
          | none => pure []
          | some tid =>
            match ← lsTree repo tid with
            | .ok es => pure es
            | .error e => return .error e
        match findTreeEntry entries leaf with
        | some existing =>
          if existing.mode == .tree then
            return .error (.invalidIdentifier "tree path" leaf "blob collides with existing directory")
        | none => pure ()
        let updated := upsertTreeEntry entries { mode := .blob, name := leaf, oid := blobOid }
        mkTree repo updated
      | dir :: rest => do
        let entries ← match curTree? with
          | none => pure []
          | some tid =>
            match ← lsTree repo tid with
            | .ok es => pure es
            | .error e => return .error e
        let childTree? ← match findTreeEntry entries dir with
          | none => pure none
          | some existing =>
            if existing.mode != .tree then
              return .error (.invalidIdentifier "tree path" dir "directory collides with existing non-tree")
            pure (some existing.oid)
        match ← updateLevel childTree? rest with
        | .error e => return .error e
        | .ok newChildOid =>
          let updated := upsertTreeEntry entries { mode := .tree, name := dir, oid := newChildOid }
          mkTree repo updated
    match ← updateLevel baseTree? parts with
    | .error e => return .error e
    | .ok rootOid => return .ok (rootOid, blobOid)

/-- Create a Git commit object via `git commit-tree` with explicit deterministic actor metadata. -/
def commitTree (repo : GitRepo) (tree : GitOid) (parents : List GitOid) (message : String)
    (timestampSeconds : Nat := 0) : IO (Except GitError GitOid) := do
  match checkOidFormat repo tree with
  | .error e => return .error e
  | .ok () => pure ()
  for p in parents do
    match checkOidFormat repo p with
    | .error e => return .error e
    | .ok () => pure ()
  let mut args : Array String := #["--git-dir", repo.commonDir.toString, "commit-tree", tree.toHex]
  for p in parents do
    args := args.push "-p"
    args := args.push p.toHex
  let tsStr := s!"@{timestampSeconds} +0000"
  let env : Array (String × Option String) := #[
    ("GIT_AUTHOR_NAME", some "ixde"),
    ("GIT_AUTHOR_EMAIL", some "ixde@local"),
    ("GIT_AUTHOR_DATE", some tsStr),
    ("GIT_COMMITTER_NAME", some "ixde"),
    ("GIT_COMMITTER_EMAIL", some "ixde@local"),
    ("GIT_COMMITTER_DATE", some tsStr)
  ]
  match ← runGitBinary args message.toUTF8 none env with
  | .error e => return .error e
  | .ok outBytes =>
    match String.fromUTF8? outBytes with
    | none => return .error (.corruptRepository "non-UTF-8 OID output from `git commit-tree`")
    | some s => return GitOid.fromHexForFormat s.trimAscii.toString repo.objectFormat

private def parseCommitTimestamp (committerLine : String) : Int :=
  let toks := (committerLine.splitOn " ").filter (!·.isEmpty)
  match toks.reverse with
  | _tz :: tsStr :: _ =>
    match tsStr.toInt? with
    | some z => z
    | none => 0
  | _ => 0

/-- Read and decode a Git commit from the ODB via `cat-file --batch`. -/
def readCommit (repo : GitRepo) (oid : GitOid) : IO (Except GitError CommitInfo) := do
  match ← catFileBatchOne repo oid with
  | .error e => return .error e
  | .ok (objType, bytes) =>
    if objType != "commit" then
      return .error (.corruptRepository s!"expected commit for {oid.toHex}, found '{objType}'")
    let some txt := String.fromUTF8? bytes
      | return .error (.corruptRepository s!"non-UTF-8 commit object {oid.toHex}")
    let (headerPart, msgPart) := match txt.splitOn "\n\n" with
      | h :: rest => (h, "\n\n".intercalate rest)
      | [] => (txt, "")
    let mut tree? : Option GitOid := none
    let mut parents : List GitOid := []
    let mut commitTime : Int := 0
    for line in headerPart.splitOn "\n" do
      if line.startsWith "tree " then
        if tree?.isSome then
          return .error (.corruptRepository s!"commit {oid.toHex} has duplicate `tree` header")
        let hex := (line.toSlice.drop 5).toString.trimAscii.toString
        match GitOid.fromHexForFormat hex repo.objectFormat with
        | .ok t => tree? := some t
        | .error e => return .error e
      else if line.startsWith "parent " then
        let hex := (line.toSlice.drop 7).toString.trimAscii.toString
        match GitOid.fromHexForFormat hex repo.objectFormat with
        | .ok p => parents := parents ++ [p]
        | .error e => return .error e
      else if line.startsWith "committer " then
        commitTime := parseCommitTimestamp line
    match tree? with
    | none => return .error (.corruptRepository s!"commit {oid.toHex} missing `tree` header")
    | some tree =>
      return .ok { oid, tree, parents, message := msgPart, commitTimeSeconds := commitTime }

/-! ## 8. Ref Plumbing (`for-each-ref`, `rev-parse`, Atomic CAS `update-ref --stdin`) -/

/-- List refs matching `prefix` sorted lexically via `git for-each-ref`, failing closed on
    malformed lines (`P2-3`) and optionally rejecting symbolic refs (`P2-2`). -/
def listRefsChecked (repo : GitRepo) (prefix_ : String := "refs/")
    (rejectSymrefs : Bool := false) : IO (Except GitError (List (String × GitOid))) := do
  match validateNoNul "ref prefix" prefix_ with
  | .error e => return .error e
  | .ok () =>
    if prefix_.startsWith "-" then
      return .error (.invalidRefName prefix_ "ref prefix cannot start with `-`")
    let mut args : Array String := #[
      "--git-dir", repo.commonDir.toString,
      "for-each-ref",
      "--format=%(refname)%09%(objectname)%09%(symref)"
    ]
    let trimmed :=
      if prefix_.endsWith "/" then (prefix_.toSlice.dropEnd 1).toString else prefix_
    if !trimmed.isEmpty then
      args := args.push trimmed
    match ← runGitText args with
    | .error e => return .error e
    | .ok stdout =>
      let mut out : List (String × GitOid) := []
      for line in stdout.splitOn "\n" do
        if !line.isEmpty then
          match line.splitOn "\t" with
          | [refName, hex, symref] =>
            if refName.startsWith prefix_ then
              if !symref.isEmpty then
                if rejectSymrefs then
                  return .error (.invalidRefName refName
                    s!"symbolic ref forbidden (points to '{symref}')")
                else
                  pure ()
              else
                match GitOid.fromHexForFormat hex repo.objectFormat with
                | .ok oid => out := out ++ [(refName, oid)]
                | .error e => return .error e
          | _ =>
            return .error (.corruptRepository s!"malformed `git for-each-ref` line: '{line}'")
      return .ok out

/-- List all direct (non-symbolic) refs matching `prefix` sorted lexically via `git for-each-ref`. -/
def listRefs (repo : GitRepo) (prefix_ : String := "refs/") :
    IO (Except GitError (List (String × GitOid))) :=
  listRefsChecked repo prefix_ false

/-- Read the exact direct OID target of `refName`, or `none` if absent.
    Fails closed if `refName` is a symbolic ref (`P2-2`)! -/
def readRef (repo : GitRepo) (refName : String) : IO (Except GitError (Option GitOid)) := do
  match validateRefName refName with
  | .error e => return .error e
  | .ok () =>
    match ← listRefsChecked repo refName true with
    | .error e => return .error e
    | .ok pairs =>
      match pairs.find? (fun p => p.1 == refName) with
      | some (_, oid) => return .ok (some oid)
      | none => return .ok none

/-- Resolve an arbitrary Git revision string via `git rev-parse --verify --quiet --end-of-options` (`P2-3`). -/
def revParse (repo : GitRepo) (rev : String) : IO (Except GitError (Option GitOid)) := do
  match validateNoNul "rev" rev with
  | .error e => return .error e
  | .ok () =>
    if rev.startsWith "-" then
      return .error (.invalidIdentifier "rev" rev "revision cannot start with `-`")
    match ← (IO.Process.output {
      cmd := "git"
      args := #["--git-dir", repo.commonDir.toString, "rev-parse", "--verify", "--quiet", "--end-of-options", rev]
    }).toBaseIO with
    | .error e => return .error (.ioError s!"running `git rev-parse`: {e}")
    | .ok out =>
      if out.exitCode != 0 then
        return .ok none
      let hex := out.stdout.trimAscii.toString
      match GitOid.fromHexForFormat hex repo.objectFormat with
      | .ok oid => return .ok (some oid)
      | .error e => return .error e

/-- Atomically compare-and-swap a batch of refs via `git update-ref --no-deref --stdin` (`P2-2`)
    (`start` / `update` / `delete` / `verify` / `prepare` / `commit`), refusing symbolic-ref
    dereferencing and detecting stale `oldoid` mismatches fail-closed with `GitError.refConflict`. -/
def casBatch (repo : GitRepo) (updates : List RefUpdate) : IO (Except GitError Unit) := do
  if updates.isEmpty then
    return .ok ()
  let mut seen : List String := []
  for upd in updates do
    match validateRefName upd.refName with
    | .error e => return .error e
    | .ok () => pure ()
    if let some old := upd.expectedOld then
      match checkOidFormat repo old with
      | .error e => return .error e
      | .ok () => pure ()
    if let some newOid := upd.newOid then
      match checkOidFormat repo newOid with
      | .error e => return .error e
      | .ok () => pure ()
    if seen.contains upd.refName then
      return .error (.invalidRefName upd.refName "duplicate ref in atomic CAS batch")
    seen := upd.refName :: seen

  let zeroHex := (GitOid.zero repo.objectFormat).toHex
  let mut script := "start\n"
  for upd in updates do
    let oldHex := match upd.expectedOld with
      | some o => o.toHex
      | none => zeroHex
    match upd.newOid with
    | some newOid =>
      script := script ++ s!"update {upd.refName} {newOid.toHex} {oldHex}\n"
    | none =>
      if upd.expectedOld.isSome then
        script := script ++ s!"delete {upd.refName} {oldHex}\n"
      else
        script := script ++ s!"verify {upd.refName} {oldHex}\n"
  script := script ++ "prepare\ncommit\n"

  let args : Array String := #[
    "--git-dir", repo.commonDir.toString,
    "-c", "core.filesRefLockTimeout=5000",
    "update-ref", "--no-deref", "--stdin"
  ]
  match ← runGitBinary args script.toUTF8 with
  | .ok _ => return .ok ()
  | .error cmdErr =>
    -- Diagnose exact CAS conflict fail-closed by inspecting current ref targets.
    for upd in updates do
      match ← readRef repo upd.refName with
      | .error e => return .error e
      | .ok actual =>
        if actual != upd.expectedOld then
          return .error (.refConflict upd.refName upd.expectedOld actual)
    return .error cmdErr

/-- Atomically compare-and-swap a single ref (`expectedOld -> newOid`). -/
def casRef (repo : GitRepo) (refName : String) (expectedOld : Option GitOid) (newOid : GitOid) :
    IO (Except GitError Unit) :=
  casBatch repo [RefUpdate.update refName expectedOld newOid]

end IxDE.Git
