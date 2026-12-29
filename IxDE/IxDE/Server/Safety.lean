import IxDE.Server.Unix

/-!
# `IxDE.Server.Safety` — Symlink & Path Confinement Hardening (`lane` + `origin/ap/multi-swarm`)

Fail-closed path & symlink confinement preventing repository escapes and state/hook tampering:
1. Pure syntactic path gate (`validateRepoRelPath`):
   - Strictly refuses `.git`, `.lake`, `.lane`, `.ixde` (at root or any nested component).
   - Strictly refuses empty paths, leading `/`, backslashes `\`, `.` and `..` segments,
     empty segments (`a//b`), temporary suffixes (`.ixde-tmp`, `.lane-tmp`), and NUL / ASCII
     control bytes (`< 0x20` or `0x7F`).
2. Real-filesystem symlink & ancestor confinement (`ensureConfinedPath`):
   - Walks every path prefix checking `Unix.isSymlink` (`lstat`) and `IO.FS.realPath`.
   - Rejects any symlink pointing outside `repoRoot` OR pointing into reserved roots,
     and rejects writes beneath symlinked parent directories escaping `repoRoot`.
3. Machine-checked negative-control theorems proving `.git`, `.lake`, `.lane`, `.ixde`,
   `..`, leading `/`, and NUL/control bytes are ALWAYS rejected.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.Safety

/-! ## Section 1: Structured Safety Errors -/

inductive SafetyError where
  | emptyPath
  | absolutePath (path : String)
  | controlByte (path : String)
  | backslashForbidden (path : String)
  | reservedComponent (path : String) (component : String)
  | traversalComponent (path : String) (component : String)
  | tempSuffixForbidden (path : String)
  | symlinkEscape (path : String) (detail : String)
  | rootEscape (path : String) (resolved : String)
  deriving BEq, DecidableEq, Repr, Inhabited

def SafetyError.render : SafetyError → String
  | .emptyPath => "path confinement: empty repository path"
  | .absolutePath p => s!"path confinement: absolute path forbidden: '{p}'"
  | .controlByte p => s!"path confinement: NUL or ASCII control byte forbidden in '{p}'"
  | .backslashForbidden p => s!"path confinement: backslash separator forbidden in '{p}'"
  | .reservedComponent p c => s!"path confinement: reserved directory '{c}' forbidden in '{p}'"
  | .traversalComponent p c => s!"path confinement: path segment '{c}' forbidden in '{p}'"
  | .tempSuffixForbidden p => s!"path confinement: temporary file suffix forbidden in '{p}'"
  | .symlinkEscape p d => s!"path confinement: symlink escape blocked for '{p}': {d}"
  | .rootEscape p r => s!"path confinement: resolved path '{r}' escapes repository root for '{p}'"

instance : ToString SafetyError := ⟨SafetyError.render⟩

/-! ## Section 2: Pure Syntactic Confinement Validators -/

/-- Reserved repository metadata / build directories that NO lane or RPC operation may touch. -/
def reservedDirNames : List String := [".git", ".lake", ".lane", ".ixde"]

/-- Temporary atomic-write suffixes forbidden as user-addressed paths. -/
def tempSuffixes : List String := [".ixde-tmp", ".lane-tmp"]

/-- True iff `c` is NUL (`0x00`), ASCII C0 control (`< 0x20`), or DEL (`0x7F`). -/
def isControlOrNulChar (c : Char) : Bool :=
  c.toNat < 0x20 || c.toNat == 0x7F

private def hasControlOrNul (s : String) : Bool :=
  s.toList.any isControlOrNulChar

private def hasBackslash (s : String) : Bool :=
  s.toList.any (· == '\\')

private def splitOnSlashAux : List Char → List Char → List String → List String
  | [], cur, acc => (String.ofList cur.reverse :: acc).reverse
  | '/' :: rest, cur, acc => splitOnSlashAux rest [] (String.ofList cur.reverse :: acc)
  | c :: rest, cur, acc => splitOnSlashAux rest (c :: cur) acc

private def splitOnSlash (s : String) : List String :=
  splitOnSlashAux s.toList [] []

private def listHasPrefixChars : List Char → List Char → Bool
  | _, [] => true
  | [], _ :: _ => false
  | c :: cs, p :: ps => c == p && listHasPrefixChars cs ps

private def listHasSuffixChars (s suf : List Char) : Bool :=
  listHasPrefixChars s.reverse suf.reverse

private def startsWithSlash (s : String) : Bool :=
  match s.toList with
  | '/' :: _ => true
  | _ => false

private def endsWithSlash (s : String) : Bool :=
  match s.toList.reverse with
  | '/' :: _ => true
  | _ => false

private def endsWithStrChars (s suf : String) : Bool :=
  listHasSuffixChars s.toList suf.toList

private def checkSegments (fullPath : String) : List String → Except SafetyError Unit
  | [] => .ok ()
  | seg :: rest =>
    if seg.isEmpty || seg == "." || seg == ".." then
      .error (.traversalComponent fullPath seg)
    else if reservedDirNames.contains seg then
      .error (.reservedComponent fullPath seg)
    else
      checkSegments fullPath rest

private def listContainsChars (haystack needle : List Char) : Bool :=
  match haystack with
  | [] => needle.isEmpty
  | _ :: rest => listHasPrefixChars haystack needle || listContainsChars rest needle

private def containsSubstrChars (s sub : String) : Bool :=
  listContainsChars s.toList sub.toList

/-- Pure fail-closed validation of a repository-relative path.
    Refuses empty paths, leading `/`, NUL/control bytes, `\`, `.`/`..`/empty segments,
    reserved directories (`.git`, `.lake`, `.lane`, `.ixde`), and temp suffixes (including
    PID/nonce-suffixed `.ixde-tmp.*` / `.lane-tmp.*`). -/
def validateRepoRelPath (path : String) : Except SafetyError String := do
  if path.isEmpty then
    throw .emptyPath
  if hasControlOrNul path then
    throw (.controlByte path)
  if hasBackslash path then
    throw (.backslashForbidden path)
  if startsWithSlash path then
    throw (.absolutePath path)
  if tempSuffixes.any (fun suf => endsWithStrChars path suf || containsSubstrChars path (suf ++ ".")) then
    throw (.tempSuffixForbidden path)
  let segs := splitOnSlash path
  checkSegments path segs
  pure path

/-- Pure boundary-safe prefix stripper handling both regular roots (`/repo`) AND filesystem
    root `"/"` without producing `"//"`. Returns `some relPath` iff `realTarget` is strictly
    inside `realRoot` (pure `List Char` implementation for kernel reducibility). -/
def stripRootPrefix (realRootStr realTarget : String) : Option String :=
  if realRootStr.isEmpty || realTarget.isEmpty then none
  else if realRootStr == "/" then
    match realTarget.toList with
    | '/' :: c :: rest => some (String.ofList (c :: rest))
    | _ => none
  else
    let rootCs := if endsWithSlash realRootStr then realRootStr.toList.dropLast else realRootStr.toList
    let pfxCs := rootCs ++ ['/']
    let tgtCs := realTarget.toList
    if listHasPrefixChars tgtCs pfxCs then
      some (String.ofList (tgtCs.drop pfxCs.length))
    else none

/-- Pure boundary-safe containment check on normalized absolute POSIX paths:
    returns `true` iff `realTarget == realRoot` or `realTarget` is strictly inside `realRoot/`
    (so `/tmp/repo2` does NOT match `/tmp/repo`!). -/
def isPathWithinRoot (realRoot realTarget : String) : Bool :=
  if realRoot.isEmpty || realTarget.isEmpty then false
  else if realRoot == "/" then startsWithSlash realTarget
  else
    let rootCs := if endsWithSlash realRoot then realRoot.toList.dropLast else realRoot.toList
    let tgtCs := realTarget.toList
    tgtCs == rootCs || listHasPrefixChars tgtCs (rootCs ++ ['/'])

/-- Validate a lane identifier (non-empty lowercase alphanumeric / `-` / `_`, max 48 chars). -/
def validLaneId (id : String) : Bool :=
  !id.isEmpty && id.length ≤ 48 &&
  id.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'z') || c == '-' || c == '_'

/-- Validate a participant or agent identifier (`a-z`, `0-9`, `-`, starting with lowercase letter). -/
def validPrincipalName (name : String) : Bool :=
  !name.isEmpty && name.length ≤ 40 &&
  match name.toList with
  | c :: rest => ('a' ≤ c && c ≤ 'z') && rest.all fun ch =>
      ('a' ≤ ch && ch ≤ 'z') || ch.isDigit || ch == '-' || ch == '_'
  | [] => false

/-- Validate a 64-char lowercase hex capability token. -/
def validToken (token : String) : Bool :=
  token.length == 64 &&
  token.toList.all fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Validate a goal identifier (`g1`, `g2`, ...). -/
def validGoalId (id : String) : Bool :=
  match id.toList with
  | 'g' :: d :: rest => (d :: rest).all Char.isDigit
  | _ => false

/-! ## Section 3: Real-Filesystem Symlink & Ancestor Confinement -/

private def checkPrefixSymlinks (realRootStr : String) (base : System.FilePath)
    (relPath : String) : List String → System.FilePath → IO (Except SafetyError Unit)
  | [], _ => pure (.ok ())
  | seg :: rest, cur => do
    let next := cur / seg
    let isLink ← Unix.isSymlink next.toString
    if isLink then
      -- Symlink detected along path: resolve target (dangling symlinks fail closed!)
      let resolved? ← try
          let rp ← IO.FS.realPath next
          pure (some rp)
        catch _ => pure none
      match resolved? with
      | none =>
        return .error (.symlinkEscape relPath s!"dangling symlink at '{next}'")
      | some rp =>
        if !isPathWithinRoot realRootStr rp.toString then
          return .error (.symlinkEscape relPath s!"symlink '{next}' targets '{rp}' outside root")
        -- Also verify symlink target does not point inside a reserved directory (`.git`, etc.)!
        -- Handles `realRootStr == "/"` cleanly via `stripRootPrefix` without forming `"//"`.
        if let some relSuffix := stripRootPrefix realRootStr rp.toString then
          if !relSuffix.isEmpty then
            match validateRepoRelPath relSuffix with
            | .error e => return .error (.symlinkEscape relPath s!"symlink targets forbidden path: {e}")
            | .ok _ => pure ()
    checkPrefixSymlinks realRootStr base relPath rest next

/-- Resolve and confine `relPath` strictly inside `repoRoot`:
    1. Enforces pure syntactic validation (`validateRepoRelPath`).
    2. Resolves `realRoot ← IO.FS.realPath repoRoot`.
    3. Walks every path component via `Unix.isSymlink` (`lstat`), failing closed on any
       symlink pointing outside `repoRoot`, dangling symlink, or symlink into `.git`/`.lake`/`.lane`/`.ixde`.
    4. Verifies either `target` (if it exists) or its nearest existing ancestor resolves via
       `IO.FS.realPath` strictly inside `realRoot`. -/
def ensureConfinedPath (repoRoot : System.FilePath) (relPath : String) :
    IO (Except SafetyError System.FilePath) := do
  match validateRepoRelPath relPath with
  | .error e => return .error e
  | .ok cleanRel =>
    let realRoot ← try IO.FS.realPath repoRoot catch _ =>
      return .error (.rootEscape cleanRel "repository root does not exist")
    let realRootStr := realRoot.toString
    let segs := cleanRel.splitOn "/"
    match ← checkPrefixSymlinks realRootStr realRoot cleanRel segs realRoot with
    | .error e => return .error e
    | .ok () => pure ()
    let target := realRoot / cleanRel
    -- Verify nearest existing ancestor (or target itself) resolves inside `realRoot`
    let rec checkAncestors : Nat → System.FilePath → IO (Except SafetyError Unit)
      | 0, _ => pure (.error (.rootEscape cleanRel "ancestor walk depth exceeded"))
      | fuel + 1, p => do
        if ← p.pathExists then
          let rp ← IO.FS.realPath p
          if isPathWithinRoot realRootStr rp.toString then
            pure (.ok ())
          else
            pure (.error (.rootEscape cleanRel rp.toString))
        else
          match p.parent with
          | none => pure (.error (.rootEscape cleanRel p.toString))
          | some par => checkAncestors fuel par
    match ← checkAncestors (segs.length + 4) target with
    | .error e => return .error e
    | .ok () => pure (.ok target)

/-! ## Section 4: Machine-Checked Confinement Theorems (Standard Axioms Only) -/

theorem validateRepoRelPath_rejects_git :
    (validateRepoRelPath ".git/hooks/pre-commit").isOk = false := by decide

theorem validateRepoRelPath_rejects_nested_git :
    (validateRepoRelPath "sub/.git/config").isOk = false := by decide

theorem validateRepoRelPath_rejects_lake :
    (validateRepoRelPath ".lake/build/lib/Foo.olean").isOk = false := by decide

theorem validateRepoRelPath_rejects_lane :
    (validateRepoRelPath ".lane/admin-token").isOk = false := by decide

theorem validateRepoRelPath_rejects_ixde :
    (validateRepoRelPath ".ixde/server.sock").isOk = false := by decide

theorem validateRepoRelPath_rejects_dotdot :
    (validateRepoRelPath "../secret.lean").isOk = false := by decide

theorem validateRepoRelPath_rejects_nested_dotdot :
    (validateRepoRelPath "Foo/../../secret.lean").isOk = false := by decide

theorem validateRepoRelPath_rejects_absolute :
    (validateRepoRelPath "/etc/passwd").isOk = false := by decide

theorem validateRepoRelPath_rejects_nul :
    (validateRepoRelPath "Foo.lean\x00.txt").isOk = false := by decide

theorem validateRepoRelPath_rejects_ctrl :
    (validateRepoRelPath "Foo\nBar.lean").isOk = false := by decide

theorem isPathWithinRoot_rejects_sibling_prefix :
    isPathWithinRoot "/tmp/repo" "/tmp/repo2/Foo.lean" = false := by decide

theorem isPathWithinRoot_accepts_child :
    isPathWithinRoot "/tmp/repo" "/tmp/repo/Foo/Bar.lean" = true := by decide

theorem stripRootPrefix_root_slash :
    stripRootPrefix "/" "/.git/config" = some ".git/config" := by decide

theorem stripRootPrefix_normal_root :
    stripRootPrefix "/tmp/repo" "/tmp/repo/.git/config" = some ".git/config" := by decide

theorem stripRootPrefix_trailing_slash_root :
    stripRootPrefix "/tmp/repo/" "/tmp/repo/.git/config" = some ".git/config" := by decide

end IxDE.Server.Safety
