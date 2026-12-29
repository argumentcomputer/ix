import IxDE.Git.Plumbing
import IxDE.Git.B2M16Stream
import IxDE.Git.ObjectStore
import IxDE.Git.OrphanRefs

/-!
# `IxDE.Git.Cli` — Pure Lean `ixde-git` Executable Entrypoint (ZERO JSON)

Supports:
- `ixde-git init <path> [--object-format=sha256|sha1] [--ref-format=reftable|files] [--bare]`
- `ixde-git object put <repo> <file> [--store=<dir>] [--inline-proofs=anchored|all|none] [--class=<cls>] [--kind=<kind>]`
- `ixde-git object get <repo> <128-hex-addr> <out-file> [--store=<dir>]`
- `ixde-git ref read <repo> <ref-name>`
- `ixde-git ref cas <repo> <ref-name> <new-oid> [--old=<old-oid|none>]`
- `ixde-git fsck <repo>`

Hardening (`P2-6`):
- Strict single-pass option parser (`parseCliArgs`) handling `--` end-of-options cleanly
  (never dropping the argument after `--`), failing closed on unknown `--flags` or `-x`
  short flags, failing closed on duplicate flags, and failing closed on missing flag values.
- Atomic `O_NOFOLLOW` + `O_CREAT|O_EXCL` + `fsync` output write in `object get`.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Git.Cli

open IxDE.AgentM.Wire
open IxDE.Wiki.Wire
open IxDE.Git

/-- Parsed CLI arguments produced by `parseCliArgs` (`P2-6`). -/
structure ParsedCliArgs where
  positionals : List String := []
  valueFlags  : List (String × String) := []
  boolFlags   : List String := []
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ParsedCliArgs

def getValue? (p : ParsedCliArgs) (flag : String) : Option String :=
  (p.valueFlags.find? (fun kv => kv.1 == flag)).map Prod.snd

def hasFlag (p : ParsedCliArgs) (flag : String) : Bool :=
  p.boolFlags.contains flag

end ParsedCliArgs

def startsWithDashDash (s : String) : Bool :=
  match s.toList with
  | '-' :: '-' :: _ => true
  | _ => false

def startsWithShortFlag (s : String) : Bool :=
  match s.toList with
  | '-' :: _ :: _ => true
  | _ => false

def splitEqCharsAux : List Char → List Char → Option (String × String)
  | [], _ => none
  | '=' :: rest, acc => some (String.ofList acc.reverse, String.ofList rest)
  | c :: rest, acc => splitEqCharsAux rest (c :: acc)

def splitFlagEq? (arg : String) : Option (String × String) :=
  splitEqCharsAux arg.toList []

def parseCliArgsAux (allowedValueFlags allowedBoolFlags : List String)
    (afterSep : Bool) (acc : ParsedCliArgs) : List String → Except String ParsedCliArgs
  | [] => .ok acc
  | arg :: rest =>
    if afterSep then
      parseCliArgsAux allowedValueFlags allowedBoolFlags true
        { acc with positionals := acc.positionals ++ [arg] } rest
    else if arg == "--" then
      parseCliArgsAux allowedValueFlags allowedBoolFlags true acc rest
    else if allowedBoolFlags.contains arg then
      if acc.boolFlags.contains arg then
        .error s!"duplicate flag '{arg}'"
      else
        parseCliArgsAux allowedValueFlags allowedBoolFlags false
          { acc with boolFlags := acc.boolFlags ++ [arg] } rest
    else if startsWithDashDash arg then
      match splitFlagEq? arg with
      | some (flag, val) =>
        if !allowedValueFlags.contains flag then
          .error s!"unknown flag '{flag}'"
        else if (acc.valueFlags.find? (fun kv => kv.1 == flag)).isSome then
          .error s!"duplicate flag '{flag}'"
        else
          parseCliArgsAux allowedValueFlags allowedBoolFlags false
            { acc with valueFlags := acc.valueFlags ++ [(flag, val)] } rest
      | none =>
        if !allowedValueFlags.contains arg then
          .error s!"unknown flag '{arg}'"
        else if (acc.valueFlags.find? (fun kv => kv.1 == arg)).isSome then
          .error s!"duplicate flag '{arg}'"
        else
          match rest with
          | [] => .error s!"flag '{arg}' requires a value"
          | val :: tail =>
            parseCliArgsAux allowedValueFlags allowedBoolFlags false
              { acc with valueFlags := acc.valueFlags ++ [(arg, val)] } tail
    else if startsWithShortFlag arg then
      .error s!"unknown flag '{arg}' (use `--` before positional arguments starting with `-`)"
    else
      parseCliArgsAux allowedValueFlags allowedBoolFlags false
        { acc with positionals := acc.positionals ++ [arg] } rest

/-- Strict fail-closed CLI argument parser (`P2-6`):
    handles `--` end-of-options properly, rejects unknown `--flags` / `-x` short flags,
    rejects duplicate flags, and rejects missing flag values. -/
def parseCliArgs (allowedValueFlags allowedBoolFlags : List String) (args : List String) :
    Except String ParsedCliArgs :=
  parseCliArgsAux allowedValueFlags allowedBoolFlags false {} args

private def parseInlinePolicy (parsed : ParsedCliArgs) : Except String InlineProofsPolicy :=
  match parsed.getValue? "--inline-proofs" with
  | none => .ok .anchored
  | some s =>
    match InlineProofsPolicy.ofStr? s with
    | some p => .ok p
    | none => .error s!"invalid --inline-proofs policy '{s}' (expected anchored, all, or none)"

private def usageText : String :=
  String.intercalate "\n" [
    "ixde-git (IxDE 0.7 pure-Lean Git bridge, ZERO JSON)",
    "Usage:",
    "  ixde-git init <path> [--object-format=sha256|sha1] [--ref-format=reftable|files] [--bare]",
    "  ixde-git object put <repo> <file> [--store=<dir>] [--inline-proofs=anchored|all|none] [--class=<cls>] [--kind=<kind>]",
    "  ixde-git object get <repo> <128-hex-addr> <out-file> [--store=<dir>]",
    "  ixde-git ref read <repo> <ref-name>",
    "  ixde-git ref cas <repo> <ref-name> <new-oid> [--old=<old-oid|none>]",
    "  ixde-git fsck <repo>"
  ]

private def runInit (args : List String) : IO UInt32 := do
  let parsed ← match parseCliArgs ["--object-format", "--ref-format"] ["--bare"] args with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"ixde-git init: {e}"
      return 2
  let [pathStr] := parsed.positionals
    | IO.eprintln "ixde-git init: expected exactly 1 positional <path>"
      return 2
  let objFmt ← match parsed.getValue? "--object-format" with
    | none => pure GitObjectFormat.sha256
    | some s =>
      match GitObjectFormat.ofGitArg? s with
      | some f => pure f
      | none =>
        IO.eprintln s!"ixde-git init: unsupported --object-format '{s}'"
        return 2
  let refFmt ← match parsed.getValue? "--ref-format" with
    | none => pure RefFormat.reftable
    | some s =>
      match RefFormat.ofGitArg? s with
      | some f => pure f
      | none =>
        IO.eprintln s!"ixde-git init: unsupported --ref-format '{s}'"
        return 2
  let bare := parsed.hasFlag "--bare"
  match ← initRepo (System.FilePath.mk pathStr) objFmt refFmt bare with
  | .error e =>
    IO.eprintln s!"ixde-git init: {e}"
    return 1
  | .ok repo =>
    IO.println s!"status=ok"
    IO.println s!"common_dir={repo.commonDir}"
    IO.println s!"object_format={repo.objectFormat.asGitArg}"
    IO.println s!"ref_format={repo.refFormat.asGitArg}"
    return 0

private def runObjectPut (args : List String) : IO UInt32 := do
  let parsed ← match parseCliArgs ["--store", "--inline-proofs", "--class", "--kind"] [] args with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"ixde-git object put: {e}"
      return 2
  let [repoStr, fileStr] := parsed.positionals
    | IO.eprintln "ixde-git object put: expected <repo> <file>"
      return 2
  let policy ← match parseInlinePolicy parsed with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"ixde-git object put: {e}"
      return 2
  let cls ← match parsed.getValue? "--class" with
    | none => pure ObjectClass.metadata
    | some s =>
      match ObjectClass.ofStr? s with
      | some c => pure c
      | none =>
        IO.eprintln s!"ixde-git object put: unknown --class '{s}'"
        return 2
  let kind ← match parsed.getValue? "--kind" with
    | none => pure ObjectKind.raw
    | some s =>
      match ObjectKind.ofStr? s with
      | some k => pure k
      | none =>
        IO.eprintln s!"ixde-git object put: unknown --kind '{s}'"
        return 2
  let repo ← match ← openRepo (System.FilePath.mk repoStr) with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"ixde-git object put: {e}"
      return 1
  let bytes ← match ← (IO.FS.readBinFile (System.FilePath.mk fileStr)).toBaseIO with
    | .ok bs => pure bs
    | .error e =>
      IO.eprintln s!"ixde-git object put: reading {fileStr}: {e}"
      return 1
  let outRes ← match parsed.getValue? "--store" with
    | some storeDir =>
      objectPutWithStore repo bytes kind cls { storeDir := System.FilePath.mk storeDir } policy
    | none =>
      objectPut repo bytes kind cls policy
  match outRes with
  | .error e =>
    IO.eprintln s!"ixde-git object put: {e}"
    return 1
  | .ok (.inline addr blobOid) =>
    IO.println "status=ok"
    IO.println "placement=inline"
    IO.println s!"policy={policy.asStr}"
    IO.println s!"address={hex128OfAddr addr}"
    IO.println s!"blob_oid={blobOid.toHex}"
    return 0
  | .ok (.pointer addr ptrOid rec_ _) =>
    IO.println "status=ok"
    IO.println "placement=pointer"
    IO.println s!"policy={policy.asStr}"
    IO.println s!"address={hex128OfAddr addr}"
    IO.println s!"pointer_blob_oid={ptrOid.toHex}"
    IO.println s!"outboard_addr={hex128OfAddr rec_.outboardAddr}"
    IO.println s!"byte_len={rec_.byteLen}"
    return 0

private def runObjectGet (args : List String) : IO UInt32 := do
  let parsed ← match parseCliArgs ["--store"] [] args with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"ixde-git object get: {e}"
      return 2
  let [repoStr, addrHex, outFileStr] := parsed.positionals
    | IO.eprintln "ixde-git object get: expected <repo> <128-hex-addr> <out-file>"
      return 2
  let some addr := decodeHex128? addrHex
    | IO.eprintln s!"ixde-git object get: invalid 128-hex B2M16 address '{addrHex}'"
      return 2
  let repo ← match ← openRepo (System.FilePath.mk repoStr) with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"ixde-git object get: {e}"
      return 1
  let hydrator? := (parsed.getValue? "--store").map fun dir =>
    ({ storeDir := System.FilePath.mk dir } : LocalV10Hydrator).toHydrator
  match ← objectGetVerified repo addr hydrator? with
  | .error e =>
    IO.eprintln s!"ixde-git object get: {e}"
    return 1
  | .ok bytes =>
    -- P2-6: Write output atomically with O_CREAT|O_EXCL|O_NOFOLLOW + fsync (refuses symlinks!)
    match ← atomicPublishFileNoFollow (System.FilePath.mk outFileStr) bytes with
    | .error e =>
      IO.eprintln s!"ixde-git object get: writing {outFileStr}: {e}"
      return 1
    | .ok () =>
      IO.println "status=ok"
      IO.println s!"address={hex128OfAddr addr}"
      IO.println s!"byte_len={bytes.size}"
      return 0

private def runRefRead (args : List String) : IO UInt32 := do
  let parsed ← match parseCliArgs [] [] args with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"ixde-git ref read: {e}"
      return 2
  let [repoStr, refName] := parsed.positionals
    | IO.eprintln "ixde-git ref read: expected <repo> <ref-name>"
      return 2
  let repo ← match ← openRepo (System.FilePath.mk repoStr) with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"ixde-git ref read: {e}"
      return 1
  match ← readRef repo refName with
  | .error e =>
    IO.eprintln s!"ixde-git ref read: {e}"
    return 1
  | .ok none =>
    IO.println "status=missing"
    IO.println s!"ref={refName}"
    return 0
  | .ok (some oid) =>
    IO.println "status=ok"
    IO.println s!"ref={refName}"
    IO.println s!"oid={oid.toHex}"
    return 0

private def runRefCas (args : List String) : IO UInt32 := do
  let parsed ← match parseCliArgs ["--old"] [] args with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"ixde-git ref cas: {e}"
      return 2
  let [repoStr, refName, newOidHex] := parsed.positionals
    | IO.eprintln "ixde-git ref cas: expected <repo> <ref-name> <new-oid> [--old=<oid|none>]"
      return 2
  let repo ← match ← openRepo (System.FilePath.mk repoStr) with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"ixde-git ref cas: {e}"
      return 1
  let newOid ← match GitOid.fromHexForFormat newOidHex repo.objectFormat with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"ixde-git ref cas: {e}"
      return 2
  let expectedOld ← match parsed.getValue? "--old" with
    | none | some "none" => pure none
    | some oldHex =>
      match GitOid.fromHexForFormat oldHex repo.objectFormat with
      | .ok o => pure (some o)
      | .error e =>
        IO.eprintln s!"ixde-git ref cas: {e}"
        return 2
  match ← casRef repo refName expectedOld newOid with
  | .ok () =>
    IO.println "status=ok"
    IO.println s!"ref={refName}"
    IO.println s!"oid={newOid.toHex}"
    return 0
  | .error (.refConflict r exp act) =>
    IO.eprintln s!"ixde-git ref cas: conflict on {r} (expected={exp.map GitOid.toHex}, actual={act.map GitOid.toHex})"
    return 1
  | .error e =>
    IO.eprintln s!"ixde-git ref cas: {e}"
    return 1

private def runFsck (args : List String) : IO UInt32 := do
  let parsed ← match parseCliArgs [] [] args with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"ixde-git fsck: {e}"
      return 2
  let [repoStr] := parsed.positionals
    | IO.eprintln "ixde-git fsck: expected <repo>"
      return 2
  let repo ← match ← openRepo (System.FilePath.mk repoStr) with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"ixde-git fsck: {e}"
      return 1
  match ← fsck repo with
  | .ok () =>
    IO.println "status=ok"
    IO.println "fsck=pass"
    return 0
  | .error e =>
    IO.eprintln s!"ixde-git fsck: {e}"
    return 1

/-- Main CLI dispatcher for `ixde-git`. -/
def runCli (args : List String) : IO UInt32 :=
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] => do
    IO.println usageText
    return 0
  | "init" :: rest => runInit rest
  | "object" :: "put" :: rest => runObjectPut rest
  | "object" :: "get" :: rest => runObjectGet rest
  | "ref" :: "read" :: rest => runRefRead rest
  | "ref" :: "cas" :: rest => runRefCas rest
  | "fsck" :: rest => runFsck rest
  | other :: _ => do
    IO.eprintln s!"ixde-git: unknown subcommand '{other}'"
    IO.eprintln usageText
    return 2

end IxDE.Git.Cli

def main (args : List String) : IO UInt32 :=
  IxDE.Git.Cli.runCli args
