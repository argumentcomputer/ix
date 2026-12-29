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

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Git.Cli

open IxDE.AgentM.Wire
open IxDE.Wiki.Wire
open IxDE.Git

private def stripPrefix? (pfx s : String) : Option String :=
  if s.startsWith pfx then
    some (s.toSlice.drop pfx.length).toString
  else
    none

private def findOptionValue? (flagPrefix : String) : List String → Option String
  | [] => none
  | arg :: rest =>
    match stripPrefix? (flagPrefix ++ "=") arg with
    | some v => some v
    | none =>
      if arg == flagPrefix then
        match rest with
        | v :: _ => some v
        | [] => none
      else
        findOptionValue? flagPrefix rest

private def positionalArgs : List String → List String
  | [] => []
  | arg :: rest =>
    if arg == "--bare" || arg == "--help" || arg == "-h" then
      positionalArgs rest
    else if arg.startsWith "--" then
      if (arg.splitOn "=").length > 1 then
        positionalArgs rest
      else
        match rest with
        | _ :: tail => positionalArgs tail
        | [] => []
    else
      arg :: positionalArgs rest

private def parseInlinePolicy (args : List String) : Except String InlineProofsPolicy :=
  match findOptionValue? "--inline-proofs" args with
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
  let pos := positionalArgs args
  let some pathStr := pos.head?
    | IO.eprintln "ixde-git init: missing <path>"
      return 2
  let objFmt ← match findOptionValue? "--object-format" args with
    | none => pure GitObjectFormat.sha256
    | some s =>
      match GitObjectFormat.ofGitArg? s with
      | some f => pure f
      | none =>
        IO.eprintln s!"ixde-git init: unsupported --object-format '{s}'"
        return 2
  let refFmt ← match findOptionValue? "--ref-format" args with
    | none => pure RefFormat.reftable
    | some s =>
      match RefFormat.ofGitArg? s with
      | some f => pure f
      | none =>
        IO.eprintln s!"ixde-git init: unsupported --ref-format '{s}'"
        return 2
  let bare := args.contains "--bare"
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
  let pos := positionalArgs args
  let [repoStr, fileStr] := pos
    | IO.eprintln "ixde-git object put: expected <repo> <file>"
      return 2
  let policy ← match parseInlinePolicy args with
    | .ok p => pure p
    | .error e =>
      IO.eprintln s!"ixde-git object put: {e}"
      return 2
  let cls ← match findOptionValue? "--class" args with
    | none => pure ObjectClass.metadata
    | some s =>
      match ObjectClass.ofStr? s with
      | some c => pure c
      | none =>
        IO.eprintln s!"ixde-git object put: unknown --class '{s}'"
        return 2
  let kind ← match findOptionValue? "--kind" args with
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
  let outRes ← match findOptionValue? "--store" args with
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
  let pos := positionalArgs args
  let [repoStr, addrHex, outFileStr] := pos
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
  let hydrator? := (findOptionValue? "--store" args).map fun dir =>
    ({ storeDir := System.FilePath.mk dir } : LocalV10Hydrator).toHydrator
  match ← objectGetVerified repo addr hydrator? with
  | .error e =>
    IO.eprintln s!"ixde-git object get: {e}"
    return 1
  | .ok bytes =>
    match ← (IO.FS.writeBinFile (System.FilePath.mk outFileStr) bytes).toBaseIO with
    | .error e =>
      IO.eprintln s!"ixde-git object get: writing {outFileStr}: {e}"
      return 1
    | .ok () =>
      IO.println "status=ok"
      IO.println s!"address={hex128OfAddr addr}"
      IO.println s!"byte_len={bytes.size}"
      return 0

private def runRefRead (args : List String) : IO UInt32 := do
  let pos := positionalArgs args
  let [repoStr, refName] := pos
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
  let pos := positionalArgs args
  let [repoStr, refName, newOidHex] := pos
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
  let expectedOld ← match findOptionValue? "--old" args with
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
  let pos := positionalArgs args
  let [repoStr] := pos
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
