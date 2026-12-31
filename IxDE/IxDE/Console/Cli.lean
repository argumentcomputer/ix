import IxDE.Console.Repl
import IxDE.Console.Web
import IxDE.Server.Unix
import IxDE.Server.Dispatcher

/-!
# `IxDE.Console.Cli` — Closed-Registry `ixde-console` CLI Dispatcher (ZERO JSON)

Executable dispatcher for `ixde-console` backed by `IxDE.Console.Repl`'s closed command registry:
- `ixde-console help`
- `ixde-console list [--format ixon|wire|text]`
- `ixde-console run [--format ixon|wire|text] [--socket <path>] [--token <tok> | --token-file <path>] <cmd> [args...]`

Every command outside `consoleRegistry` fails closed with exit code `2`.
Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Console.Cli

open IxDE.Console.Repl
open IxDE.Console.Web
open IxDE.Server.Proto
open IxDE.Server.Dispatcher
open IxDE.Server.Unix

private def usageText : String :=
  "ixde-console (IxDE 0.7 — Closed-Registry REPL/CLI & Strict-CSP Web UI, ZERO JSON)\n" ++
  "Usage:\n" ++
  "  ixde-console help\n" ++
  "  ixde-console list [--format ixon|wire|text]\n" ++
  "  ixde-console run [--format ixon|wire|text] [--socket <path>] [--token <tok> | --token-file <path>] <cmd> [args...]\n" ++
  "  ixde-console serve-web --socket <path> [--token <tok> | --token-file <path>] [--port <n>] [--max-requests <n>] [--port-file <path>]\n"

private def renderPlainText (r : ConsoleResponse) : String :=
  let header := s!"[{if r.ok then "OK" else "ERR"}] {r.command}: {r.summary}"
  let fieldLines := r.fields.map (fun f => s!"  {f.key}: {f.val}")
  let base := "\n".intercalate (header :: fieldLines)
  if r.body.isEmpty then base else base ++ "\n" ++ r.body

private def emitConsoleResponse (fmt : ConsoleFormat) (r : ConsoleResponse) (errExit : UInt32 := 1) :
    IO UInt32 := do
  match fmt with
  | .ixon =>
    IO.println (r.renderIxon true)
  | .wire =>
    let stdout ← IO.getStdout
    stdout.write r.encodeWire
    stdout.flush
  | .plainText =>
    IO.println (renderPlainText r)
  return if r.ok then 0 else errExit

private structure RunOpts where
  fmt       : ConsoleFormat := .ixon
  socket?   : Option String := none
  token?    : Option String := none
  tokenFile? : Option String := none
  cmdArgs   : List String := []
  deriving Repr, Inhabited

private def parseRunOptsAux (opts : RunOpts) : List String → Except String RunOpts
  | [] => .ok opts
  | "--" :: rest => .ok { opts with cmdArgs := rest }
  | "--format" :: v :: rest =>
    match v with
    | "ixon" => parseRunOptsAux { opts with fmt := .ixon } rest
    | "wire" => parseRunOptsAux { opts with fmt := .wire } rest
    | "text" => parseRunOptsAux { opts with fmt := .plainText } rest
    | other => .error s!"unknown --format '{other}' (expected ixon, wire, or text)"
  | "--socket" :: v :: rest =>
    parseRunOptsAux { opts with socket? := some v } rest
  | "--token" :: v :: rest =>
    parseRunOptsAux { opts with token? := some v } rest
  | "--token-file" :: v :: rest =>
    parseRunOptsAux { opts with tokenFile? := some v } rest
  | flag :: rest =>
    if flag.startsWith "-" then
      .error s!"unknown or incomplete flag '{flag}'"
    else
      .ok { opts with cmdArgs := flag :: rest }

private def parseFormatFlag (args : List String) : Except String ConsoleFormat :=
  match args with
  | [] => .ok .ixon
  | ["--format", "ixon"] => .ok .ixon
  | ["--format", "wire"] => .ok .wire
  | ["--format", "text"] => .ok .plainText
  | _ => .error "usage: ixde-console list [--format ixon|wire|text]"

private def loadAuthToken (opts : RunOpts) : IO (Option String) := do
  match opts.token? with
  | some t => return some t
  | none =>
    match opts.tokenFile? with
    | none => return none
    | some tf =>
      try
        let raw ← readFileStrict tf 0xFFFFFFFFFFFFFFFF 4096
        match String.fromUTF8? raw with
        | some s => return some s.trimAscii.toString
        | none => return none
      catch _ => return none

/-- Expand `@<file>` content argument for `store.put`, `store.resolve`, and `lane.write`
    so multi-line PreIxon S-exprs or Lean sources pass cleanly on the CLI without shell escaping. -/
private def resolveAtFileArg (arg : String) : IO (Except String String) := do
  if arg.startsWith "@" && arg.length > 1 then
    let path := (arg.drop 1).toString
    try
      let txt ← IO.FS.readFile (System.FilePath.mk path)
      return .ok txt
    catch e =>
      return .error s!"failed to read '@{path}': {e}"
  else
    return .ok arg

private def expandAtFileArgs (id : ClosedCommandId) (args : List String) : IO (Except String (List String)) := do
  match id, args with
  | .storePut, ws :: sx :: rest =>
    match ← resolveAtFileArg sx with
    | .error e => return .error e
    | .ok txt => return .ok (ws :: txt :: rest)
  | .storeResolve, [ws, sx] =>
    match ← resolveAtFileArg sx with
    | .error e => return .error e
    | .ok txt => return .ok [ws, txt]
  | .laneWrite, [lid, rel, txtArg] =>
    match ← resolveAtFileArg txtArg with
    | .error e => return .error e
    | .ok txt => return .ok [lid, rel, txt]
  | _, _ => return .ok args

private def runServerSocketCmd (sockPath : String) (tok? : Option String)
    (cmdName : String) (op : RpcOp) : IO (ConsoleResponse × UInt32) := do
  let req : RpcRequest := { requestId := 1, authToken? := tok?, op }
  match ← ServerHandle.callUnixRpc (System.FilePath.mk sockPath) req with
  | .error e =>
    return ({ command := cmdName, ok := false, summary := e }, 2)
  | .ok resp =>
    let fs := resp.payload.fields.map fun f => { key := f.key, val := f.val }
    return ({
      command := cmdName
      ok := resp.ok
      summary := if resp.ok then resp.payload.summary
                 else match resp.error? with | some e => e.message | none => "rpc error"
      fields := fs
      body := "\n".intercalate resp.payload.items
      digest? := resp.payload.digest?
    }, resp.cliExitCode.toUInt32)

/-- Main CLI dispatcher for `ixde-console`. -/
def runCli (args : List String) : IO UInt32 := do
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] =>
    IO.println usageText
    IO.println "Registered commands:"
    for spec in consoleRegistry do
      let ro := if spec.readOnly then "ro" else "rw"
      IO.println s!"  {spec.name} [{spec.subsystem.render}/{ro}] — {spec.summary}"
    return 0
  | "list" :: rest =>
    match parseFormatFlag rest with
    | .error e =>
      IO.eprintln s!"ixde-console: {e}"
      return 2
    | .ok fmt =>
      let fs := consoleRegistry.map fun s =>
        { key := s.name, val := s!"[{s.subsystem.render}] {s.summary}" }
      let resp : ConsoleResponse := {
        command := "list"
        ok := true
        summary := s!"{consoleRegistry.length} registered closed commands"
        fields := fs
      }
      emitConsoleResponse fmt resp
  | "run" :: rest =>
    match parseRunOptsAux {} rest with
    | .error e =>
      IO.eprintln s!"ixde-console: {e}"
      return 2
    | .ok opts =>
      match opts.cmdArgs with
      | [] =>
        IO.eprintln "ixde-console run: missing <cmd> (run `ixde-console list`)"
        return 2
      | cmdName :: cmdTail =>
        match lookupClosedCommand cmdName with
        | none =>
          let r : ConsoleResponse := {
            command := cmdName
            ok := false
            summary := s!"UNKNOWN_COMMAND: '{cmdName}' is not in closed IxDE console registry"
          }
          emitConsoleResponse opts.fmt r 2
        | some spec =>
          if spec.id.isServerRpc then
            match opts.socket? with
            | none =>
              emitConsoleResponse opts.fmt
                { command := cmdName, ok := false,
                  summary := s!"'{cmdName}' requires --socket <path> (running ixde-server)" } 2
            | some sock =>
              match ← expandAtFileArgs spec.id cmdTail with
              | .error e =>
                emitConsoleResponse opts.fmt { command := cmdName, ok := false, summary := e } 2
              | .ok expanded =>
                match parseServerConsoleOp spec.id expanded with
                | .error usageMsg =>
                  emitConsoleResponse opts.fmt { command := cmdName, ok := false, summary := usageMsg } 2
                | .ok op =>
                  let tok? ← loadAuthToken opts
                  let (r, exitCode) ← runServerSocketCmd sock tok? cmdName op
                  emitConsoleResponse opts.fmt r exitCode
          else
            let (_, r) := dispatchPure {} cmdName cmdTail
            emitConsoleResponse opts.fmt r
  | "serve-web" :: rest =>
    let rec parseFlag (flag : String) : List String → Option String
      | [] => none
      | k :: v :: xs => if k == flag then some v else parseFlag flag (v :: xs)
      | [_] => none
    let some sockStr := parseFlag "--socket" rest
      | do IO.eprintln "ixde-console serve-web: requires --socket <path>"; return 2
    let portNum : UInt16 := match (parseFlag "--port" rest).bind String.toNat? with
      | some p => p.toUInt16
      | none => 8070
    let maxReq? := (parseFlag "--max-requests" rest).bind String.toNat?
    let portFile? := (parseFlag "--port-file" rest).map System.FilePath.mk
    let opts : RunOpts := {
      socket? := some sockStr
      token? := parseFlag "--token" rest
      tokenFile? := parseFlag "--token-file" rest
    }
    let tok? ← loadAuthToken opts
    serveLoopbackWeb (System.FilePath.mk sockStr) tok? portNum maxReq? portFile?
  | other :: _ =>
    IO.eprintln s!"ixde-console: unknown subcommand '{other}'"
    IO.eprintln usageText
    return 2

end IxDE.Console.Cli
