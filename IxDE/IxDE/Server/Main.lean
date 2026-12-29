import IxDE.Server.Dispatcher

/-!
# `IxDE.Server.Main` — `ixde-server` CLI & `0o600` Binary `IxON v6` Daemon Entrypoint

Commands (ZERO JSON; outputs ergonomic `.ixon` via `IxDE.IxonData` or raw binary `--format wire`):
- `ixde-server serve --repo <dir> [--socket <path>] [--max-requests <n>]`
  Recovers pending binary journals on startup, isolates stdout via `dup2(2,1)`, binds `0o600`
  `AF_UNIX` socket, and serves concurrent binary `IxON v6` RPC requests.
- `ixde-server ping --socket <path> [--format ixon|wire]`
- `ixde-server help [--worker] [<cmd>]`
- Exact `0 / 1 / 2` CLI exit-code mapping (`0` = ok, `1` = operational/policy refusal, `2` = usage/wire error).

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.Server.Main

open IxDE.Server.Unix
open IxDE.Server.Proto
open IxDE.Server.Dispatcher

private def parseFlag? (flag : String) : List String → Option String
  | [] => none
  | k :: v :: rest => if k == flag then some v else parseFlag? flag (v :: rest)
  | [_] => none

private def emitResponse (resp : RpcResponse) (wireFormat : Bool) : IO UInt32 := do
  if wireFormat then
    match frameWithLength resp.encode with
    | .ok framed =>
      let stdout ← IO.getStdout
      stdout.write framed
      stdout.flush
    | .error e =>
      IO.eprintln s!"ixde-server: frame encoding error: {e}"
      return 2
  else
    IO.println (resp.renderIxon true)
  pure resp.cliExitCode.toUInt32

def runCli (args : List String) : IO UInt32 := do
  let wireFormat := parseFlag? "--format" args == some "wire"
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] =>
    IO.println (Help.renderGlobal false)
    return 0
  | "help" :: rest =>
    let workerMode := rest.contains "--worker"
    let cmd? := (rest.filter (· != "--worker")).head?
    match cmd? with
    | none =>
      IO.println (Help.renderGlobal workerMode)
      return 0
    | some cmd =>
      match Help.renderCommand cmd workerMode with
      | some txt =>
        IO.println txt
        return 0
      | none =>
        let r := RpcResponse.failure 0 .usageError s!"unknown command '{cmd}'"
        emitResponse r wireFormat
  | "serve" :: rest =>
    let repoStr := (parseFlag? "--repo" rest).getD "."
    let repoPath := System.FilePath.mk repoStr
    let sockPath := match parseFlag? "--socket" rest with
      | some s => System.FilePath.mk s
      | none => repoPath / ".ixde" / "server.sock"
    let maxReq? := (parseFlag? "--max-requests" rest).bind String.toNat?
    match ← ServerHandle.init repoPath none none with
    | .error e =>
      IO.eprintln s!"ixde-server: startup failed: {e}"
      return 2
    | .ok srv =>
      -- Isolate stdout -> stderr via `dup2(2, 1)` so diagnostics NEVER corrupt framed channels!
      withIsolatedProtocolStdout fun _protoFd => do
        IO.eprintln s!"ixde-server: listening on {sockPath} (mode 0600, recovered={srv.startupRecovery.size})"
        srv.serveUnixSocket sockPath maxReq?
      return 0
  | "ping" :: rest =>
    let some sockStr := parseFlag? "--socket" rest
      | let r := RpcResponse.failure 1 .usageError "ping requires --socket <path>"
        emitResponse r wireFormat
    let tok? := parseFlag? "--token" rest
    let req : RpcRequest := { requestId := 1, authToken? := tok?, op := .ping }
    match ← ServerHandle.callUnixRpc (System.FilePath.mk sockStr) req with
    | .error e =>
      let r := RpcResponse.failure 1 .internalError e
      emitResponse r wireFormat
    | .ok resp =>
      emitResponse resp wireFormat
  | other :: _ =>
    let r := RpcResponse.failure 0 .usageError s!"unknown subcommand '{other}' (run `ixde-server help`)"
    emitResponse r wireFormat

end IxDE.Server.Main

def main (args : List String) : IO UInt32 :=
  IxDE.Server.Main.runCli args
