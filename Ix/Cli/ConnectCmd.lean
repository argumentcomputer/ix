module

public import Cli
public import Ix.Iroh.Connect
public import Ix.Cli.Options
public import Lean.Data.Json

/-! # `ix dev net put` / `ix dev net get`: Experimental Iroh P2P Client

Uploads arbitrary binary or UTF-8 payloads (`readBinFile` for `-f` / `--file`) and downloads
hash-verified bytes (`-o` / `--out` or raw stdout; client diagnostics go to stderr). -/

public section

namespace Ix.Cli.ConnectCmd

open Ix.Cli.Options

def runPutCmd (p : Cli.Parsed) : IO UInt32 := do
  let (some nodeId, some addrs, some relayUrl) :=
    (p.flag? "node-id", p.flag? "addrs", p.flag? "relay-url")
    | p.printError "error: must specify --node-id, --addrs, and --relay-url"
      return exitUsage
  let payload : ByteArray ← match p.flag? "input", p.flag? "file" with
    | some input, none => pure (input.as! String).toUTF8
    | none, some file =>
      try IO.FS.readBinFile (file.as! String)
      catch e => IO.eprintln s!"error: failed to read {file.as! String}: {e}"; return exitError
    | _, _ =>
      p.printError "error: specify exactly one of -i/--input or -f/--file"
      return exitUsage
  try
    let hash ← Iroh.Connect.putBytes (nodeId.as! String) (addrs.as! (Array String))
      (relayUrl.as! String) payload
    if p.hasFlag "json" then
      IO.println (Lean.Json.mkObj [
        ("ok", Lean.Json.bool true),
        ("hash", Lean.Json.str hash),
        ("bytes", Lean.toJson payload.size)
      ]).compress
    else
      IO.println s!"Pinned hash {hash}"
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def putCmd : Cli.Cmd :=
  withFlags `[Cli|
    put VIA runPutCmd;
    "Send raw bytes or a file (binary-safe) to an Iroh server node and print its BLAKE3 hash."

    FLAGS:
      "node-id" : String;       "Node ID of server node (required)."
      "addrs" : Array String;   "Comma-separated socket addresses of server node (required)."
      "relay-url" : String;     "Relay URL of server node (required)."
      i, input : String;        "UTF-8 text payload to send."
      f, file : String;         "Binary or text file to send."
  ] #[jsonFlag]

def runGetCmd (p : Cli.Parsed) : IO UInt32 := do
  let (some nodeId, some addrs, some relayUrl) :=
    (p.flag? "node-id", p.flag? "addrs", p.flag? "relay-url")
    | p.printError "error: must specify --node-id, --addrs, and --relay-url"
      return exitUsage
  let some hashArg := p.positionalArg? "hash"
    | p.printError "error: must specify <hash>"; return exitUsage
  try
    let (_canonicalHash, bytes) ← Iroh.Connect.getBytes
      (nodeId.as! String) (addrs.as! (Array String)) (relayUrl.as! String) (hashArg.as! String)
    match p.flag? "out" with
    | some outFlag =>
      let outPath := outFlag.as! String
      writeAtomic outPath bytes
      IO.eprintln s!"Wrote {bytes.size} bytes to {outPath}"
    | none =>
      let stdout ← IO.getStdout
      stdout.write bytes
      stdout.flush
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def getCmd : Cli.Cmd :=
  withFlags `[Cli|
    get VIA runGetCmd;
    "Retrieve hash-verified bytes from an Iroh server node (writes to `-o/--out` or raw stdout)."

    FLAGS:
      "node-id" : String;       "Node ID of server node (required)."
      "addrs" : Array String;   "Comma-separated socket addresses of server node (required)."
      "relay-url" : String;     "Relay URL of server node (required)."

    ARGS:
      hash : String; "Canonical 64-char lowercase hex BLAKE3 hash to fetch."
  ] #[outFlag "Write fetched raw bytes to this file instead of stdout."]

end Ix.Cli.ConnectCmd

open Ix.Cli.ConnectCmd Ix.Cli.Options in
def connectCmd : Cli.Cmd :=
  mkGroupCmd "connect" "Connect to an Iroh server node (`put`, `get`)." #[putCmd, getCmd]

end
