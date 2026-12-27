import IxOSDaemon.TenderFfi

/-!
# `ixosctl`: Control-Plane CLI for the Living `ixosd` Runtime Daemon

Usage:
  ixosctl [--socket /tmp/ixosd.sock] ping
  ixosctl [--socket ...] load <file.ixsip>
  ixosctl [--socket ...] account <principal> <slabQuota> <fuelWeight>
  ixosctl [--socket ...] lookup <targetAddrHex64>
  ixosctl [--socket ...] open-chan <senderSip> <recvSip> <typeAddrHex64> <cap>
  ixosctl [--socket ...] spawn <account> <targetAddrHex64> [u64_args...]
  ixosctl [--socket ...] spawn-pair <account> <senderHex64> <recvHex64> <typeHex64> <cap>
  ixosctl [--socket ...] spawn-bidir <account> <clientHex64> <serverHex64> <reqTypeHex64> <respTypeHex64> <cap> [args...]
  ixosctl [--socket ...] spawn-fs <account> <fsHex64>
  ixosctl [--socket ...] spawn-fs-bidir <account> <clientHex64> <fsHex64> <reqTypeHex64> <respTypeHex64> <cap> [args...]
  ixosctl [--socket ...] spawn-net <account> <netHex64>
  ixosctl [--socket ...] spawn-net-bidir <account> <clientHex64> <netHex64> <reqTypeHex64> <respTypeHex64> <cap> [args...]
  ixosctl [--socket ...] spawn-gpu <account> <gpuHex64>
  ixosctl [--socket ...] spawn-gpu-bidir <account> <clientHex64> <gpuHex64> <reqTypeHex64> <respTypeHex64> <cap> [args...]
  ixosctl [--socket ...] ps
  ixosctl [--socket ...] memstat
  ixosctl [--socket ...] kill <sipId>
  ixosctl [--socket ...] kill-account <accountId>
  ixosctl [--socket ...] shutdown
-/

set_option autoImplicit false

def main (args : List String) : IO UInt32 := do
  let mut socketPath := "/tmp/ixosd.sock"
  let mut rem := args
  match rem with
  | "--socket" :: p :: tl => socketPath := p; rem := tl
  | _ => pure ()
  let cmdLine? : Option String := match rem with
    | ["ping"] => some "PING"
    | ["load", p] => some s!"LOAD {p}"
    | ["account", p, q, w] => some s!"ACCOUNT {p} {q} {w}"
    | ["lookup", hex] => some s!"LOOKUP {hex}"
    | ["open-chan", s, r, ta, cap] => some s!"OPENCHAN {s} {r} {ta} {cap}"
    | "spawn" :: acc :: target :: rest =>
      some ("SPAWN " ++ acc ++ " " ++ target ++ (if rest.isEmpty then "" else " " ++ String.intercalate " " rest))
    | ["spawn-pair", acc, sHex, rHex, taHex, cap] =>
      some s!"SPAWNPAIR {acc} {sHex} {rHex} {taHex} {cap}"
    | "spawn-bidir" :: acc :: aHex :: bHex :: reqHex :: respHex :: cap :: rest =>
      some (s!"SPAWNBIDIR {acc} {aHex} {bHex} {reqHex} {respHex} {cap}" ++
        (if rest.isEmpty then "" else " " ++ String.intercalate " " rest))
    | ["spawn-fs", acc, fsHex] =>
      some s!"SPAWNFS {acc} {fsHex}"
    | "spawn-fs-bidir" :: acc :: clientHex :: fsHex :: reqHex :: respHex :: cap :: rest =>
      some (s!"SPAWNFSBIDIR {acc} {clientHex} {fsHex} {reqHex} {respHex} {cap}" ++
        (if rest.isEmpty then "" else " " ++ String.intercalate " " rest))
    | ["spawn-net", acc, netHex] =>
      some s!"SPAWNNET {acc} {netHex}"
    | "spawn-net-bidir" :: acc :: clientHex :: netHex :: reqHex :: respHex :: cap :: rest =>
      some (s!"SPAWNNETBIDIR {acc} {clientHex} {netHex} {reqHex} {respHex} {cap}" ++
        (if rest.isEmpty then "" else " " ++ String.intercalate " " rest))
    | ["spawn-gpu", acc, gpuHex] =>
      some s!"SPAWNGPU {acc} {gpuHex}"
    | "spawn-gpu-bidir" :: acc :: clientHex :: gpuHex :: reqHex :: respHex :: cap :: rest =>
      some (s!"SPAWNGPUBIDIR {acc} {clientHex} {gpuHex} {reqHex} {respHex} {cap}" ++
        (if rest.isEmpty then "" else " " ++ String.intercalate " " rest))
    | ["ps"] => some "PS"
    | ["memstat"] => some "MEMSTAT"
    | ["kill", sid] => some s!"KILL {sid}"
    | ["kill-account", acc] => some s!"KILLACC {acc}"
    | ["shutdown"] => some "SHUTDOWN"
    | _ => none
  match cmdLine? with
  | none =>
    IO.eprintln "usage: ixosctl [--socket PATH] <ping|load|account|lookup|open-chan|spawn|spawn-pair|spawn-bidir|spawn-fs|spawn-fs-bidir|spawn-net|spawn-net-bidir|spawn-gpu|spawn-gpu-bidir|ps|memstat|kill|kill-account|shutdown> ..."
    return 2
  | some line =>
    let reply ← IxOSDaemon.ctlSend socketPath line
    IO.println reply
    if reply.startsWith "OK" then return 0 else return 1
