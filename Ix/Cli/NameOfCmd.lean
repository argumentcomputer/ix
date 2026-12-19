module
public import Cli
public import Ix.Address
public import Ix.Common
public import Ix.Environment
public import Ix.Ixon
public import Ix.Meta
public import Ix.Cli.NameResolve
public import Ix.Cli.Options
public import Lean.Data.Json

/-! # `ix env name <64-hex-addr> --ixe <path>`

Resolve a content address back to its Lean display name(s) in an on-disk `.ixe`.
Multiple structurally equivalent constants may share an address; all are returned.
For unnamed mutual blocks, scans for projection constants referencing the block. -/

public section

open Ix.Cli.NameResolve Ix.Cli.Options

namespace Ix.Cli.NameOfCmd

def collectNames (ixonEnv : Ixon.Env) (addr : Address) : Array String × Bool := Id.run do
  let mut direct : Array String := #[]
  for (n, named) in ixonEnv.named do
    if named.addr == addr then
      direct := direct.push (toString (ixNameToLeanName n))
  if !direct.isEmpty then
    return (direct, false)
  let mut projs : Array String := #[]
  for (caddr, lc) in ixonEnv.consts do
    let some c := lc.get? | continue
    let blk? := match c.info with
      | .iPrj p => some p.block
      | .cPrj p => some p.block
      | .rPrj p => some p.block
      | .dPrj p => some p.block
      | _ => none
    if blk? == some addr then
      let nm := match ixonEnv.getName? caddr with
        | some n => toString (ixNameToLeanName n)
        | none => s!"<unnamed {caddr}>"
      projs := projs.push nm
  return (projs, true)

def nameLookup (ixonEnv : Ixon.Env) (addr : Address) (asJson : Bool := false) : IO UInt32 := do
  let (names, isProjection) := collectNames ixonEnv addr
  if isProjection then
    IO.eprintln s!"{addr} is not a named constant; scanning for projections into it..."
  if names.isEmpty then
    IO.eprintln s!"error: no name or projection found for {addr}"
    return exitError
  if asJson then
    IO.println (Lean.Json.mkObj [
      ("address", Lean.Json.str (toString addr)),
      ("projection", Lean.Json.bool isProjection),
      ("names", Lean.Json.arr (names.map Lean.Json.str))
    ]).compress
  else
    for nm in names do
      IO.println nm
  return exitOk

def runNameOfCmd (p : Cli.Parsed) : IO UInt32 := do
  let some addrArg := p.positionalArg? "addr"
    | p.printError "error: must specify a 64-char hex address"; return exitUsage
  let argStr := addrArg.as! String
  let addr ← match parseHexAddr "content" argStr with
    | .ok a => pure a
    | .error e => p.printError s!"error: {e}"; return exitUsage
  let some path := (p.flag? "ixe").map (·.as! String)
    | p.printError "error: --ixe <path> is required"; return exitUsage
  let asJson := p.hasFlag "json"
  try
    let bytes ← IO.FS.readBinFile path
    let ixonEnv ← match Ixon.deEnvAnon bytes with
      | .error e =>
        IO.eprintln s!"error: failed to deserialize {path}: {e}"; return exitError
      | .ok env => pure env
    IO.eprintln s!"note: name taken from {path}, not authenticated (proof claims bind the anonymous content address only)"
    nameLookup ixonEnv addr asJson
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

end Ix.Cli.NameOfCmd

open Ix.Cli.NameOfCmd Ix.Cli.Options in
def nameOfCmd : Cli.Cmd :=
  withFlags `[Cli|
    name VIA runNameOfCmd;
    "Resolve a 64-hex content address back to its Lean display name(s) in a `.ixe` env"

    FLAGS:
      "ixe" : String; "Path to a serialized `.ixe` env to resolve the address in (required)."

    ARGS:
      addr : String; "64-char hex content address to resolve."
  ] #[jsonFlag]

end
