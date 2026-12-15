module
public import Cli
public import Ix.Address
public import Ix.Common
public import Ix.Environment
public import Ix.IxVM.ClaimHarness
public import Ix.Ixon
public import Ix.Meta
public import Ix.Cli.NameResolve
public import Ix.Cli.Options
public import Ix.Check
public import Lean.Data.Json

/-! # `ix env addr <Lean.Name> [--ixe <path>]`

Resolve a `Lean.Name` to its 32-byte content address. Without `--ixe`, compiles the
name's transitive closure from the compiled-in Lean env via `Ix.Check.loadNamedIxonEnv`.
With `--ixe`, deserializes the `.ixe` with `Ixon.deEnvAnon` and resolves via
`NameResolve.resolveIxeAddr`. -/

public section

open Ix.Cli.NameResolve Ix.Cli.Options

namespace Ix.Cli.AddrOfCmd

def runAddrOfCmd (p : Cli.Parsed) : IO UInt32 := do
  let some nameArg := p.positionalArg? "name"
    | p.printError "error: must specify <Lean.Name>"; return exitUsage
  let argStr := nameArg.as! String
  let asJson := p.hasFlag "json"
  let ixePath : Option String := (p.flag? "ixe").map (·.as! String)
  try
    match ixePath with
    | some path =>
      let bytes ← IO.FS.readBinFile path
      let ixonEnv ← match Ixon.deEnvAnon bytes with
        | .error e =>
          IO.eprintln s!"error: failed to deserialize {path}: {e}"; return exitError
        | .ok env => pure env
      match resolveIxeAddr ixonEnv argStr with
      | none =>
        IO.eprintln s!"error: {argStr} not found in {path}"; return exitError
      | some addr =>
        IO.eprintln s!"note: name taken from {path}, not authenticated (proof claims bind the anonymous content address only)"
        if asJson then
          IO.println (Lean.Json.mkObj [
            ("name", Lean.Json.str argStr),
            ("address", Lean.Json.str (toString addr)),
            ("source", Lean.Json.str path)
          ]).compress
        else
          IO.println (toString addr)
        return exitOk
    | none =>
      let env ← get_env!
      let some name := resolveName env argStr
        | IO.eprintln s!"error: {argStr} not found in compiled-in Lean env"
          return exitError
      let ixonEnv ← Ix.Check.loadNamedIxonEnv name env
      let addr ← IxVM.ClaimHarness.lookupAddr ixonEnv name
      if asJson then
        IO.println (Lean.Json.mkObj [
          ("name", Lean.Json.str (toString name)),
          ("address", Lean.Json.str (toString addr))
        ]).compress
      else
        IO.println (toString addr)
      return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

end Ix.Cli.AddrOfCmd

open Ix.Cli.AddrOfCmd Ix.Cli.Options in
def addrOfCmd : Cli.Cmd :=
  withFlags `[Cli|
    addr VIA runAddrOfCmd;
    "Resolve a Lean.Name to its 64-hex content address (in a `.ixe` or in the compiled-in env)"

    FLAGS:
      "ixe" : String; "Path to a serialized `.ixe` env to resolve the name in."

    ARGS:
      name : String; "Fully-qualified Lean.Name to resolve (e.g. `Nat.add_comm`)."
  ] #[jsonFlag]

end
