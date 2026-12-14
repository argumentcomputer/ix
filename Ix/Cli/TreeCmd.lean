module
public import Cli
public import Ix.Address
public import Ix.AssumptionTree
public import Ix.Common
public import Ix.IxVM.ClaimHarness
public import Ix.Ixon
public import Ix.Store
public import Ix.Cli.ConstsFile
public import Ix.Cli.Options
public import Lean.Data.Json

/-! # `ix tree`: Build and Persist `Ix.AssumptionTree` Values

Builds and persists `Ix.AssumptionTree` blobs into the content-addressed store
under their Merkle root (NOT under `blake3(bytes)`), so callers referencing a
tree by `root` in a claim's `--asm` or `check-env` field resolve it with a
direct `Store.read root` lookup:
- `ix tree canonical <addrs>`: sorted+padded Merkle tree over a leaf list;
- `ix tree env <ixe>`: canonical Merkle tree over every logical constant in an
  `.ixe` environment (`IxVM.ClaimHarness.envCanonicalTree`). -/

public section

namespace Ix.Cli.TreeCmd

open Ix.Cli.Options

private def parseAddrList (raw : String) : Except String (Array Address) := do
  let chunks := Ix.Cli.ConstsFile.parseCommaList raw
  let mut acc : Array Address := Array.mkEmpty chunks.size
  for c in chunks do
    acc := acc.push (← parseHexAddr "leaf" c)
  return acc

def runTreeCanonical (p : Cli.Parsed) : IO UInt32 := do
  let some leavesArg := p.positionalArg? "leaves"
    | p.printError "error: must specify <comma-separated leaf hex>"; return exitUsage
  let leaves ← match parseAddrList (leavesArg.as! String) with
    | .ok ls => pure ls
    | .error e => p.printError s!"error: {e}"; return exitUsage
  if leaves.isEmpty then
    p.printError "error: empty leaf set; cannot build a tree"
    return exitUsage
  let some tree := Ix.AssumptionTree.canonical leaves
    | IO.eprintln "error: canonical tree build returned none (post-dedup empty)"
      return exitError
  try
    let bytes := Ix.AssumptionTree.ser tree
    StoreIO.toIO (Store.writeAt tree.root bytes)
    if p.hasFlag "json" then
      IO.println (Lean.Json.mkObj [
        ("kind", Lean.Json.str "canonical"),
        ("root", Lean.Json.str (toString tree.root)),
        ("leaves", Lean.toJson leaves.size)
      ]).compress
    else
      IO.println (toString tree.root)
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def runTreeEnv (p : Cli.Parsed) : IO UInt32 := do
  let some ixeArg := p.positionalArg? "ixe"
    | p.printError "error: must specify <ixe-path>"; return exitUsage
  let ixePath := ixeArg.as! String
  try
    let bytes ← IO.FS.readBinFile ixePath
    let ixonEnv ← match Ixon.rsDeEnv bytes with
      | .error e =>
        IO.eprintln s!"error: failed to deserialize {ixePath}: {e}"; return exitError
      | .ok env => pure env
    let some tree := IxVM.ClaimHarness.envCanonicalTree ixonEnv
      | IO.eprintln s!"error: {ixePath} has no consts; cannot build env tree"
        return exitError
    let tbytes := Ix.AssumptionTree.ser tree
    StoreIO.toIO (Store.writeAt tree.root tbytes)
    if p.hasFlag "json" then
      IO.println (Lean.Json.mkObj [
        ("kind", Lean.Json.str "env"),
        ("root", Lean.Json.str (toString tree.root)),
        ("source", Lean.Json.str ixePath)
      ]).compress
    else
      IO.println (toString tree.root)
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def runTree (p : Cli.Parsed) : IO UInt32 := do
  p.printHelp
  return exitOk

end Ix.Cli.TreeCmd

open Ix.Cli.TreeCmd Ix.Cli.Options in
def treeCanonicalCmd : Cli.Cmd :=
  withFlags `[Cli|
    canonical VIA runTreeCanonical;
    "Build and persist the canonical sorted+padded Merkle tree over the listed leaf addresses"

    ARGS:
      leaves : String; "Comma-separated 64-char hex leaf addresses."
  ] #[jsonFlag]

open Ix.Cli.TreeCmd Ix.Cli.Options in
def treeEnvCmd : Cli.Cmd :=
  withFlags `[Cli|
    env VIA runTreeEnv;
    "Build and persist the canonical Merkle tree over every logical constant in a `.ixe`"

    ARGS:
      ixe : String; "Path to a serialized Ixon env (`.ixe`)."
  ] #[jsonFlag]

open Ix.Cli.TreeCmd in
def treeCmd : Cli.Cmd := `[Cli|
  tree VIA runTree;
  "Build and persist `Ix.AssumptionTree` values to the content-addressed store"

  SUBCOMMANDS:
    treeCanonicalCmd;
    treeEnvCmd
]

end
