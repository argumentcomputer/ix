module
public import Cli
public import Ix.Ixon
public import Ix.KernelCheck
public import Ix.Cli.ConstsFile
public import Ix.Cli.Options
public import Lean.Data.Json

/-! # `ix env pack <env.ixe>`: Prune an `.ixe` to a Standalone Bundle or Sub-Env

Supports two complementary closure-pruning modes:
- **Pinned single-constant bundle** (`ix env pack <env.ixe> <name> [--assume ...] [--anon]`):
  prunes to the self-contained value closure + bound support of `main`, recording any
  trust-boundary cut-points in `assumptions` (`Ixon.rsPackEnv`).
- **Multi-root sub-environment** (`ix env pack <env.ixe> --consts <n1,n2,...> | --consts-file <f>`):
  extracts the named constants' dependency closure into a standalone `.ixe` without setting
  `main` or `assumptions` (`Ix.KernelCheck.rsEnvExtractFFI`, replacing retired `ix shard extract`).
-/

public section

namespace Ix.Cli.PackCmd

open Ix.Cli.Options

def runPackCmd (p : Cli.Parsed) : IO UInt32 := do
  let some pathArg := p.positionalArg? "path"
    | p.printError "error: must specify <path> to a source .ixe file"
      return exitUsage
  let envPath := pathArg.as! String
  let nameArg? := (p.variableArgsAs! String).toList
  if nameArg?.length > 1 then
    p.printError "error: pass at most one positional <name> (use --consts / --consts-file for multiple roots)"
    return exitUsage
  let mainName? := nameArg?.head?
  let consts ← try
      Ix.Cli.ConstsFile.gather p "consts" "consts-file"
    catch e =>
      IO.eprintln s!"error: {e.toString}"
      return exitError
  let hasMulti := !consts.isEmpty || p.hasFlag "consts" || p.hasFlag "consts-file"
  let hasAssume := p.hasFlag "assume" || p.hasFlag "assume-file"
  let anon := p.hasFlag "anon"
  let verbose := p.hasFlag "verbose"
  let asJson := p.hasFlag "json"
  match mainName?, hasMulti with
  | none, false =>
    p.printError "error: specify a positional <name> (single-root bundle) or --consts / --consts-file (multi-root closure)"
    return exitUsage
  | some _, true =>
    p.printError "error: cannot combine positional <name> with --consts / --consts-file"
    return exitUsage
  | some mainName, false =>
    let assume ← try
        Ix.Cli.ConstsFile.gather p "assume" "assume-file"
      catch e =>
        IO.eprintln s!"error: {e.toString}"
        return exitError
    let outPath : String :=
      match p.flag? "out" with
      | some flag => flag.as! String
      | none => s!"{mainName}.ixe"
    try
      Ixon.rsPackEnv envPath mainName assume outPath anon verbose
      if asJson then
        IO.println (Lean.Json.mkObj [
          ("mode", Lean.Json.str "bundle"),
          ("out", Lean.Json.str outPath),
          ("main", Lean.Json.str mainName),
          ("assumptions", Lean.toJson assume.size),
          ("anon", Lean.Json.bool anon)
        ]).compress
      else
        let mode := if anon then " [anon]" else ""
        IO.println s!"[pack] wrote {outPath} (main {mainName}, {assume.size} assumption cut(s) declared){mode}"
      return exitOk
    catch e =>
      IO.eprintln s!"error: {e.toString}"
      return exitError
  | none, true =>
    if hasAssume || anon then
      p.printError "error: --assume, --assume-file, and --anon require single-root positional <name> mode"
      return exitUsage
    if consts.isEmpty then
      p.printError "error: pass at least one constant name via --consts or --consts-file"
      return exitUsage
    let outPath : String :=
      match p.flag? "out" with
      | some flag => flag.as! String
      | none =>
        let slug := consts[0]!.map fun c =>
          if c.isAlphanum then c.toLower else '_'
        s!"{slug}.ixe"
    try
      Ix.KernelCheck.rsEnvExtractFFI envPath consts outPath (!verbose)
      if asJson then
        IO.println (Lean.Json.mkObj [
          ("mode", Lean.Json.str "extract"),
          ("out", Lean.Json.str outPath),
          ("roots", Lean.toJson consts.size)
        ]).compress
      else
        IO.println s!"[pack] wrote {outPath} ({consts.size} root name(s))"
      return exitOk
    catch e =>
      IO.eprintln s!"error: {e.toString}"
      return exitError

end Ix.Cli.PackCmd

open Ix.Cli.PackCmd Ix.Cli.Options in
def packCmd : Cli.Cmd :=
  withFlags `[Cli|
    pack VIA runPackCmd;
    "Extract a standalone `.ixe` bundle (single positional `<name>`) or multi-root closure (`--consts`/`--consts-file`)"

    FLAGS:
      anon;                   "Single-root mode: pack anonymous structure, binding and checker support without named/original metadata."
      assume        : String; "Single-root mode: comma-separated assumption cut-points (names or 64-hex addresses)."
      "assume-file" : String; "Single-root mode: file of cut-points (one per line; `#` comments ignored). Unions with --assume."
      consts        : String; "Multi-root mode: comma-separated exact constant names to extract with their dependency closure."
      "consts-file" : String; "Multi-root mode: file of constant names (one per line; `#` comments ignored). Unions with --consts."

    ARGS:
      path : String;    "Path to the source `.ixe` (e.g. from `ix compile`)."
      ...name : String; "Optional single root constant name for pinned-bundle mode (omit when using --consts/--consts-file)."
  ] #[
    outFlag "Output `.ixe` path (default: `<name>.ixe` or `<first-const-slug>.ixe`).",
    verboseFlag "Print pack/extraction statistics to stderr.",
    jsonFlag
  ]

end
