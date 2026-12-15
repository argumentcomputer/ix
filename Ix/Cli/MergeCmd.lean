module
public import Cli
public import Ix.Common
public import Ix.Cli.CatalogCmd
public import Ix.Cli.Options

/-! # `ix env merge`: Materialize the Anonymous Union of `.ixe` Pieces

Materializes the anonymous union of `.ixe` pieces as one ordinary v1 `.ixe` env — the derived
single-file view of a catalog (subset), for consumers that want one file; the `.ixc` manifest
remains the source of truth. Uses `-o, --out <path>` consistently with the rest of `ix`. -/

public section

namespace Ix.Cli.MergeCmd

open Ix.Cli.Options

@[extern "rs_merge_anon"]
opaque rsMergeAnonFFI : @& String → @& String → IO String

def runMerge (p : Cli.Parsed) : IO UInt32 := do
  let some outFlag := p.flag? "out"
    | p.printError "error: -o / --out <path.ixe> is required"
      return exitUsage
  let out := outFlag.as! String
  let explicitPieces := (p.variableArgsAs! String).toList
  let ixc? := (p.flag? "ixc").map (·.as! String)
  if ixc?.isNone && p.hasFlag "only" then
    p.printError "error: --only requires --ixc <cat.ixc>"
    return exitUsage
  let asJson := p.hasFlag "json"
  try
    let pieces : List String ← match ixc?, explicitPieces with
      | none, [] =>
        p.printError "error: give piece .ixe files or --ixc <cat.ixc>"
        return exitUsage
      | none, ps => pure ps
      | some _, _ :: _ =>
        p.printError "error: --ixc and explicit piece paths are mutually exclusive"
        return exitUsage
      | some ixc, [] => do
        let summary ← Ix.Cli.CatalogCmd.rsCatalogInfoFFI ixc
        let json ← match Lean.Json.parse summary with
          | .ok j => pure j
          | .error e => throw <| IO.userError s!"merge: bad catalog info JSON: {e}"
        let members ← match (json.getObjVal? "members").bind (·.getArr?) with
          | .ok ms => pure ms
          | .error e => throw <| IO.userError s!"merge: {e}"
        let only : Option (List String) := (p.flag? "only").map fun f =>
          ((f.as! String).splitOn ",").filter (!·.isEmpty)
        let mut labels : List String := []
        for m in members do
          let label ← match (m.getObjVal? "label").bind (·.getStr?) with
            | .ok l => pure l
            | .error e => throw <| IO.userError s!"merge: member without label: {e}"
          labels := labels ++ [label]
        if let some wanted := only then
          for w in wanted do
            unless labels.contains w do
              throw <| IO.userError s!"merge: --only names `{w}`, which is not a member label of {ixc} (members: {labels})"
        let selected := match only with
          | none => labels
          | some wanted => labels.filter wanted.contains
        pure <| selected.map fun l => s!"{ixc}/{l}.ixe"
    let piecesJson := Lean.Json.arr (pieces.toArray.map Lean.Json.str)
    let summary ← rsMergeAnonFFI out piecesJson.compress
    if asJson then
      IO.println summary
    else
      match Lean.Json.parse summary with
      | .ok json =>
        let field (k : String) : String :=
          ((json.getObjVal? k).bind (·.getStr?)).toOption.getD "?"
        let num (k : String) : String :=
          match (json.getObjVal? k).toOption with
          | some v => v.compress | none => "?"
        IO.println s!"[merge] {pieces.length} piece(s) → {out}: {num "consts"} constants, {num "blobs"} blobs, {num "bytes"} bytes"
        IO.println s!"[merge] root {field "root"}"
      | .error _ => IO.println summary
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

end Ix.Cli.MergeCmd

open Ix.Cli.MergeCmd Ix.Cli.Options in
def mergeCmd : Cli.Cmd :=
  withFlags `[Cli|
    merge VIA runMerge;
    "Materialize the anonymous union of .ixe pieces into one `.ixe` (`-o <out.ixe>`)"

    FLAGS:
      ixc : String; "Merge a .ixc directory's members instead of explicit piece paths."
      only : String; "With --ixc: comma-separated member labels to merge (default: all members)."

    ARGS:
      ...pieces : String; "Piece .ixe files to merge (omit when using --ixc)."
  ] #[
    outFlag "Output `.ixe` path (required; written atomically).",
    jsonFlag
  ]

end
