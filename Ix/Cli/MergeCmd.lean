module
public import Cli
public import Ix.Common
public import Ix.Cli.CatalogCmd
public import Ix.Cli.Options

/-! # `ix env merge`: Materialize the Anonymous Union of `.ixe` Pieces

Materializes the anonymous union of `.ixe` pieces as one ordinary `.ixe` env using
binary `IxON` (`E9 04` / `E9 0F`) FFI buffers (`rs_merge_anon_ixon`,
`rs_catalog_info_ixon`) with zero JSON marshaling or `Lean.Json.parse`. -/

set_option autoImplicit false

public section

namespace Ix.Cli.MergeCmd

open Ix.Cli.Options

private def hexBytes (bs : ByteArray) : String := Id.run do
  let digits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let mut s := ""
  for i in [0:bs.size] do
    let b := bs[i]!.toNat
    s := s.push digits[b >>> 4]!
    s := s.push digits[b &&& 0xF]!
  return s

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
  try
    let pieces : Array String ← match ixc?, explicitPieces with
      | none, [] =>
        p.printError "error: give piece .ixe files or --ixc <cat.ixc>"
        return exitUsage
      | none, ps => pure ps.toArray
      | some _, _ :: _ =>
        p.printError "error: --ixc and explicit piece paths are mutually exclusive"
        return exitUsage
      | some ixc, [] => do
        let infoBytes ← Ix.Cli.CatalogCmd.rsCatalogInfoIxonFFI ixc
        let info ← IO.ofExcept (Ix.Cli.CatalogCmd.decodeCatalogSummaryResp infoBytes)
        let labels := info.members.map (·.label)
        let only : Option (List String) := (p.flag? "only").map fun f =>
          ((f.as! String).splitOn ",").filter (!·.isEmpty)
        if let some wanted := only then
          for w in wanted do
            unless labels.contains w do
              throw <| IO.userError s!"merge: --only names `{w}`, which is not a member label of {ixc} (members: {labels.toList})"
        let selected := match only with
          | none => labels
          | some wanted => labels.filter wanted.contains
        pure <| selected.map fun l => s!"{ixc}/{l}.ixe"
    let reqBytes := Ix.Cli.CatalogCmd.encodeMergeAnonReq pieces
    let respBytes ← Ix.Cli.CatalogCmd.rsMergeAnonIxonFFI out reqBytes
    let resp ← IO.ofExcept (Ix.Cli.CatalogCmd.decodeMergeAnonResp respBytes)
    IO.println s!"[merge] {pieces.size} piece(s) → {out}: {resp.consts} constants, {resp.blobs} blobs, {resp.bytes} bytes"
    IO.println s!"[merge] root {hexBytes resp.root}"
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
    outFlag "Output `.ixe` path (required; written atomically)."
  ]

end
