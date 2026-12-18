module
public import Cli
public import Ix.Common
public import Ix.Cli.Options

/-! # `ix catalog`: Assemble, Verify, and Inspect `.ixc` Catalog Manifests

Pure artifact algebra over anonymous `.ixe` pieces (`crates/ixon/src/catalog.rs`, via
`crates/ffi/src/catalog.rs`). A catalog is semantically one anonymous env (the union of its
members' constant sets), committed by `members_root` (canonical Merkle root over member env
roots) and `content_root` (canonical root over the union's constant addresses). Anonymous
Ixon is conflict-free, so no qualification, relocation, or union import exists: the Rust core
reads piece headers and sorted §2 address lists, hashes files, and writes the manifest in
O(pieces) memory without materializing a union or running a Lean frontend.

Compilation orchestration deliberately does not live here (no `ix catalog build`). On disk a
`.ixc` is a self-contained directory:
```text
<name>.ixc/
  manifest        the binary manifest
  <label>.ixe     one piece per member (label = filename stem)
```
`assemble` ingests external pieces by hard link (copy fallback), moving no bytes on the same
filesystem; the binary manifest itself is the machine-readable record (`ix catalog info`). -/

public section

namespace Ix.Cli.CatalogCmd

open Ix.Cli.Options

@[extern "rs_catalog_assemble"]
opaque rsCatalogAssembleFFI : @& String → @& String → IO String

@[extern "rs_catalog_verify"]
opaque rsCatalogVerifyFFI : @& String → Bool → IO String

@[extern "rs_catalog_info"]
opaque rsCatalogInfoFFI : @& String → IO String

/-- Split a comma list, dropping empties. -/
private def commaList (s : String) : List String :=
  (s.splitOn ",").filter (!·.isEmpty)

/-- Parse `--deps "1:0;2:0,1"`: per-member dependency indices, entries
    `member:dep,dep` separated by `;`. Members not listed have no
    deps. -/
private def parseDeps (raw : String) (memberCount : Nat) :
    Except String (Array (List Nat)) := do
  let mut deps : Array (List Nat) := .replicate memberCount []
  for entry in (raw.splitOn ";").filter (!·.isEmpty) do
    match entry.splitOn ":" with
    | [idxS, depsS] =>
      let some idx := idxS.toNat?
        | throw s!"--deps: bad member index `{idxS}`"
      unless idx < memberCount do
        throw s!"--deps: member index {idx} out of range ({memberCount} pieces)"
      let mut ds : List Nat := []
      for d in commaList depsS do
        let some dn := d.toNat?
          | throw s!"--deps: bad dep index `{d}`"
        unless dn < idx do
          throw s!"--deps: member {idx} depends on {dn}, which is not \
strictly before it (topo order, deps first)"
        ds := ds ++ [dn]
      deps := deps.set! idx ds
    | _ => throw s!"--deps: bad entry `{entry}` (want `member:dep,dep`)"
  return deps

/-- Per-piece metadata from a comma-list flag: one value for all
    pieces, exactly one per piece, or absent (default). Empty entries
    are MEANINGFUL here (a local member's pin is empty), so the list
    is split verbatim, not filtered. -/
private def perPiece (p : Cli.Parsed) (flag : String) (n : Nat)
    (dflt : String) : Except String (Array String) :=
  match (p.flag? flag).map (·.as! String) with
  | none => .ok (.replicate n dflt)
  | some raw =>
    let xs := raw.splitOn ","
    if xs.length == 1 then .ok (.replicate n xs[0]!)
    else if xs.length == n then .ok xs.toArray
    else .error s!"--{flag}: {xs.length} values for {n} pieces"

def runAssemble (p : Cli.Parsed) : IO UInt32 := do
  let some outFlag := p.flag? "out"
    | p.printError "error: -o / --out <dir.ixc> is required"
      return exitUsage
  let out := outFlag.as! String
  let pieces := (p.variableArgsAs! String).toList
  if pieces.isEmpty then
    p.printError "error: at least one piece .ixe is required"
    return exitUsage
  let n := pieces.length
  let labels ← do
    let dflt := pieces.map fun path =>
      (System.FilePath.mk path).fileStem.getD path
    match (p.flag? "labels").map (·.as! String) with
    | none => pure dflt.toArray
    | some raw =>
      let xs := commaList raw
      unless xs.length == n do
        p.printError s!"error: --labels: {xs.length} values for {n} pieces"
        return exitUsage
      pure xs.toArray
  let toolchains ← match perPiece p "toolchains" n Lean.versionString with
    | .ok xs => pure xs
    | .error e => p.printError s!"error: {e}"; return exitUsage
  let pins ← match perPiece p "pins" n "" with
    | .ok xs => pure xs
    | .error e => p.printError s!"error: {e}"; return exitUsage
  let deps ← match parseDeps ((p.flag? "deps").map (·.as! String) |>.getD "") n with
    | .ok ds => pure ds
    | .error e => p.printError s!"error: {e}"; return exitUsage
  let members := Lean.Json.arr <| (pieces.zipIdx.map fun (path, i) =>
    Lean.Json.mkObj
      [ ("path", Lean.Json.str path)
      , ("label", Lean.Json.str labels[i]!)
      , ("toolchain", Lean.Json.str toolchains[i]!)
      , ("sourcePin", Lean.Json.str pins[i]!)
      , ("deps", Lean.Json.arr (deps[i]!.toArray.map (Lean.toJson ·))) ]).toArray
  try
    let summary ← rsCatalogAssembleFFI out members.compress
    if p.hasFlag "json" then
      IO.println summary
    else
      match Lean.Json.parse summary with
      | .ok json =>
        let field (k : String) : String :=
          ((json.getObjVal? k).bind (·.getStr?)).toOption.getD "?"
        let num (k : String) : String :=
          match (json.getObjVal? k).toOption with
          | some v => v.compress | none => "?"
        IO.println s!"[catalog] {n} member(s) → {out} (manifest {num "bytes"} bytes)"
        IO.println s!"[catalog] members_root {field "membersRoot"}"
        IO.println s!"[catalog] content_root {field "contentRoot"}"
      | .error _ => IO.println summary
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def runVerify (p : Cli.Parsed) : IO UInt32 := do
  let some ixcArg := p.positionalArg? "ixc"
    | p.printError "error: must specify the .ixc directory"
      return exitUsage
  let ixc := ixcArg.as! String
  let deep := p.hasFlag "deep"
  try
    let summary ← rsCatalogVerifyFFI ixc deep
    match Lean.Json.parse summary with
    | .error err =>
      IO.eprintln s!"error: failed to parse catalog check JSON summary: {err}"
      return exitError
    | .ok json =>
      match json with
      | .obj _ =>
        if p.hasFlag "json" then
          let annotated := json
            |>.setObjVal! "checkOnly" (.bool true)
            |>.setObjVal! "checkKind" (.str "rust-hash-structure-only")
            |>.setObjVal! "proofVerified" (.bool false)
            |>.setObjVal! "theorem" .null
          IO.println annotated.compress
        else
          let field (k : String) : String :=
            ((json.getObjVal? k).bind (·.getStr?)).toOption.getD "?"
          let num (k : String) : String :=
            match (json.getObjVal? k).toOption with
            | some v => v.compress | none => "?"
          IO.println s!"[catalog] CHECK PASSED (hash/structure only; NOT proof verification): \
{num "members"} member(s), {num "unionConsts"} union constants ({field "profile"}\
{if deep then ", deep" else ""})"
          IO.println "[catalog] note: Rust-only manifest/hash/structure check; no cryptographic proof verified and no theorem covers this check (theorem: none)"
          IO.println s!"[catalog] members_root {field "membersRoot"}"
          IO.println s!"[catalog] content_root {field "contentRoot"}"
        return exitOk
      | _ =>
        IO.eprintln "error: catalog check returned non-object JSON summary"
        return exitError
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def runInfo (p : Cli.Parsed) : IO UInt32 := do
  let some ixcArg := p.positionalArg? "ixc"
    | p.printError "error: must specify the .ixc path"
      return exitUsage
  try
    let summary ← rsCatalogInfoFFI (ixcArg.as! String)
    match Lean.Json.parse summary with
    | .ok json => IO.println (if p.hasFlag "json" then json.compress else json.pretty)
    | .error _ => IO.println summary
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def catalogAssembleCmd : Cli.Cmd :=
  withFlags `[Cli|
    assemble VIA runAssemble;
    "Assemble a self-contained fat-profile .ixc directory from piece .ixe files (`-o <out.ixc>`, topo order)"

    FLAGS:
      labels : String; "Comma-separated member labels, one per piece (default: file stems)."
      toolchains : String; "Comma-separated toolchains, one per piece or a single value for all (default: this binary's Lean version)."
      pins : String; "Comma-separated source pins, one per piece or a single value for all (empty entries mean local)."
      deps : String; "Member dependency indices, `member:dep,dep` entries separated by `;` (deps must precede member)."

    ARGS:
      ...pieces : String; "Piece .ixe files, topo order (dependencies first)."
  ] #[
    outFlag "Output .ixc directory (required; manifest written atomically).",
    jsonFlag
  ]

def catalogVerifyCmd : Cli.Cmd :=
  withFlags `[Cli|
    verify VIA runVerify;
    "Run Rust hash/structure check on a self-contained .ixc directory (recomputes members_root and content_root; --deep re-hashes and parses every piece; not a proof verification)"

    FLAGS:
      deep; "Also re-hash every file against the manifest and fully parse each piece load."

    ARGS:
      ixc : String; "Path to the .ixc directory."
  ] #[jsonFlag]

def catalogInfoCmd : Cli.Cmd :=
  withFlags `[Cli|
    info VIA runInfo;
    "Print a .ixc directory's manifest as JSON (members, roots, storage)"

    ARGS:
      ixc : String; "Path to the .ixc directory."
  ] #[jsonFlag]

def runCatalog (p : Cli.Parsed) : IO UInt32 := do
  p.printHelp
  return 0

end Ix.Cli.CatalogCmd

open Ix.Cli.CatalogCmd in
def catalogCmd : Cli.Cmd := `[Cli|
  catalog VIA runCatalog;
  "Assemble, verify, and inspect .ixc catalog manifests over anonymous .ixe pieces"

  SUBCOMMANDS:
    catalogAssembleCmd;
    catalogVerifyCmd;
    catalogInfoCmd
]

end
