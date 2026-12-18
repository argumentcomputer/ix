/-
  `ix margin <export|prove|verify>`: curated 256-constant export tables and
  compact Merkle inclusion proofs fitting Fermat's 262-byte margin note.

  Default path-only wire format (`1`-byte leaf index + `depth × 32`-byte
  siblings): 257 bytes for 256 constants (`depth = 8`, `≤ 262` B).
  Embedded-leaf option (`--embed-leaf`, `1`-byte leaf index + `32`-byte leaf +
  `depth × 32`-byte siblings): 257 bytes for up to 128 constants (`depth = 7`,
  `≤ 262` B), for readers who hold only the theorem statement or a hidden proof
  commitment.
-/
module
public import Cli
public import Ix.Address
public import Ix.AssumptionTree
public import Ix.Claim
public import Ix.Common
public import Ix.IxVM.ClaimHarness
public import Ix.Ixon
public import Ix.Margin
public import Ix.Store
public import Ix.Cli.Compression
public import Ix.Cli.ConstsFile
public import Ix.Cli.NameResolve
public import Ix.Cli.Options
public import Ix.Cli.VerifyCmd
public import Lean.Data.Json

public section

namespace Ix.Cli.MarginCmd

open Lean (Json)
open Ix.Margin
open Ix.Cli.Options

private def addrOfHex! (label : String) (s : String) : IO Address :=
  parseHexAddrIO label s

private def parseCommaTokens (raw : String) : Array String :=
  Ix.Cli.ConstsFile.parseCommaList raw

private def parseConstsFile (path : String) : IO (Array String) :=
  Ix.Cli.ConstsFile.read path

private def loadIxe (path : String) : IO Ixon.Env := do
  let bytes ← IO.FS.readBinFile path
  match Ixon.rsDeEnv bytes with
  | .ok env => pure env
  | .error e => throw <| IO.userError s!"failed to deserialize {path}: {e}"

private def loadTableFile (path : String) : IO MarginTable := do
  let text ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse text)
  IO.ofExcept (MarginTable.fromJson j)

private def resolveNameInEnv (env : Ixon.Env) (token : String) : IO MarginEntry := do
  if let some addr := Address.fromString token then
    unless env.consts.contains addr do
      throw <| IO.userError s!"constant address {addr} is not present in the .ixe environment"
    let name? := (env.getName? addr).map toString
    return { address := addr, name := name? }
  let some addr := Ix.Cli.NameResolve.resolveIxeAddr env token
    | throw <| IO.userError s!"constant '{token}' not found in the .ixe environment"
  return { address := addr, name := some token }

private def entriesFromFlags (p : Cli.Parsed) : IO (Array MarginEntry) := do
  let hasIxe := p.hasFlag "ixe"
  let hasLeaves := p.hasFlag "leaves"
  if hasIxe && hasLeaves then
    throw <| IO.userError "cannot combine --ixe and --leaves"
  if !hasIxe && !hasLeaves then
    throw <| IO.userError "must specify either --ixe <file> or --leaves <hex,...>"
  if hasLeaves then
    if p.hasFlag "consts" || p.hasFlag "consts-file" then
      throw <| IO.userError "--consts / --consts-file require --ixe"
    let toks := parseCommaTokens (p.flag! "leaves" |>.as! String)
    if toks.isEmpty then
      throw <| IO.userError "--leaves must list at least one 64-hex address"
    let mut entries : Array MarginEntry := Array.mkEmpty toks.size
    for tok in toks do
      entries := entries.push { address := ← addrOfHex! "leaf" tok }
    return entries
  let ixePath := p.flag! "ixe" |>.as! String
  let env ← loadIxe ixePath
  let mut selected : Array String := #[]
  if let some c := p.flag? "consts" then
    selected := selected ++ parseCommaTokens (c.as! String)
  if let some cf := p.flag? "consts-file" then
    selected := selected ++ (← parseConstsFile (cf.as! String))
  if !selected.isEmpty then
    let mut entries : Array MarginEntry := Array.mkEmpty selected.size
    for tok in selected do
      entries := entries.push (← resolveNameInEnv env tok)
    return entries
  let addrs := IxVM.ClaimHarness.claimableConsts env
  if addrs.isEmpty then
    throw <| IO.userError s!"{ixePath} has no claimable constants"
  return addrs.map fun a =>
    { address := a, name := (env.getName? a).map toString }

/-- Cryptographically verify the backing `CheckEnv` proof passed to `ix margin verify --proof`
or `ix margin export --proof` (`IX-35`, `R50`, `R51`), forwarding user verify flags (`--ixe`,
`--ixes`, `--backend`, `--aggr-mode`, `--structural-above`) and refusing unverified,
non-`CheckEnv`, or policy-violating proofs fail-closed. -/
private def verifyCheckEnvBackingProof (caller : Cli.Parsed) (input : String) : IO (Address × Address) := do
  let (proofAddr, wrapper) ← Compression.readProofInput input
  let .checkEnv _ root _ := wrapper.claim
    | throw <| IO.userError s!"proof {proofAddr} does not bundle a CheckEnv claim"
  let isShrunk := StarkShrinker.isShrunk wrapper.proof
  let isAggr := wrapper.proof.extract 0 8 == "IXAGGR2\x00".toUTF8
  let isDirect := wrapper.proof.extract 0 8 == "IXAIUR2\x00".toUTF8
  unless isShrunk || isAggr || isDirect do
    throw <| IO.userError s!"proof {proofAddr} has an unsupported envelope for `ix margin --proof` \
      (expected IXAIUR2, IXAGGR2, or IXSTARK6)"
  -- Forward compatible verifier flags from the caller (`--backend`, `--aggr-mode`, `--ixe`, `--ixes`,
  -- `--structural-above`); for aggregate proofs without `--ixe`, pass `--root-only` explicitly.
  let mut cliArgs : List String := if isAggr then ["--aggregate"] else []
  if isAggr && !caller.hasFlag "ixe" then
    cliArgs := cliArgs ++ ["--root-only"]
  if let some b := (caller.flag? "backend").map (·.as! String) then
    cliArgs := cliArgs ++ ["--backend", b]
  if let some m := (caller.flag? "aggr-mode").map (·.as! String) then
    cliArgs := cliArgs ++ ["--aggr-mode", m]
  if let some ixePath := (caller.flag? "ixe").map (·.as! String) then
    if isAggr || isShrunk then
      cliArgs := cliArgs ++ ["--ixe", ixePath]
  if let some ixesPath := (caller.flag? "ixes").map (·.as! String) then
    cliArgs := cliArgs ++ ["--ixes", ixesPath]
  if let some sa := (caller.flag? "structural-above").map (·.as! Nat) then
    cliArgs := cliArgs ++ ["--structural-above", toString sa]
  cliArgs := cliArgs ++ [toString proofAddr]
  let parsed ← match verifyCmd.process cliArgs with
    | .ok (_, p) => pure p
    | .error (_, err) => throw <| IO.userError s!"internal verify parse error for backing CheckEnv proof: {err}"
  BatchVerifier.select parsed
  if isShrunk || isAggr then
    -- Match FormalAggregate.verify's policy check before loading any proving
    -- artifact. Recheck with the selected key and route below.
    let isZk := (StarkShrinker.aiurEnvelopeIsZk wrapper.proof).getD false
    let route : ClaimPolicy.Route := if isShrunk then .compiledCompressed (zk := isZk)
      else .compiledAggregated
    let _ ← ClaimPolicy.admit parsed wrapper.claim (route := route)
  if isShrunk then
    let vctx ← FormalAggregate.verifyContext parsed
    let isZk := (StarkShrinker.aiurEnvelopeIsZk wrapper.proof).getD false
    let stmt ← ClaimPolicy.admit parsed wrapper.claim (route := vctx.route true (zk := isZk))
    let rc ← FormalAggregate.verifyShrunkProofWith parsed proofAddr wrapper stmt (some vctx)
    unless rc == 0 do
      throw <| IO.userError s!"backing shrunk STARK proof {proofAddr} failed verification"
  else if isAggr then
    FormalAiur.checkDevKeysIxvmGuard parsed
    let vctx ← FormalAggregate.verifyContext parsed
    let _ ← ClaimPolicy.admit parsed wrapper.claim (route := vctx.route false)
    FormalAggregate.verifyAggrWrapper vctx wrapper
  else
    let rc ← VerifyCmd.runVerifyCmd parsed
    unless rc == 0 do
      throw <| IO.userError s!"backing IxVM proof {proofAddr} failed verification (must be stored at {proofAddr})"
  return (proofAddr, root)

private def readInclusionBytes (input : String) : IO ByteArray := do
  let path : System.FilePath := input
  if ← path.pathExists then
    return ← IO.FS.readBinFile path
  let trimmed := input.trimAscii.toString
  match bytesOfHex trimmed with
  | some bs => return bs
  | none =>
    throw <| IO.userError s!"inclusion proof '{input}' is neither an existing file nor valid hex"

/-! ## `ix margin export` -/

def runMarginExport (p : Cli.Parsed) : IO UInt32 := do
  try
    let limit := match p.flag? "max" with
      | some f => f.as! Nat
      | none => maxLeaves
    if limit == 0 || limit > maxLeaves then
      throw <| IO.userError s!"--max must be between 1 and {maxLeaves}, got {limit}"
    let entries ← entriesFromFlags p
    let mut table ← match MarginTable.build entries (limit := limit) with
      | .ok t => pure t
      | .error e =>
        throw <| IO.userError
          s!"{e} (curate up to {limit} constants with --consts or --consts-file)"
    if let some rootFlag := p.flag? "root" then
      let expected ← addrOfHex! "root" (rootFlag.as! String)
      if expected != table.root then
        throw <| IO.userError
          s!"exported table root {table.root} does not match expected --root {expected}"
    if let some proofFlag := p.flag? "proof" then
      let (proofAddr, claimRoot) ← verifyCheckEnvBackingProof p (proofFlag.as! String)
      if claimRoot != table.root then
        throw <| IO.userError
          s!"proof {proofAddr} commits to CheckEnv root {claimRoot}, which does not match exported table root {table.root}"
      table := { table with proof := some proofAddr }
    unless p.hasFlag "no-store" do
      let tree ← IO.ofExcept table.assumptionTree
      StoreIO.toIO (Store.writeAt table.root (Ix.AssumptionTree.ser tree))
    let rendered := table.toJson.pretty ++ "\n"
    match p.flag? "out" with
    | some outFlag =>
      let outPath := outFlag.as! String
      writeAtomicString outPath rendered
      let d := table.depth
      let proofBytes := 1 + 32 * d
      if p.hasFlag "json" then
        IO.println (Json.mkObj [
          ("ok", Json.bool true),
          ("entries", Lean.toJson table.entries.size),
          ("depth", Lean.toJson d),
          ("proofBytes", Lean.toJson proofBytes),
          ("root", Json.str (toString table.root)),
          ("out", Json.str outPath)
        ]).compress
      else
        IO.println s!"ok: exported margin table ({table.entries.size} constants, depth {d}, proof {proofBytes} B <= {fermatMarginBudget} B, root {table.root}) -> {outPath}"
    | none =>
      IO.print rendered
    return exitOk
  catch err =>
    IO.eprintln s!"margin export: {err}"
    return exitError

def marginExportCmd : Cli.Cmd :=
  withFlags `[Cli|
    "export" VIA runMarginExport;
    "Curate and export a canonical table of up to 256 constants (257 B inclusion proofs <= 262 B Fermat margin budget; use --max 128 for embedded-leaf proofs)."

    FLAGS:
      ixe : String; "Path to a serialized `.ixe` environment."
      consts : String; "Comma-separated Lean constant names or 64-hex addresses to select from `--ixe`."
      "consts-file" : String; "Path to a newline-delimited list of constant names or 64-hex addresses (`#` comments ignored)."
      leaves : String; "Comma-separated 64-hex leaf addresses (direct mode, without `--ixe`)."
      max : Nat; "Maximum table size (1..256, default 256; use 128 for `--embed-leaf`)."
      root : String; "Assert that the exported canonical Merkle root equals this 64-hex root."
      proof : String; "Cryptographically verify and bind a backing CheckEnv proof (64-hex store address or proof file) into the exported table."
      backend : String; "IxVM backend used when verifying `--proof`: `ixvm-c` (default) or `ixvm-a`."
      "aggr-mode" : String; "Aggregation mode used when verifying an aggregate `--proof`: `fixed` or `dynamic`."
      "no-store"; "Do not persist the canonical Ix.AssumptionTree into the store."
  ] #[
    outFlag "Write the canonical JSON export table to this path (default: stdout).",
    jsonFlag
  ]

/-! ## `ix margin prove` -/

def runMarginProve (p : Cli.Parsed) : IO UInt32 := do
  try
    let some targetArg := p.positionalArg? "target"
      | p.printError "error: must specify <target> (64-hex address or constant name)"; return exitUsage
    let targetStr := targetArg.as! String
    let table ← match p.flag? "table" with
      | some tf =>
        if p.hasFlag "ixe" || p.hasFlag "leaves" || p.hasFlag "consts" || p.hasFlag "consts-file" then
          throw <| IO.userError "cannot combine --table with --ixe, --leaves, --consts, or --consts-file"
        loadTableFile (tf.as! String)
      | none =>
        let entries ← entriesFromFlags p
        IO.ofExcept (MarginTable.build entries)
    let targetAddr ← IO.ofExcept (table.resolveTarget targetStr)
    let embed := p.hasFlag "embed-leaf"
    let (wire, idx, depth) ← if embed then do
      let proof ← IO.ofExcept (table.proveEmbedded targetAddr)
      let bytes ← IO.ofExcept proof.ser
      pure (bytes, proof.index.toNat, proof.depth)
    else do
      let proof ← IO.ofExcept (table.prove targetAddr)
      let bytes ← IO.ofExcept proof.ser
      pure (bytes, proof.index.toNat, proof.depth)
    if wire.size > fermatMarginBudget then
      throw <| IO.userError
        s!"internal error: proof wire size {wire.size} B exceeds {fermatMarginBudget} B margin budget"
    let mode := if embed then "embedded-leaf" else "path-only"
    match p.flag? "out" with
    | some outFlag =>
      let outPath := outFlag.as! String
      writeAtomic outPath wire
      if p.hasFlag "json" then
        IO.println (Json.mkObj [
          ("ok", Json.bool true),
          ("mode", Json.str mode),
          ("bytes", Lean.toJson wire.size),
          ("index", Lean.toJson idx),
          ("depth", Lean.toJson depth),
          ("leaf", Json.str (toString targetAddr)),
          ("root", Json.str (toString table.root)),
          ("out", Json.str outPath)
        ]).compress
      else
        IO.println s!"ok: wrote {mode} margin inclusion proof ({wire.size} B <= {fermatMarginBudget} B, index={idx}, depth={depth}, leaf={targetAddr}, root={table.root}) -> {outPath}"
    | none =>
      if p.hasFlag "json" then
        IO.println (Json.mkObj [
          ("ok", Json.bool true),
          ("mode", Json.str mode),
          ("bytes", Lean.toJson wire.size),
          ("index", Lean.toJson idx),
          ("depth", Lean.toJson depth),
          ("leaf", Json.str (toString targetAddr)),
          ("root", Json.str (toString table.root)),
          ("hex", Json.str (hexOfBytes wire))
        ]).compress
      else
        IO.println (hexOfBytes wire)
    return exitOk
  catch err =>
    IO.eprintln s!"margin prove: {err}"
    return exitError

def marginProveCmd : Cli.Cmd :=
  withFlags `[Cli|
    prove VIA runMarginProve;
    "Generate a compact canonical Merkle inclusion proof (257 B for 256 constants; <= 262 B; --embed-leaf for <= 128 constants)."

    FLAGS:
      table : String; "Path to a margin export table JSON produced by `ix margin export`."
      ixe : String; "Path to a serialized `.ixe` environment (alternative to `--table`)."
      consts : String; "Comma-separated constant names or 64-hex addresses (with `--ixe`)."
      "consts-file" : String; "File of constant names or 64-hex addresses (with `--ixe`)."
      leaves : String; "Comma-separated 64-hex leaf addresses (alternative to `--table` / `--ixe`)."
      "embed-leaf"; "Embed the 32-byte leaf address in the proof (supports up to 128 constants, depth <= 7, <= 257 B)."

    ARGS:
      target : String; "Constant to prove included (64-hex address or Lean constant name in the table)."
  ] #[
    outFlag "Write raw binary inclusion proof bytes to this file (default: print hex to stdout).",
    jsonFlag
  ]

/-! ## `ix margin verify` -/

def runMarginVerify (p : Cli.Parsed) : IO UInt32 := do
  try
    let some incArg := p.positionalArg? "inclusion"
      | throw <| IO.userError "must specify <inclusion> (binary proof file path or hex string)"
    let table? ← match p.flag? "table" with
      | some tf => some <$> loadTableFile (tf.as! String)
      | none => pure none
    let (root, proofVerified) ← match p.flag? "root", p.flag? "proof", table? with
      | some rf, _, _ =>
        let r ← addrOfHex! "root" (rf.as! String)
        let mut verified := false
        if let some pf := p.flag? "proof" then
          let (proofAddr, claimRoot) ← verifyCheckEnvBackingProof p (pf.as! String)
          if claimRoot != r then
            throw <| IO.userError
              s!"proof {proofAddr} commits to root {claimRoot}, mismatching --root {r}"
          verified := true
        if let some t := table? then
          if t.root != r then
            throw <| IO.userError
              s!"table root {t.root} mismatches --root {r}"
        pure (r, verified)
      | none, some pf, _ =>
        let (proofAddr, claimRoot) ← verifyCheckEnvBackingProof p (pf.as! String)
        if let some t := table? then
          if t.root != claimRoot then
            throw <| IO.userError
              s!"table root {t.root} mismatches proof {proofAddr} root {claimRoot}"
        pure (claimRoot, true)
      | none, none, some t => pure (t.root, false)
      | none, none, none =>
        throw <| IO.userError "must specify --root <64-hex>, --proof <agg-proof>, or --table <json>"
    unless proofVerified do
      IO.eprintln s!"warning: Merkle inclusion checked against UNAUTHENTICATED root {root} \
        (no CheckEnv proof verified; exiting {exitUnauthenticatedRoot}; pass --proof <proof> to \
        cryptographically verify the backing CheckEnv proof)"
    let explicitLeaf? ← match p.flag? "leaf", p.flag? "const" with
      | some _, some _ =>
        throw <| IO.userError "cannot combine --leaf and --const"
      | some lf, none => some <$> addrOfHex! "leaf" (lf.as! String)
      | none, some cf =>
        let cname := cf.as! String
        match table?, p.flag? "ixe" with
        | some _, some _ =>
          throw <| IO.userError "cannot combine --table and --ixe when resolving --const"
        | some t, none =>
          let src := (p.flag? "table").map (·.as! String) |>.getD "<table JSON>"
          IO.eprintln s!"note: name {cname} taken from {src}, not authenticated (inclusion proofs bind the anonymous leaf address only)"
          some <$> IO.ofExcept (t.resolveTarget cname)
        | none, some ixeFlag =>
          let ixePath := ixeFlag.as! String
          IO.eprintln s!"note: name {cname} taken from {ixePath}, not authenticated (inclusion proofs bind the anonymous leaf address only)"
          let env ← loadIxe ixePath
          let entry ← resolveNameInEnv env cname
          pure (some entry.address)
        | none, none =>
          throw <| IO.userError "--const requires --table or --ixe to resolve the constant name"
      | none, none => pure none
    let bytes ← readInclusionBytes (incArg.as! String)
    if p.hasFlag "embed-leaf" then
      let proof ← IO.ofExcept (MarginEmbeddedProof.de bytes)
      if let some expectedLeaf := explicitLeaf? then
        if proof.leaf != expectedLeaf then
          throw <| IO.userError
            s!"embedded leaf {proof.leaf} does not match expected leaf {expectedLeaf}"
      unless proof.verify root do
        throw <| IO.userError
          s!"embedded-leaf margin inclusion proof failed verification for leaf {proof.leaf} against root {root}"
      if p.hasFlag "json" then
        IO.println (Json.mkObj [
          ("ok", Json.bool proofVerified),
          ("inclusionMatched", Json.bool true),
          ("mode", Json.str "embedded-leaf"),
          ("bytes", Lean.toJson bytes.size),
          ("index", Lean.toJson proof.index.toNat),
          ("depth", Lean.toJson proof.depth),
          ("leaf", Json.str (toString proof.leaf)),
          ("root", Json.str (toString root)),
          ("proofVerified", Json.bool proofVerified)
        ]).compress
      else if proofVerified then
        IO.println s!"ok: verified embedded-leaf margin inclusion proof ({bytes.size} B <= {fermatMarginBudget} B, index={proof.index.toNat}, depth={proof.depth}, leaf={proof.leaf}, root={root}, backing CheckEnv proof verified)"
      else
        IO.println s!"[margin] inclusion-only (UNAUTHENTICATED ROOT — no CheckEnv proof verified): embedded-leaf ({bytes.size} B <= {fermatMarginBudget} B, index={proof.index.toNat}, depth={proof.depth}, leaf={proof.leaf}, root={root})"
      return if proofVerified then exitOk else exitUnauthenticatedRoot
    else
      let some leaf := explicitLeaf?
        | throw <| IO.userError "must specify --leaf <64-hex> or --const <name> (or pass --embed-leaf for an embedded-leaf proof)"
      let proof ← IO.ofExcept (MarginProof.de bytes)
      unless proof.verify root leaf do
        throw <| IO.userError
          s!"margin inclusion proof failed verification for leaf {leaf} against root {root}"
      if p.hasFlag "json" then
        IO.println (Json.mkObj [
          ("ok", Json.bool proofVerified),
          ("inclusionMatched", Json.bool true),
          ("mode", Json.str "path-only"),
          ("bytes", Lean.toJson bytes.size),
          ("index", Lean.toJson proof.index.toNat),
          ("depth", Lean.toJson proof.depth),
          ("leaf", Json.str (toString leaf)),
          ("root", Json.str (toString root)),
          ("proofVerified", Json.bool proofVerified)
        ]).compress
      else if proofVerified then
        IO.println s!"ok: verified margin inclusion proof ({bytes.size} B <= {fermatMarginBudget} B, index={proof.index.toNat}, depth={proof.depth}, leaf={leaf}, root={root}, backing CheckEnv proof verified)"
      else
        IO.println s!"[margin] inclusion-only (UNAUTHENTICATED ROOT — no CheckEnv proof verified): path-only ({bytes.size} B <= {fermatMarginBudget} B, index={proof.index.toNat}, depth={proof.depth}, leaf={leaf}, root={root})"
      return if proofVerified then exitOk else exitUnauthenticatedRoot
  catch err =>
    IO.eprintln s!"margin verify: {err}"
    return exitError

def marginVerifyCmd : Cli.Cmd :=
  withFlags `[Cli|
    verify VIA runMarginVerify;
    "Verify a compact canonical Merkle inclusion proof (binary file or hex string) against a committed root, CheckEnv proof, or validated margin table."

    FLAGS:
      root : String; "Trusted 64-hex canonical Merkle root."
      proof : String; "Verify the backing CheckEnv proof and use its root. Accepts a store address or an aggregate or compact proof file. Direct proofs must be stored."
      table : String; "Validated margin export table JSON (supplies root if --root omitted, and resolves --const)."
      leaf : String; "64-hex constant address being proved included (required unless --const or --embed-leaf is given)."
      const : String; "Lean constant name to resolve to a 64-hex leaf via --table or --ixe."
      ixe : String; "Path to `.ixe` environment used to resolve `--const` (and forwarded to `--proof` verification)."
      ixes : String; "Optional `.ixes` manifest forwarded to aggregate `--proof` verification."
      backend : String; "IxVM backend forwarded to `--proof` verification (`ixvm-c` default or `ixvm-a`)."
      "aggr-mode" : String; "Aggregation mode forwarded to aggregate `--proof` verification (`fixed` or `dynamic`)."
      "structural-above" : Nat; "Structural join threshold forwarded to aggregate `--proof --ixes` verification."
      "embed-leaf"; "Decode and verify a 128-constant embedded-leaf proof ([index:1B][leaf:32B][siblings:depth*32B], depth <= 7, <= 257 B)."

    ARGS:
      inclusion : String; "Compact binary inclusion proof file path or hex-encoded proof bytes."
  ] #[jsonFlag]

/-! ## Top-level `ix margin` -/

def runMargin (p : Cli.Parsed) : IO UInt32 := do
  p.printHelp
  return 0

end Ix.Cli.MarginCmd

open Ix.Cli.MarginCmd in
def marginCmd : Cli.Cmd := `[Cli|
  margin VIA runMargin;
  "Curate 256-constant export tables and generate/verify compact Merkle inclusion proofs (257 B for 256 constants, fitting Fermat's 262-byte margin note; 257 B for 128 constants with --embed-leaf)."

  SUBCOMMANDS:
    marginExportCmd;
    marginProveCmd;
    marginVerifyCmd
]

end
