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
public import Ix.Diagnostics.Report
public import Ix.TagRegistry

set_option autoImplicit false

public section

namespace Ix.Cli.MarginCmd

open Ix.Margin
open Ix.Cli.Options

/-- Exit status when a Merkle inclusion proof matches the supplied `--root` or
`--table`, but no `--proof` was verified to cryptographically authenticate that
root. Distinct from success (`0`), verification/runtime failure (`1`), usage
error (`2`), rejection (`3`), partial (`4`), and conditional (`5`). -/
def exitUnauthenticated : UInt32 := 6

/-- Names of `ix verify`-specific flags (beyond the shared `Ix.Cli.Options`
groups) accepted alongside `--proof` and forwarded into `verifyCmd`. -/
private def backingVerifySpecificFlagNames : Array String := #[
  "ixvm-vk",
  "aggr-vk",
  "qrom64",
  "ixes",
  "shard",
  "structural-above",
  "binding-proof",
  "require-theorem"
]

private def devBackingVerifySpecificFlagNames : Array String :=
  backingVerifySpecificFlagNames.push "rust-verifier"

/-- Shared `ix verify` flags accepted by `ix margin export` and `ix margin verify`
when `--proof` is supplied. Preserves `ix verify`'s fail-closed defaults and
excludes dev-only flags (`--dev-keys`, `--allow-uncertified-ixvm`, `--rust-verifier`,
which live on `ix dev margin`), flags inapplicable to `CheckEnv` backing proofs
(`--partition-only`, `--aggregate`, `--ixc`, `ix dev verify --record`, `--dynamic-claim`,
`--elab-proof`, `--allow-{eval,reveal,contains,binding,elab,dynamic,linked}-*`), and legacy
pairing flags. -/
private def backingProofVerifyFlags : Array Cli.Flag :=
  verifyCmd.meta.flags.filter (fun f => backingVerifySpecificFlagNames.contains f.longName) ++
    ixvmBackendFlags ++
    aggrBackendFlags ++
    verifierArtifactFlags ++
    claimPolicyBaseFlags

private def devBackingProofVerifyFlags : Array Cli.Flag :=
  devVerifyCmd.meta.flags.filter (fun f => devBackingVerifySpecificFlagNames.contains f.longName) ++
    ixvmBackendFlags ++
    ixvmDevFlags ++
    aggrBackendFlags ++
    verifierArtifactFlags ++
    outerVerifyFlags ++
    claimPolicyBaseFlags

private def isBackingVerifyFlag (name : String) : Bool :=
  devBackingProofVerifyFlags.any (·.longName == name)

private def isForwardedVerifyFlag (name : String) : Bool :=
  name == "ixe" || isBackingVerifyFlag name

private def rejectBackingVerifyFlagsWithoutProof (p : Cli.Parsed) : IO Unit := do
  for pf in p.flags do
    if isBackingVerifyFlag pf.flag.longName then
      throw <| IO.userError s!"--{pf.flag.longName} requires --proof"

private def outerOnlyFlagNames : Array String := #[
  "outer-vk", "outer-vk-digest", "outer-meta", "outer-meta-digest"
]

private def addrOfHex! (label : String) (s : String) : IO Address :=
  parseHexAddrIO label s

private def parseCommaTokens (raw : String) : Array String :=
  Ix.Cli.ConstsFile.parseCommaList raw

private def parseConstsFile (path : String) : IO (Array String) :=
  Ix.Cli.ConstsFile.read path

/-- Load a `.ixe` environment in pure Lean using `Ixon.deEnvVerifiedLazy` (the
same verified prefix/tail checks as `Ixon.deEnvVerifiedForVerify`, plus §4/§5
name-table verification, which `deEnvVerifiedForVerify` omits because it leaves
`names`, `named`, and `addrToName` empty). -/
private def loadIxe (path : String) : IO Ixon.LazyEnvParts := do
  let bytes ← IO.FS.readBinFile path
  match Ixon.deEnvVerifiedLazy bytes with
  | .ok parts => pure parts
  | .error e => throw <| IO.userError s!"failed to deserialize {path}: {e}"

/-! ## Canonical Binary `IxON` (`E9 0F 00 06 03`) `MarginTable` Codec (Zero JSON) -/

/-- Mandatory byte-4 `ToolReportKind.marginReport` tag inside `0xE9 0x0F 0x00 0x06`
identifying a `MarginTable` payload (replaces legacy colliding `'M' = 0x4D`). -/
def marginTableMsgTag : UInt8 := Ix.Diagnostics.ToolReportKind.marginReport.toTag -- 0x03

/-- Encode a `MarginTable` as canonical binary `IxON` (`[0xE9, 0x0F, 0x00, 0x06, 0x03]`). -/
def encodeMarginTableIxon (table : MarginTable) : ByteArray :=
  let hdr := Ix.TagRegistry.encodeHeader .toolReport Ix.IxVersion.current
  let body := Ixon.runPut do
    Ixon.putU8 marginTableMsgTag
    Ixon.putU8 table.version.toUInt8
    Ixon.putBytes table.root.hash
    Ix.Claim.putOptAddr table.proof
    Ixon.putTagN 0 0 table.entries.size.toUInt64
    for e in table.entries do
      Ixon.putBytes e.address.hash
      match e.name with
      | none => Ixon.putU8 0
      | some nm =>
        let bs := nm.toUTF8
        Ixon.putU8 1
        Ixon.putTagN 0 0 bs.size.toUInt64
        Ixon.putBytes bs
  hdr ++ body

/-- Decode and strictly validate a canonical binary `IxON` `E9 0F 00 06 03` `MarginTable`,
recomputing its canonical Merkle root via `MarginTable.build` so tampered roots,
wrong byte-4 `ToolReportKind` tags (incl. legacy `0x4D` and `0x52`), unsorted/duplicate
entries, invalid versions, and trailing bytes fail closed. -/
def decodeMarginTableIxon (bytes : ByteArray) : Except String MarginTable := do
  if bytes.size < 5 then
    throw "MarginTable: truncated E9 0F header"
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false)
      (maxMinor? := some Ix.IxVersion.current.minor) with
  | .error e => throw s!"MarginTable: invalid E9 0F header: {repr e}"
  | .ok h =>
    if h.tag != .toolReport then
      throw s!"MarginTable: expected ToolReport E9 0F, got {repr h.tag}"
    if bytes[4]! != marginTableMsgTag then
      throw s!"MarginTable: expected ToolReportKind.marginReport (0x03), got {bytes[4]!}"
    let payload := bytes.extract 5 bytes.size
    let (ver, claimedRoot, proof?, entries) ← Ixon.runGetExact (do
      let ver ← Ixon.getU8
      let rootBs ← Ixon.getBytes 64
      let proof? ← Ix.Claim.getOptAddr
      let count := (← Ixon.getTagN 0).value.toNat
      if count == 0 || count > maxLeaves then
        throw s!"MarginTable: entry count {count} out of range 1..{maxLeaves}"
      let mut es : Array MarginEntry := Array.mkEmpty count
      for _ in [0:count] do
        let addrBs ← Ixon.getBytes 64
        let hasName ← Ixon.getU8
        let name ← match hasName with
          | 0 => pure none
          | 1 =>
            let len := (← Ixon.getTagN 0).value.toNat
            let bs ← Ixon.getBytes len
            if hv : bs.IsValidUTF8 then pure (some (String.fromUTF8 bs hv))
            else throw "MarginTable: invalid UTF-8 entry name"
          | b => throw s!"MarginTable: invalid option byte {b}"
        es := es.push { address := ⟨addrBs⟩, name }
      pure (ver, (⟨rootBs⟩ : Address), proof?, es)) payload
    if ver != 1 then
      throw s!"MarginTable: unsupported version {ver} (expected 1)"
    let rebuilt ← MarginTable.build entries (proof? := proof?)
    if rebuilt.root != claimedRoot then
      throw s!"MarginTable: root mismatch (claimed {claimedRoot}, computed {rebuilt.root})"
    return rebuilt

-- Compile-time byte-4 discriminator invariant (cross-variant decoder tests live in `Tests/Ix/Margin.lean` and `Tests/Ix/ToolReportTests.lean`).
example : marginTableMsgTag = 0x03 := Ix.Diagnostics.ToolReportKind.toTag_marginReport
example : marginTableMsgTag ≠ 0x4D := by
  rw [show marginTableMsgTag = 0x03 from Ix.Diagnostics.ToolReportKind.toTag_marginReport]
  decide

private def loadTableFile (path : String) : IO MarginTable := do
  let bytes ← IO.FS.readBinFile path
  IO.ofExcept (decodeMarginTableIxon bytes)

private def resolveNameInEnv (parts : Ixon.LazyEnvParts) (token : String) : IO MarginEntry := do
  if let some addr := Address.fromString token then
    unless parts.env.consts.contains addr do
      throw <| IO.userError s!"constant address {addr} is not present in the .ixe environment"
    let name? := (parts.env.getName? addr).map toString
    return { address := addr, name := name? }
  let parsed := Ix.Name.fromLeanName (Ix.Cli.NameResolve.parseName token)
  let addr? :=
    match parts.rowIdx.get? parsed with
    | some i => parts.namedRows[i]?.map (·.addr)
    | none =>
      (parts.namedRows.find? fun row =>
        toString (Ix.Cli.NameResolve.ixNameToLeanName row.name) == token).map (·.addr)
  let some addr := addr?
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
  let parts ← loadIxe ixePath
  let mut selected : Array String := #[]
  if let some c := p.flag? "consts" then
    selected := selected ++ parseCommaTokens (c.as! String)
  if let some cf := p.flag? "consts-file" then
    selected := selected ++ (← parseConstsFile (cf.as! String))
  if !selected.isEmpty then
    let mut entries : Array MarginEntry := Array.mkEmpty selected.size
    for tok in selected do
      entries := entries.push (← resolveNameInEnv parts tok)
    return entries
  let addrs := IxVM.ClaimHarness.claimableConsts parts.env
  if addrs.isEmpty then
    throw <| IO.userError s!"{ixePath} has no claimable constants"
  return addrs.map fun a =>
    { address := a, name := (parts.env.getName? a).map toString }

private def forwardVerifyArgs (p : Cli.Parsed) (isAggr : Bool) (proofAddr : Address) : List String := Id.run do
  let mut args : Array String := #[]
  for pf in p.flags do
    if isForwardedVerifyFlag pf.flag.longName then
      if pf.flag.isParamless then
        args := args.push s!"--{pf.flag.longName}"
      else
        args := args.push s!"--{pf.flag.longName}={pf.value}"
  if isAggr then
    args := args.push "--aggregate"
  args := args.push (toString proofAddr)
  return args.toList

/-- Cryptographically verify the backing `CheckEnv` proof passed via `--proof`
to `ix margin export` or `ix margin verify` (`IX-35`), forwarding caller
verification flags and refusing unverified, non-`CheckEnv`, or policy-violating
proofs fail-closed. -/
private def verifyCheckEnvBackingProof (p : Cli.Parsed) (input : String)
    (devMode : Bool := false) (hooks : BatchVerifier.Hooks := {}) : IO (Address × Address) := do
  let (proofAddr, wrapper) ← Compression.readProofInput input
  let .checkEnv _ root _ := wrapper.claim
    | throw <| IO.userError s!"proof {proofAddr} does not bundle a CheckEnv claim"
  let isShrunk := StarkShrinker.isShrunk wrapper.proof
  let isAggr := wrapper.proof.extract 0 8 == "IXAGGR2\x00".toUTF8
  let isDirect := wrapper.proof.extract 0 8 == "IXAIUR2\x00".toUTF8
  unless isShrunk || isAggr || isDirect do
    throw <| IO.userError s!"proof {proofAddr} has an unsupported envelope for `--proof` \
      (expected IXAIUR2, IXAGGR2, or IXSTARK6)"
  -- Aggregate and compact files are verified from the already decoded bytes.
  -- The direct verifier rechecks the content address in the store.
  let cliArgs := forwardVerifyArgs p isAggr proofAddr
  let verifyTarget := if devMode then devVerifyCmd else verifyCmd
  let parsed ← match verifyTarget.parse cliArgs with
    | .ok (_, parsed) => pure parsed
    | .error err =>
      throw <| IO.userError s!"internal verify parse error for backing CheckEnv proof: {err.kind.msg}"
  unless isShrunk do
    for flag in outerOnlyFlagNames do
      if parsed.hasFlag flag then
        throw <| IO.userError s!"--{flag} applies only to lean-tiling2-v1 IXSTARK6 v3 envelopes"
  if isDirect then
    let rc ← if devMode then VerifyCmd.runDevVerifyCmdWith hooks parsed
             else VerifyCmd.runVerifyCmdWith hooks parsed
    unless rc == 0 do
      throw <| IO.userError s!"backing IxVM proof {proofAddr} failed verification \
        (see verify error above; direct proofs must be stored at {proofAddr})"
    return (proofAddr, root)
  FormalAiur.rejectIxvmACompiledConflict parsed
  FormalAiur.rejectVerifyEnvVars parsed
  let _ ← IO.ofExcept (ClaimPolicy.ofParsedChecked parsed)
  let vcfg := BatchVerifier.Config.select parsed hooks
  if parsed.hasFlag BatchVerifier.qrom64Flag && parsed.hasFlag BatchVerifier.rustFlag then
    throw <| IO.userError s!"--{BatchVerifier.qrom64Flag} cannot be combined with \
      --{BatchVerifier.rustFlag} (--{BatchVerifier.qrom64Flag} requires Lean verifier \
      64.0-bit QROM log-degree caps)"
  if parsed.hasFlag BatchVerifier.qrom64Flag then
    for flag in #["dev-keys", "allow-uncertified-ixvm"] do
      if parsed.hasFlag flag then
        throw <| IO.userError s!"--{BatchVerifier.qrom64Flag} cannot be combined with --{flag} \
          (--{BatchVerifier.qrom64Flag} requires certified production keys and parameters)"
  if parsed.hasFlag BatchVerifier.rustFlag && (parsed.hasFlag "ixvm-vk" || parsed.hasFlag "aggr-vk") then
    throw <| IO.userError s!"--{BatchVerifier.rustFlag} cannot be combined with --ixvm-vk or \
      --aggr-vk (the pure-Lean production path runs no Rust verifier)"
  if parsed.hasFlag "shard" then
    throw <| IO.userError "--shard is not used when verifying an aggregation or shrunk proof root"
  if parsed.hasFlag "binding-proof" then
    throw <| IO.userError "--binding-proof is not used when verifying an aggregation or shrunk proof \
      root: the aggregation discharges the binding when it is proved (ix aggregate --binding-proof)"
  let compiledMode := FormalAiur.compiledIxvmSelected parsed
  if parsed.hasFlag "dev-keys" then
    if isShrunk then
      IO.eprintln StarkShrinker.devKeysWarning
    if (← FormalAiur.devKeysForIxvm parsed) && compiledMode then
      IO.eprintln "WARNING: --dev-keys: compiled IxVM (IxVM-C) artifact and verifying key pins \
        are not enforced against tools/formal-aiur.keys; not production-secure"
  let (expected, tableEnvs) ← FormalAggregate.expectedClaimForVerify parsed
  unless expected.all (· == wrapper.claim) do
    throw <| IO.userError s!"backing CheckEnv proof {proofAddr} does not match the requested environment/manifest"
  -- Match FormalAggregate.verify's policy check before loading any proving
  -- artifact. Recheck with the selected key and route below.
  let isZk := (StarkShrinker.aiurEnvelopeIsZk wrapper.proof).getD false
  let devKeysOuter := parsed.hasFlag "dev-keys" && isShrunk
  let prelimRoute : ClaimPolicy.Route :=
    if compiledMode then
      if isShrunk then .compiledCompressed (zk := isZk) (devKeysOuter := devKeysOuter)
      else .compiledAggregated
    else
      if isShrunk then .compressed (devKeysOuter := devKeysOuter) else .aggregate
  let _ ← ClaimPolicy.admit parsed wrapper.claim (envs := pure tableEnvs) (route := prelimRoute)
    (vcfg := vcfg)
  if isShrunk then
    let vctx ← FormalAggregate.verifyContext parsed vcfg
    let stmt ← ClaimPolicy.admit parsed wrapper.claim (envs := pure tableEnvs)
      (route := vctx.route true (zk := isZk) (devKeysOuter := devKeysOuter)) (vcfg := vcfg)
    let rc ← FormalAggregate.verifyShrunkProofWith parsed proofAddr wrapper stmt (some vctx)
    unless rc == 0 do
      throw <| IO.userError s!"backing shrunk STARK proof {proofAddr} failed verification"
  else
    FormalAiur.checkDevKeysIxvmGuard parsed
    let vctx ← FormalAggregate.verifyContext parsed vcfg
    let _ ← ClaimPolicy.admit parsed wrapper.claim (envs := pure tableEnvs)
      (route := vctx.route false) (vcfg := vcfg)
    FormalAggregate.verifyAggrWrapper vctx wrapper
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

private def runMarginExportCore (devMode : Bool) (p : Cli.Parsed)
    (hooks : BatchVerifier.Hooks := {}) : IO UInt32 := do
  try
    unless p.hasFlag "proof" do
      rejectBackingVerifyFlagsWithoutProof p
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
        (devMode := devMode) (hooks := hooks)
      if claimRoot != table.root then
        throw <| IO.userError
          s!"proof {proofAddr} commits to CheckEnv root {claimRoot}, which does not match exported table root {table.root}"
      table := { table with proof := some proofAddr }
    unless p.hasFlag "no-store" do
      let tree ← IO.ofExcept table.assumptionTree
      StoreIO.toIO (Store.writeAt table.root (Ix.AssumptionTree.ser tree))
    let wire := encodeMarginTableIxon table
    match p.flag? "out" with
    | some outFlag =>
      let outPath := outFlag.as! String
      writeAtomic outPath wire
      let d := table.depth
      let proofBytes := 1 + 32 * d
      IO.println s!"ok: exported margin table ({table.entries.size} constants, depth {d}, proof {proofBytes} B <= {fermatMarginBudget} B, root {table.root}) -> {outPath}"
    | none =>
      IO.println (hexOfBytes wire)
    return exitOk
  catch err =>
    IO.eprintln s!"margin export: {err}"
    return exitError

def runMarginExportWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed) : IO UInt32 :=
  runMarginExportCore false p hooks

def runDevMarginExportWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed) : IO UInt32 :=
  runMarginExportCore true p hooks

def runMarginExport (p : Cli.Parsed) : IO UInt32 :=
  runMarginExportWith {} p

def runDevMarginExport (p : Cli.Parsed) : IO UInt32 :=
  runDevMarginExportWith {} p

def marginExportCmdWith (hooks : BatchVerifier.Hooks) : Cli.Cmd :=
  let handler := runMarginExportWith hooks
  withFlags `[Cli|
    "export" VIA handler;
    "Curate and export a canonical table of up to 256 constants (257 B inclusion proofs <= 262 B Fermat margin budget; use --max 128 for embedded-leaf proofs)."

    FLAGS:
      ixe : String; "Path to a serialized `.ixe` environment (also forwarded to bind `--proof` when supplied; direct `IXAIUR2` proofs also require `--ixes`)."
      consts : String; "Comma-separated Lean constant names or 64-hex addresses to select from `--ixe`."
      "consts-file" : String; "Path to a newline-delimited list of constant names or 64-hex addresses (`#` comments ignored)."
      leaves : String; "Comma-separated 64-hex leaf addresses (direct mode, without `--ixe`)."
      max : Nat; "Maximum table size (1..256, default 256; use 128 for `--embed-leaf`)."
      root : String; "Assert that the exported canonical Merkle root equals this 64-hex root."
      proof : String; "Verify and bind the table to a backing CheckEnv proof (64-hex store address, or aggregate/compact proof file; direct proofs must be stored; fails closed if verification fails)."
      "no-store"; "Do not persist the canonical Ix.AssumptionTree into the store."
  ] (#[
    outFlag "Write the canonical JSON export table to this path (default: stdout).",
    jsonFlag
  ] ++ backingProofVerifyFlags)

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
      IO.println s!"ok: wrote {mode} margin inclusion proof ({wire.size} B <= {fermatMarginBudget} B, index={idx}, depth={depth}, leaf={targetAddr}, root={table.root}) -> {outPath}"
    | none =>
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
      table : String; "Path to a margin export table IxON E9 0F produced by `ix margin export`."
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

private def reportMarginVerify (_asJson proofVerified : Bool) (mode : String)
    (byteCount idx depth : Nat) (leaf root : Address) : IO UInt32 := do
  let kind := if mode == "embedded-leaf" then "embedded-leaf margin inclusion" else "margin inclusion"
  if proofVerified then
    IO.println s!"ok: verified {kind} proof ({byteCount} B <= {fermatMarginBudget} B, index={idx}, depth={depth}, leaf={leaf}, root={root})"
  else
    IO.println s!"unauthenticated: {kind} matches unverified root (not backed by a verified proof; {byteCount} B <= {fermatMarginBudget} B, index={idx}, depth={depth}, leaf={leaf}, root={root})"
  return if proofVerified then exitOk else exitUnauthenticated

private def runMarginVerifyCore (devMode : Bool) (p : Cli.Parsed)
    (hooks : BatchVerifier.Hooks := {}) : IO UInt32 := do
  try
    let some incArg := p.positionalArg? "inclusion"
      | throw <| IO.userError "must specify <inclusion> (binary proof file path or hex string)"
    unless p.hasFlag "proof" do
      rejectBackingVerifyFlagsWithoutProof p
    let table? ← match p.flag? "table" with
      | some tf => some <$> loadTableFile (tf.as! String)
      | none => pure none
    let (root, proofVerified) ← match p.flag? "root", p.flag? "proof", table? with
      | some rf, _, _ =>
        let r ← addrOfHex! "root" (rf.as! String)
        let mut verified := false
        if let some pf := p.flag? "proof" then
          let (proofAddr, claimRoot) ← verifyCheckEnvBackingProof p (pf.as! String)
            (devMode := devMode) (hooks := hooks)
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
        let (proofAddr, claimRoot) ← verifyCheckEnvBackingProof p (pf.as! String) (devMode := devMode)
        if let some t := table? then
          if t.root != claimRoot then
            throw <| IO.userError
              s!"table root {t.root} mismatches proof {proofAddr} root {claimRoot}"
        pure (claimRoot, true)
      | none, none, some t => pure (t.root, false)
      | none, none, none =>
        throw <| IO.userError "must specify --root <64-hex>, --proof <proof>, or --table <ixon>"
    unless proofVerified do
      IO.eprintln s!"warning: unauthenticated Merkle inclusion check against unverified root {root} \
        (not backed by a verified proof; pass --proof <proof> to cryptographically verify \
        the backing CheckEnv proof)"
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
          let src := (p.flag? "table").map (·.as! String) |>.getD "<table IxON>"
          IO.eprintln s!"note: name {cname} taken from {src}, not authenticated (inclusion proofs bind the anonymous leaf address only)"
          some <$> IO.ofExcept (t.resolveTarget cname)
        | none, some ixeFlag =>
          let ixePath := ixeFlag.as! String
          IO.eprintln s!"note: name {cname} taken from {ixePath}, not authenticated (inclusion proofs bind the anonymous leaf address only)"
          let parts ← loadIxe ixePath
          let entry ← resolveNameInEnv parts cname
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
      return ← reportMarginVerify (p.hasFlag "json") proofVerified "embedded-leaf"
        bytes.size proof.index.toNat proof.depth proof.leaf root
    else
      let some leaf := explicitLeaf?
        | throw <| IO.userError "must specify --leaf <64-hex> or --const <name> (or pass --embed-leaf for an embedded-leaf proof)"
      let proof ← IO.ofExcept (MarginProof.de bytes)
      unless proof.verify root leaf do
        throw <| IO.userError
          s!"margin inclusion proof failed verification for leaf {leaf} against root {root}"
      return ← reportMarginVerify (p.hasFlag "json") proofVerified "path-only"
        bytes.size proof.index.toNat proof.depth leaf root
  catch err =>
    IO.eprintln s!"margin verify: {err}"
    return exitError

def runMarginVerifyWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed) : IO UInt32 :=
  runMarginVerifyCore false p hooks

def runDevMarginVerifyWith (hooks : BatchVerifier.Hooks) (p : Cli.Parsed) : IO UInt32 :=
  runMarginVerifyCore true p hooks

def runMarginVerify (p : Cli.Parsed) : IO UInt32 :=
  runMarginVerifyWith {} p

def runDevMarginVerify (p : Cli.Parsed) : IO UInt32 :=
  runDevMarginVerifyWith {} p

def marginVerifyCmdWith (hooks : BatchVerifier.Hooks) : Cli.Cmd :=
  let handler := runMarginVerifyWith hooks
  withFlags `[Cli|
    verify VIA handler;
    "Verify a compact canonical Merkle inclusion proof (binary file or hex string) against a CheckEnv proof (exits 0), or check inclusion against an unauthenticated root or margin table (exits 6)."

    FLAGS:
      root : String; "Unauthenticated 64-hex canonical Merkle root (exits 6 unless paired with --proof)."
      proof : String; "Verify the backing CheckEnv proof and use its root. Accepts a store address or an aggregate or compact proof file. Direct proofs must be stored."
      table : String; "Margin export table IxON E9 0F (supplies root if --root/--proof omitted, and resolves --const; exits 6 unless paired with --proof)."
      leaf : String; "64-hex constant address being proved included (required unless --const or --embed-leaf is given)."
      const : String; "Lean constant name to resolve to a 64-hex leaf via --table or --ixe."
      ixe : String; "Path to `.ixe` environment used to resolve `--const` (also forwarded to bind `--proof` when supplied; direct `IXAIUR2` proofs also require `--ixes`)."
      "embed-leaf"; "Decode and verify a 128-constant embedded-leaf proof ([index:1B][leaf:32B][siblings:depth*32B], depth <= 7, <= 257 B)."

    ARGS:
      inclusion : String; "Compact binary inclusion proof file path or hex-encoded proof bytes."
  ] (#[jsonFlag] ++ backingProofVerifyFlags)

def marginExportCmd : Cli.Cmd := marginExportCmdWith {}

def marginVerifyCmd : Cli.Cmd := marginVerifyCmdWith {}

def devMarginExportCmdWith (hooks : BatchVerifier.Hooks) : Cli.Cmd :=
  let c := renameCmd (withFlags (marginExportCmdWith hooks) devBackingProofVerifyFlags) "export"
    (some "Developer variant of `ix margin export` enabling `--dev-keys`, `--allow-uncertified-ixvm`, and `--rust-verifier` alongside `--proof` (not production-secure).")
  .init c.meta (runDevMarginExportWith hooks) c.subCmds c.extension?

def devMarginVerifyCmdWith (hooks : BatchVerifier.Hooks) : Cli.Cmd :=
  let c := renameCmd (withFlags (marginVerifyCmdWith hooks) devBackingProofVerifyFlags) "verify"
    (some "Developer variant of `ix margin verify` enabling `--dev-keys`, `--allow-uncertified-ixvm`, and `--rust-verifier` alongside `--proof` (not production-secure).")
  .init c.meta (runDevMarginVerifyWith hooks) c.subCmds c.extension?

def devMarginExportCmd : Cli.Cmd := devMarginExportCmdWith {}

def devMarginVerifyCmd : Cli.Cmd := devMarginVerifyCmdWith {}

/-! ## Top-level `ix margin` -/

def runMargin (p : Cli.Parsed) : IO UInt32 := do
  p.printHelp
  return 0

end Ix.Cli.MarginCmd

open Ix.Cli.MarginCmd in
def marginCmdWith (hooks : Ix.Cli.BatchVerifier.Hooks) : Cli.Cmd :=
  let expCmd := marginExportCmdWith hooks
  let verCmd := marginVerifyCmdWith hooks
  `[Cli|
    margin VIA runMargin;
    "Curate 256-constant export tables and generate/verify compact Merkle inclusion proofs (257 B for 256 constants, fitting Fermat's 262-byte margin note; 257 B for 128 constants with --embed-leaf)."

    SUBCOMMANDS:
      expCmd;
      marginProveCmd;
      verCmd
  ]

open Ix.Cli.MarginCmd in
def marginCmd : Cli.Cmd := marginCmdWith {}

open Ix.Cli.MarginCmd Ix.Cli.Options in
def devMarginCmdWith (hooks : Ix.Cli.BatchVerifier.Hooks) : Cli.Cmd :=
  mkGroupCmd
    "margin"
    "Developer variant of `ix margin` enabling `--dev-keys`, `--allow-uncertified-ixvm`, and `--rust-verifier` on `export` and `verify` (not production-secure)."
    #[devMarginExportCmdWith hooks, devMarginVerifyCmdWith hooks]

open Ix.Cli.MarginCmd Ix.Cli.Options in
def devMarginCmd : Cli.Cmd := devMarginCmdWith {}

end
