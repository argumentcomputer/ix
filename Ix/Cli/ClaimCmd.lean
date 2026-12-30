/-
  `ix claim <subcommand>`: build an `Ix.Claim` value and persist its
  canonical serialization to the content-addressed store at
  `~/.ix/store/`. Each subcommand prints the resulting blake3 hex on
  stdout — that hex IS the public input the kernel's `verify_claim`
  entrypoint will compare against.

  Wired variants: `check`, `check-env`, `contains`, `reveal`, `eval`,
  `catalog`, `binding`.
-/
module
public import Cli
public import Ix.Common
public import Ix.Claim
public import Ix.ClaimContext
public import Ix.Store
public import Ix.Aggr.Host
public import Ix.Cli.Options
public import Ix.TagRegistry

set_option autoImplicit false

public section

open System (FilePath)

namespace Ix.Cli.ClaimCmd

open Ix.Cli.Options

private def addrOfHex! (label : String) (s : String) : IO Address :=
  parseHexAddrIO label s

private def emitClaimDigest (_p : Cli.Parsed) (kind : String) (digest : Address) : IO UInt32 := do
  IO.println s!"{kind} {digest}"
  return exitOk

/-- Persist `claim` to the content-addressed store. Returns the
    digest; serialized bytes blake3 = the claim digest used by
    `verify_claim`. -/
private def persistClaim (claim : Ix.Claim) : IO Address := do
  let bytes := Ix.Claim.ser claim
  StoreIO.toIO (Store.write bytes)

/-- The context a typing claim is relative to: the role binding named by
    `--binding`, or else the default role table's, with this specification
    set and no axiom beyond the standard three. -/
private def contextOf (p : Cli.Parsed) : IO Ix.ClaimContext := do
  match p.flag? "binding" with
  | some flag =>
    let binding ← addrOfHex! "binding" (flag.as! String)
    IO.ofExcept (Ix.ClaimContext.ofBinding binding)
  | none => IO.ofExcept Ix.ClaimContext.ofDefaultTable

/-- `contextOf`, assuming the binding meets the specifications when
    `--assume-binding` is set (`check` and `check-env` only). -/
private def assumableContextOf (p : Cli.Parsed) : IO Ix.ClaimContext := do
  let ctx ← contextOf p
  return { ctx with bindingAssumed := p.hasFlag "assume-binding" }

/-! ## `ix claim check` -/

def runClaimCheck (p : Cli.Parsed) : IO UInt32 := do
  let some addrArg := p.positionalArg? "addr"
    | p.printError "error: must specify <addr-hex>"; return exitUsage
  try
    let const ← addrOfHex! "addr" (addrArg.as! String)
    let asm ← match p.flag? "asm" with
      | none => pure none
      | some flag => some <$> addrOfHex! "asm" (flag.as! String)
    let claim := Ix.Claim.check (← assumableContextOf p) const asm
    let digest ← persistClaim claim
    emitClaimDigest p "check" digest
  catch err =>
    IO.eprintln s!"error: claim check: {err}"; return exitError

def claimCheckCmd : Cli.Cmd :=
  withFlags `[Cli|
    check VIA runClaimCheck;
    "Build and persist a `Check` claim: the constant at <addr-hex> type-checks under Ix's kernel rules, optionally modulo an assumption tree."

    FLAGS:
      asm : String; "32-byte hex address of an assumption-tree merkle root persisted in the store (`ix tree canonical`)."
      binding : String; "32-byte hex binding hash of the role table (default: compiled Init default table)."
      "assume-binding"; "Assume the role binding meets the specifications (discharged at aggregation or via `--binding-proof`)."

    ARGS:
      addr : String; "32-byte hex address of the constant being claimed well-typed."
  ] #[jsonFlag]

/-! ## `ix claim check-env` -/

def runClaimCheckEnv (p : Cli.Parsed) : IO UInt32 := do
  let some rootArg := p.positionalArg? "root"
    | p.printError "error: must specify <env-root-hex>"; return exitUsage
  try
    let root ← addrOfHex! "root" (rootArg.as! String)
    let asm ← match p.flag? "asm" with
      | none => pure none
      | some flag => some <$> addrOfHex! "asm" (flag.as! String)
    let claim := Ix.Claim.checkEnv (← assumableContextOf p) root asm
    let digest ← persistClaim claim
    emitClaimDigest p "check-env" digest
  catch err =>
    IO.eprintln s!"error: claim check-env: {err}"; return exitError

def claimCheckEnvCmd : Cli.Cmd :=
  withFlags `[Cli|
    "check-env" VIA runClaimCheckEnv;
    "Build and persist a `CheckEnv` claim: every constant in the env rooted at <env-root-hex> type-checks under Ix's kernel rules."

    FLAGS:
      asm : String; "32-byte hex address of an assumption-tree merkle root."
      binding : String; "32-byte hex binding hash of the role table (default: compiled Init default table)."
      "assume-binding"; "Assume the role binding meets the specifications (discharged at aggregation or via `--binding-proof`)."

    ARGS:
      root : String; "32-byte hex address of the env's canonical merkle root (`ix tree env <ixe>`)."
  ] #[jsonFlag]

/-! ## `ix claim contains` -/

def runClaimContains (p : Cli.Parsed) : IO UInt32 := do
  let some treeArg := p.positionalArg? "tree"
    | p.printError "error: must specify <tree-root-hex>"; return exitUsage
  let some targetArg := p.positionalArg? "target"
    | p.printError "error: must specify <target-hex>"; return exitUsage
  try
    let tree ← addrOfHex! "tree" (treeArg.as! String)
    let target ← addrOfHex! "target" (targetArg.as! String)
    let claim := Ix.Claim.contains tree target
    let digest ← persistClaim claim
    emitClaimDigest p "contains" digest
  catch err =>
    IO.eprintln s!"error: claim contains: {err}"; return exitError

def claimContainsCmd : Cli.Cmd :=
  withFlags `[Cli|
    contains VIA runClaimContains;
    "Build and persist a `Contains` claim: <target-hex> is a leaf in the merkle tree rooted at <tree-root-hex>."

    ARGS:
      tree   : String; "32-byte hex address of the merkle tree's root."
      target : String; "32-byte hex address claimed to be present as a leaf in the tree."
  ] #[jsonFlag]

/-! ## `ix claim reveal` (Canonical Binary `0xE6` `RevealClaim` Preimage Input, Zero JSON) -/

/-- Preimage sub-tag byte inside `[0xE6, 0x00, 0x06, 0x52]` identifying an `Ix.RevealConstantInfo`
CLI input payload. Deliberately outside `0xE9 0x0F` (`ToolReport`) and distinct from full
`ClaimV1` (`[0xE6, 0x00, 0x06, 0x00, ...]`, validator `0x00`) and legacy `Claim` v0.5
(`[0xE6, 0x04, 0x00, ...]`). -/
def revealInfoPreimageTag : UInt8 := 0x52 -- 'R'

/-- Canonical 4-byte header for `RevealConstantInfo` CLI preimage inputs:
`[0xE6, 0x00, 0x06, 0x52]`. -/
def revealInfoPreimageHeader : ByteArray :=
  (Ix.TagRegistry.encodeHeader .revealClaim ++ Ix.IxVersion.current.toBytes).push
    revealInfoPreimageTag

/-- Encode `Ix.RevealConstantInfo` as canonical `0xE6` preimage bytes
(`[0xE6, 0x00, 0x06, 0x52] || payload`). -/
def encodeRevealConstantInfoIxon (info : Ix.RevealConstantInfo) : ByteArray :=
  revealInfoPreimageHeader ++ Ixon.runPut (Ix.RevealConstantInfo.put info)

/-- Decode and strictly validate a canonical `0xE6` `Ix.RevealConstantInfo` preimage buffer.
Explicitly rejects legacy `0xE9 0x0F 0x00 0x06 0x52` (`ToolReport`), full `0xE6` claims
(`validator = 0x00` / v0.5 `0x04`), wrong / `0xFF.*` versions, invalid reveal masks,
and trailing bytes. -/
def decodeRevealConstantInfoIxon (bytes : ByteArray) : Except String Ix.RevealConstantInfo := do
  if bytes.size < 4 then
    throw "RevealConstantInfo: truncated E6 preimage header"
  if bytes[0]! == 0xE9 && bytes[1]! == 0x0F then
    throw "RevealConstantInfo: legacy E9 0F ToolReport framing is rejected; expected E6 00 06 52"
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false)
      (maxMinor? := some Ix.IxVersion.current.minor) with
  | .error e => throw s!"RevealConstantInfo: invalid E6 header: {repr e}"
  | .ok h =>
    if h.tag != .revealClaim then
      throw s!"RevealConstantInfo: expected RevealClaim 0xE6, got {repr h.tag}"
    match Ix.IxVersion.ofBytesAt? bytes 1 with
    | .error ve => throw s!"RevealConstantInfo: invalid version: {ve.toMessage}"
    | .ok ver =>
      match Ix.IxVersion.validateSupported ver Ix.IxVersion.current.minor with
      | .error ve => throw s!"RevealConstantInfo: unsupported version: {ve.toMessage}"
      | .ok _ =>
        if bytes[3]! != revealInfoPreimageTag then
          throw s!"RevealConstantInfo: expected preimage tag 0x52, got {bytes[3]!}"
        let payload := bytes.extract 4 bytes.size
        Ixon.runGetExact Ix.RevealConstantInfo.get payload

-- Compile-time header invariant: `0xE6 0x00 0x06 0x52` is distinct from `0xE9 0x0F`,
-- full `ClaimV1` (`0xE6 0x00 0x06 0x00`), and legacy `Claim` v0.5 (`0xE6 0x04 0x00`).
-- Cross-variant decoder rejection tests live in `Tests/Ix/Margin.lean` and `Tests/Ix/ToolReportTests.lean`.
example : revealInfoPreimageHeader = ByteArray.mk #[0xE6, 0x00, 0x06, 0x52] := rfl
example : revealInfoPreimageHeader[0]! ≠ 0xE9 := by decide
example : revealInfoPreimageHeader[3]! ≠ 0x00 := by decide

def runClaimReveal (p : Cli.Parsed) : IO UInt32 := do
  let some commArg := p.positionalArg? "comm"
    | p.printError "error: must specify <comm-hex>"; return exitUsage
  let some infoFlag := p.flag? "info"
    | p.printError "error: must specify --info <ixon-file>"; return exitUsage
  try
    let comm ← addrOfHex! "comm" (commArg.as! String)
    let infoBytes ← IO.FS.readBinFile (infoFlag.as! String)
    let info ← IO.ofExcept (decodeRevealConstantInfoIxon infoBytes)
    let binders ← match p.flag? "binders" with
      | none => pure none
      | some flag => some <$> addrOfHex! "binders" (flag.as! String)
    let claim := Ix.Claim.reveal comm info binders
    let digest ← persistClaim claim
    emitClaimDigest p "reveal" digest
  catch err =>
    IO.eprintln s!"error: claim reveal: {err}"
    return exitError

def claimRevealCmd : Cli.Cmd :=
  withFlags `[Cli|
    reveal VIA runClaimReveal;
    "Build and persist a `Reveal` claim: selectively reveal fields of a committed constant <comm-hex> described by a canonical 0xE6 RevealClaim preimage file (--info)."

    FLAGS:
      info : String; "Path to a canonical binary 0xE6 preimage file ([0xE6,0x00,0x06,0x52]) encoding `Ix.RevealConstantInfo` (required)."
      binders : String; "Optional 32-byte hex address of revealed binder data."

    ARGS:
      comm : String; "32-byte hex address of the commitment (`Ixon.Comm`)."
  ] #[jsonFlag]

/-! ## `ix claim eval` -/

def runClaimEval (p : Cli.Parsed) : IO UInt32 := do
  let some inputArg := p.positionalArg? "input"
    | p.printError "error: must specify <input-hex>"; return exitUsage
  let some outputArg := p.positionalArg? "output"
    | p.printError "error: must specify <output-hex>"; return exitUsage
  try
    let input ← addrOfHex! "input" (inputArg.as! String)
    let output ← addrOfHex! "output" (outputArg.as! String)
    let asm ← match p.flag? "asm" with
      | none => pure none
      | some flag => some <$> addrOfHex! "asm" (flag.as! String)
    let claim := Ix.Claim.eval (← contextOf p) input output asm
    let digest ← persistClaim claim
    emitClaimDigest p "eval" digest
  catch err =>
    IO.eprintln s!"error: claim eval: {err}"; return exitError

def claimEvalCmd : Cli.Cmd :=
  withFlags `[Cli|
    eval VIA runClaimEval;
    "Build and persist an Eval claim: typecheck the input and normalize its body to a safe output definition with the same type."

    FLAGS:
      asm : String; "32-byte hex address of an assumption-tree merkle root."
      binding : String; "32-byte hex binding hash of the role table (default: compiled Init default table)."

    ARGS:
      input  : String; "32-byte hex address of the input constant."
      output : String; "32-byte hex address of the output constant."
  ] #[jsonFlag]

/-! ## `ix claim catalog` -/

def runClaimCatalog (p : Cli.Parsed) : IO UInt32 := do
  let args : Array String := p.variableArgsAs! String
  if args.isEmpty then
    p.printError "error: must specify <member-claim>..."
    return exitUsage
  try
    let mut members : Array Ix.Claim := #[]
    for hex in args do
      let digest ← addrOfHex! "member claim" hex
      let bytes ← StoreIO.toIO (Store.read digest)
      match Ix.Claim.de bytes with
      | .ok claim => members := members.push claim
      | .error e => IO.eprintln s!"error: {hex}: not a claim: {e}"; return exitError
    let catalog ← match Aggr.CatalogTrees.ofMembers members with
      | .ok catalog => pure catalog
      | .error e => IO.eprintln s!"error: {e}"; return exitError
    StoreIO.toIO (Store.writeAt catalog.members.root (Ix.AssumptionTree.ser catalog.members))
    let digest ← persistClaim catalog.claim
    emitClaimDigest p "catalog" digest
  catch err =>
    IO.eprintln s!"error: claim catalog: {err}"; return exitError

def claimCatalogCmd : Cli.Cmd :=
  withFlags `[Cli|
    catalog VIA runClaimCatalog;
    "Build and persist a `Catalog` claim over persisted member claims (proven via `ix aggregate --ixc`)."

    ARGS:
      ...members : String; "32-byte hex digests of persisted member claims in the store."
  ] #[jsonFlag]

/-! ## `ix claim binding` -/

def runClaimBinding (p : Cli.Parsed) : IO UInt32 := do
  try
    let ctx ← contextOf p
    let digest ← persistClaim (Ix.Claim.binding ctx.spec ctx.binding)
    emitClaimDigest p "binding" digest
  catch err =>
    IO.eprintln s!"error: claim binding: {err}"; return exitError

def claimBindingCmd : Cli.Cmd :=
  withFlags `[Cli|
    binding VIA runClaimBinding;
    "Build and persist a `Binding` claim for a role table (prove via `ix prove binding <file.ixe>`)."

    FLAGS:
      binding : String; "32-byte hex binding hash of the role table (default: compiled Init default table)."
  ] #[jsonFlag]

/-! ## Top-level `ix claim` -/

def runClaim (p : Cli.Parsed) : IO UInt32 := do
  p.printHelp
  return 0

end Ix.Cli.ClaimCmd

open Ix.Cli.ClaimCmd in
def claimCmd : Cli.Cmd := `[Cli|
  claim VIA runClaim;
  "Build and persist an `Ix.Claim` to `~/.ix/store/`"

  SUBCOMMANDS:
    claimCheckCmd;
    claimCheckEnvCmd;
    claimContainsCmd;
    claimRevealCmd;
    claimEvalCmd;
    claimCatalogCmd;
    claimBindingCmd
]

end
