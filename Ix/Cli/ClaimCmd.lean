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
public import Ix.Cli.CatalogCmd
public import Ix.Aggr.Host
public import Lean.Data.Json

public section

open System (FilePath)

namespace Ix.Cli.ClaimCmd

/-- Parse a 64-character hex string into an `Address` or fail with a
    descriptive `IO` error. -/
private def addrOfHex! (label : String) (s : String) : IO Address := do
  match Address.fromString s with
  | some a => pure a
  | none =>
    throw <| IO.userError
      s!"error: {label}: expected 64-char hex (32-byte address), got {s.length}-char {s}"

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
    | p.printError "error: must specify <addr-hex>"; return 1
  let const ← addrOfHex! "addr" (addrArg.as! String)
  let asm ← match p.flag? "asm" with
    | none => pure none
    | some flag => do
      let root ← addrOfHex! "asm" (flag.as! String)
      pure (some root)
  let claim := Ix.Claim.check (← assumableContextOf p) const asm
  let digest ← persistClaim claim
  IO.println (toString digest)
  return 0

def claimCheckCmd : Cli.Cmd := `[Cli|
  check VIA runClaimCheck;
  "Build and persist a `Check` claim: the constant at <addr-hex> type-checks under Ix's kernel rules (which include equality reflection; not Lean's kernel), optionally modulo an assumption tree."

  FLAGS:
    asm : String; "32-byte hex address of an assumption-tree merkle root. The tree must already live in `~/.ix/store/` (build it with `ix tree canonical`). When set, the claim asserts well-typedness modulo the assumed leaves."
    binding : String; "32-byte hex binding hash of the role table the claim reads primitives through (default: the default role table of the compiled Init)."
    "assume-binding"; "Assume the role binding meets the specifications instead of validating its roles in this claim's proof (validator erased-lean-v2-assumed). The claim then holds if the `binding` claim for its binding does, which aggregation discharges once."

  ARGS:
    addr : String; "32-byte hex address of the constant being claimed well-typed."
]

/-! ## `ix claim check-env` -/

def runClaimCheckEnv (p : Cli.Parsed) : IO UInt32 := do
  let some rootArg := p.positionalArg? "root"
    | p.printError "error: must specify <env-root-hex>"; return 1
  let root ← addrOfHex! "root" (rootArg.as! String)
  let asm ← match p.flag? "asm" with
    | none => pure none
    | some flag => do
      let r ← addrOfHex! "asm" (flag.as! String)
      pure (some r)
  let claim := Ix.Claim.checkEnv (← assumableContextOf p) root asm
  let digest ← persistClaim claim
  IO.println (toString digest)
  return 0

def claimCheckEnvCmd : Cli.Cmd := `[Cli|
  "check-env" VIA runClaimCheckEnv;
  "Build and persist a `CheckEnv` claim: every constant in the env merkle-rooted at <env-root-hex> type-checks under Ix's kernel rules (which include equality reflection; not Lean's kernel), optionally modulo an assumption tree. The env tree itself must already live in the store (`ix tree env <ixe>`); same goes for the asm tree if set."

  FLAGS:
    asm : String; "32-byte hex address of an assumption-tree merkle root (typically the env's axiom leaves). The tree must already live in `~/.ix/store/`."
    binding : String; "32-byte hex binding hash of the role table the claim reads primitives through (default: the default role table of the compiled Init)."
    "assume-binding"; "Assume the role binding meets the specifications instead of validating its roles in this claim's proof (validator erased-lean-v2-assumed). The claim then holds if the `binding` claim for its binding does, which aggregation discharges once."

  ARGS:
    root : String; "32-byte hex address of the env's canonical merkle root (build with `ix tree env <ixe>`)."
]

/-! ## `ix claim contains` -/

def runClaimContains (p : Cli.Parsed) : IO UInt32 := do
  let some treeArg := p.positionalArg? "tree"
    | p.printError "error: must specify <tree-root-hex>"; return 1
  let some targetArg := p.positionalArg? "target"
    | p.printError "error: must specify <target-hex>"; return 1
  let tree ← addrOfHex! "tree" (treeArg.as! String)
  let target ← addrOfHex! "target" (targetArg.as! String)
  let claim := Ix.Claim.contains tree target
  let digest ← persistClaim claim
  IO.println (toString digest)
  return 0

def claimContainsCmd : Cli.Cmd := `[Cli|
  contains VIA runClaimContains;
  "Build and persist a `Contains` claim: <target-hex> is a leaf in the merkle tree rooted at <tree-root-hex>. The tree itself must already live in `~/.ix/store/` (build with `ix tree canonical`)."

  ARGS:
    tree   : String; "32-byte hex address of the merkle tree's root."
    target : String; "32-byte hex address claimed to be present as a leaf in the tree."
]

/-! ## `ix claim reveal` -/

private def rejectUnknownKeys (ctx : String) (allowed : Array String) (j : Lean.Json) :
    Except String Unit := do
  let obj ← j.getObj?
  for (k, _) in obj.toList do
    unless allowed.contains k do
      throw s!"{ctx}: unknown field '{k}'"

private def jsonUInt64 (ctx : String) (j : Lean.Json) : Except String UInt64 := do
  let n ← j.getNat?
  if n ≥ 2 ^ 64 then
    throw s!"{ctx}: integer {n} out of UInt64 range"
  return n.toUInt64

private def jsonAddr (ctx : String) (j : Lean.Json) : Except String Address := do
  let s ← j.getStr?
  match Address.fromString s with
  | some a => pure a
  | none => throw s!"{ctx}: expected 64-char hex address, got '{s}'"

private def optField (j : Lean.Json) (key : String)
    (decode : Lean.Json → Except String α) : Except String (Option α) := do
  match j.getObjVal? key with
  | .error _ => pure none
  | .ok .null => pure none
  | .ok v => some <$> decode v

private def reqField (ctx : String) (j : Lean.Json) (key : String)
    (decode : Lean.Json → Except String α) : Except String α := do
  match j.getObjVal? key with
  | .error _ => throw s!"{ctx}: missing required field '{key}'"
  | .ok v => decode v

private def jsonDefKind (j : Lean.Json) : Except String Ix.DefKind := do
  match (← j.getStr?) with
  | "defn" => pure .defn
  | "opaq" => pure .opaq
  | "thm" => pure .thm
  | s => throw s!"kind: expected 'defn', 'opaq', or 'thm', got '{s}'"

private def jsonDefSafety (j : Lean.Json) : Except String Ix.DefinitionSafety := do
  match (← j.getStr?) with
  | "unsafe" => pure .unsaf
  | "safe" => pure .safe
  | "partial" => pure .part
  | s => throw s!"safety: expected 'unsafe', 'safe', or 'partial', got '{s}'"

private def jsonQuotKind (j : Lean.Json) : Except String Ix.QuotKind := do
  match (← j.getStr?) with
  | "type" => pure .type
  | "ctor" => pure .ctor
  | "lift" => pure .lift
  | "ind" => pure .ind
  | s => throw s!"quot kind: expected 'type', 'ctor', 'lift', or 'ind', got '{s}'"

private def jsonFieldMode (j : Lean.Json) : Except String Ixon.FieldMode := do
  match (← j.getStr?) with
  | "inherited" => pure .inherited
  | "shared" => pure .shared
  | s => throw s!"fieldMode: expected 'inherited' or 'shared', got '{s}'"

private def jsonFieldModes (j : Lean.Json) : Except String (Array Ixon.FieldMode) := do
  let arr ← j.getArr?
  arr.mapM jsonFieldMode

private def jsonAllocAssert (j : Lean.Json) : Except String Ixon.AllocAssert := do
  match (← j.getStr?) with
  | "unrestricted" => pure .unrestricted
  | "noRc" => pure .noRc
  | "noAlloc" => pure .noAlloc
  | s => throw s!"asserts.alloc: expected 'unrestricted', 'noRc', or 'noAlloc', got '{s}'"

private def jsonDefAsserts (j : Lean.Json) : Except String Ixon.DefAsserts := do
  rejectUnknownKeys "asserts" #["alloc", "boundedStack", "inPlace", "unboxed"] j
  let alloc := (← optField j "alloc" jsonAllocAssert).getD .unrestricted
  let boundedStack := (← optField j "boundedStack" (·.getBool?)).getD false
  let inPlace := (← optField j "inPlace" (·.getBool?)).getD false
  let unboxed := (← optField j "unboxed" (·.getBool?)).getD false
  return { alloc, boundedStack, inPlace, unboxed }

private def jsonRevealCtor (j : Lean.Json) : Except String Ix.RevealConstructorInfo := do
  rejectUnknownKeys "RevealConstructorInfo"
    #["isUnsafe", "lvls", "cidx", "params", "fields", "typ", "fieldModes"] j
  return {
    isUnsafe := ← optField j "isUnsafe" (·.getBool?)
    lvls := ← optField j "lvls" (jsonUInt64 "lvls")
    cidx := ← optField j "cidx" (jsonUInt64 "cidx")
    params := ← optField j "params" (jsonUInt64 "params")
    fields := ← optField j "fields" (jsonUInt64 "fields")
    typ := ← optField j "typ" (jsonAddr "typ")
    fieldModes := ← optField j "fieldModes" jsonFieldModes
  }

private def jsonRevealCtorEntry (j : Lean.Json) :
    Except String (UInt64 × Ix.RevealConstructorInfo) := do
  rejectUnknownKeys "ctor entry" #["idx", "info"] j
  let idx ← reqField "ctor entry" j "idx" (jsonUInt64 "idx")
  let info ← reqField "ctor entry" j "info" jsonRevealCtor
  return (idx, info)

private def jsonRevealRecRule (j : Lean.Json) : Except String Ix.RevealRecursorRule := do
  rejectUnknownKeys "RevealRecursorRule" #["ruleIdx", "fields", "rhs"] j
  let ruleIdx ← reqField "RevealRecursorRule" j "ruleIdx" (jsonUInt64 "ruleIdx")
  let fields ← reqField "RevealRecursorRule" j "fields" (jsonUInt64 "fields")
  let rhs ← reqField "RevealRecursorRule" j "rhs" (jsonAddr "rhs")
  return { ruleIdx, fields, rhs }

private def jsonRevealMutConst (j : Lean.Json) : Except String Ix.RevealMutConstInfo := do
  let variant ← reqField "RevealMutConstInfo" j "variant" (·.getStr?)
  match variant with
  | "defn" =>
    rejectUnknownKeys "RevealMutConstInfo.defn"
      #["variant", "kind", "safety", "lvls", "typ", "value", "asserts"] j
    return .defn
      (← optField j "kind" jsonDefKind)
      (← optField j "safety" jsonDefSafety)
      (← optField j "lvls" (jsonUInt64 "lvls"))
      (← optField j "typ" (jsonAddr "typ"))
      (← optField j "value" (jsonAddr "value"))
      (← optField j "asserts" jsonDefAsserts)
  | "indc" =>
    rejectUnknownKeys "RevealMutConstInfo.indc"
      #["variant", "isUnsafe", "lvls", "params", "indices", "typ", "ctors"] j
    let ctors ← optField j "ctors" fun cj => do
      let arr ← cj.getArr?
      arr.mapM jsonRevealCtorEntry
    return .indc
      (← optField j "isUnsafe" (·.getBool?))
      (← optField j "lvls" (jsonUInt64 "lvls"))
      (← optField j "params" (jsonUInt64 "params"))
      (← optField j "indices" (jsonUInt64 "indices"))
      (← optField j "typ" (jsonAddr "typ"))
      ctors
  | "recr" =>
    rejectUnknownKeys "RevealMutConstInfo.recr"
      #["variant", "k", "isUnsafe", "lvls", "params", "indices", "motives", "minors", "typ", "rules"] j
    let rules ← optField j "rules" fun rj => do
      let arr ← rj.getArr?
      arr.mapM jsonRevealRecRule
    return .recr
      (← optField j "k" (·.getBool?))
      (← optField j "isUnsafe" (·.getBool?))
      (← optField j "lvls" (jsonUInt64 "lvls"))
      (← optField j "params" (jsonUInt64 "params"))
      (← optField j "indices" (jsonUInt64 "indices"))
      (← optField j "motives" (jsonUInt64 "motives"))
      (← optField j "minors" (jsonUInt64 "minors"))
      (← optField j "typ" (jsonAddr "typ"))
      rules
  | other => throw s!"RevealMutConstInfo: unknown variant '{other}' (expected 'defn', 'indc', or 'recr')"

/-- Parse a JSON object into `Ix.RevealConstantInfo`. Every variant is tagged
    by `"variant"` (`defn`, `recr`, `axio`, `quot`, `cPrj`, `rPrj`, `iPrj`,
    `dPrj`, `muts`); unknown fields are refused. -/
def parseRevealConstantInfoJson (j : Lean.Json) : Except String Ix.RevealConstantInfo := do
  let variant ← reqField "RevealConstantInfo" j "variant" (·.getStr?)
  match variant with
  | "defn" =>
    rejectUnknownKeys "RevealConstantInfo.defn"
      #["variant", "kind", "safety", "lvls", "typ", "value", "asserts"] j
    return .defn
      (← optField j "kind" jsonDefKind)
      (← optField j "safety" jsonDefSafety)
      (← optField j "lvls" (jsonUInt64 "lvls"))
      (← optField j "typ" (jsonAddr "typ"))
      (← optField j "value" (jsonAddr "value"))
      (← optField j "asserts" jsonDefAsserts)
  | "recr" =>
    rejectUnknownKeys "RevealConstantInfo.recr"
      #["variant", "k", "isUnsafe", "lvls", "params", "indices", "motives", "minors", "typ", "rules"] j
    let rules ← optField j "rules" fun rj => do
      let arr ← rj.getArr?
      arr.mapM jsonRevealRecRule
    return .recr
      (← optField j "k" (·.getBool?))
      (← optField j "isUnsafe" (·.getBool?))
      (← optField j "lvls" (jsonUInt64 "lvls"))
      (← optField j "params" (jsonUInt64 "params"))
      (← optField j "indices" (jsonUInt64 "indices"))
      (← optField j "motives" (jsonUInt64 "motives"))
      (← optField j "minors" (jsonUInt64 "minors"))
      (← optField j "typ" (jsonAddr "typ"))
      rules
  | "axio" =>
    rejectUnknownKeys "RevealConstantInfo.axio" #["variant", "isUnsafe", "lvls", "typ"] j
    return .axio
      (← optField j "isUnsafe" (·.getBool?))
      (← optField j "lvls" (jsonUInt64 "lvls"))
      (← optField j "typ" (jsonAddr "typ"))
  | "quot" =>
    rejectUnknownKeys "RevealConstantInfo.quot" #["variant", "kind", "lvls", "typ"] j
    return .quot
      (← optField j "kind" jsonQuotKind)
      (← optField j "lvls" (jsonUInt64 "lvls"))
      (← optField j "typ" (jsonAddr "typ"))
  | "cPrj" =>
    rejectUnknownKeys "RevealConstantInfo.cPrj" #["variant", "idx", "cidx", "block"] j
    return .cPrj
      (← optField j "idx" (jsonUInt64 "idx"))
      (← optField j "cidx" (jsonUInt64 "cidx"))
      (← optField j "block" (jsonAddr "block"))
  | "rPrj" =>
    rejectUnknownKeys "RevealConstantInfo.rPrj" #["variant", "idx", "block"] j
    return .rPrj
      (← optField j "idx" (jsonUInt64 "idx"))
      (← optField j "block" (jsonAddr "block"))
  | "iPrj" =>
    rejectUnknownKeys "RevealConstantInfo.iPrj" #["variant", "idx", "block"] j
    return .iPrj
      (← optField j "idx" (jsonUInt64 "idx"))
      (← optField j "block" (jsonAddr "block"))
  | "dPrj" =>
    rejectUnknownKeys "RevealConstantInfo.dPrj" #["variant", "idx", "block"] j
    return .dPrj
      (← optField j "idx" (jsonUInt64 "idx"))
      (← optField j "block" (jsonAddr "block"))
  | "muts" =>
    rejectUnknownKeys "RevealConstantInfo.muts" #["variant", "components"] j
    let comps ← reqField "RevealConstantInfo.muts" j "components" fun cj => do
      let arr ← cj.getArr?
      arr.mapM fun elem => do
        rejectUnknownKeys "muts component" #["idx", "info"] elem
        let idx ← reqField "muts component" elem "idx" (jsonUInt64 "idx")
        let info ← reqField "muts component" elem "info" jsonRevealMutConst
        return (idx, info)
    return .muts comps
  | other =>
    throw s!"RevealConstantInfo: unknown variant '{other}' (expected defn, recr, axio, quot, cPrj, rPrj, iPrj, dPrj, or muts)"

def parseRevealConstantInfoText (text : String) : Except String Ix.RevealConstantInfo := do
  let j ← Lean.Json.parse text
  parseRevealConstantInfoJson j

def runClaimReveal (p : Cli.Parsed) : IO UInt32 := do
  try
    let some commArg := p.positionalArg? "comm"
      | p.printError "error: must specify <comm-hex>"; return 1
    let some infoFlag := p.flag? "info"
      | p.printError "error: must specify --info <json-file>"; return 1
    let comm ← addrOfHex! "comm" (commArg.as! String)
    let infoText ← IO.FS.readFile (infoFlag.as! String)
    let info ← IO.ofExcept (parseRevealConstantInfoText infoText)
    let binders ← match p.flag? "binders" with
      | none => pure none
      | some flag => some <$> addrOfHex! "binders" (flag.as! String)
    let claim := Ix.Claim.reveal comm info binders
    let digest ← persistClaim claim
    IO.println (toString digest)
    return 0
  catch err =>
    IO.eprintln s!"error: claim reveal: {err}"
    return 1

def claimRevealCmd : Cli.Cmd := `[Cli|
  reveal VIA runClaimReveal;
  "Build and persist a `Reveal` claim: selectively reveal fields of a committed constant <comm-hex> described by a JSON file (--info) with tagged \"variant\" in {defn, recr, axio, quot, cPrj, rPrj, iPrj, dPrj, muts}."

  FLAGS:
    info : String; "Path to a JSON file encoding `Ix.RevealConstantInfo` (required)."
    binders : String; "Optional 32-byte hex address of revealed binder data."

  ARGS:
    comm : String; "32-byte hex address of the commitment (`Ixon.Comm`)."
]

/-! ## `ix claim eval` -/

def runClaimEval (p : Cli.Parsed) : IO UInt32 := do
  let some inputArg := p.positionalArg? "input"
    | p.printError "error: must specify <input-hex>"; return 1
  let some outputArg := p.positionalArg? "output"
    | p.printError "error: must specify <output-hex>"; return 1
  let input ← addrOfHex! "input" (inputArg.as! String)
  let output ← addrOfHex! "output" (outputArg.as! String)
  let asm ← match p.flag? "asm" with
    | none => pure none
    | some flag => do
      let r ← addrOfHex! "asm" (flag.as! String)
      pure (some r)
  let claim := Ix.Claim.eval (← contextOf p) input output asm
  let digest ← persistClaim claim
  IO.println (toString digest)
  return 0

def claimEvalCmd : Cli.Cmd := `[Cli|
  eval VIA runClaimEval;
  "Build and persist an Eval claim: typecheck the input and normalize its body to a safe output definition with the same type, optionally assuming input dependencies are well-typed."

  FLAGS:
    asm : String; "32-byte hex address of an assumption-tree merkle root. The tree must already live in `~/.ix/store/`."
    binding : String; "32-byte hex binding hash of the role table the claim reads primitives through (default: the default role table of the compiled Init)."

  ARGS:
    input  : String; "32-byte hex address of the input constant."
    output : String; "32-byte hex address of the output constant."
]

/-! ## `ix claim catalog` -/

def runClaimCatalog (p : Cli.Parsed) : IO UInt32 := do
  let args : Array String := p.variableArgsAs! String
  if args.isEmpty then
    p.printError "error: must specify <member-claim>..."
    return 1
  let mut members : Array Ix.Claim := #[]
  for hex in args do
    let digest ← addrOfHex! "member claim" hex
    let bytes ← StoreIO.toIO (Store.read digest)
    match Ix.Claim.de bytes with
    | .ok claim => members := members.push claim
    | .error e => IO.eprintln s!"error: {hex}: not a claim: {e}"; return 1
  let catalog ← match Aggr.CatalogTrees.ofMembers members with
    | .ok catalog => pure catalog
    | .error e => IO.eprintln s!"error: {e}"; return 1
  StoreIO.toIO (Store.writeAt catalog.members.root (Ix.AssumptionTree.ser catalog.members))
  let digest ← persistClaim catalog.claim
  IO.println (toString digest)
  return 0

def claimCatalogCmd : Cli.Cmd := `[Cli|
  catalog VIA runClaimCatalog;
  "Build and persist a `Catalog` claim over persisted member claims: every one of them holds. Each member is an unconditional `CheckEnv` claim that validates its binding or names a literal class, so members may come from different Lean toolchains. The members tree is persisted under its root. A catalog claim is proven by aggregating its members (`ix aggregate --ixc`)."

  ARGS:
    ...members : String; "32-byte hex digests of persisted member claims in `~/.ix/store/`."
]

/-! ## `ix claim binding` -/

def runClaimBinding (p : Cli.Parsed) : IO UInt32 := do
  let ctx ← contextOf p
  let digest ← persistClaim (Ix.Claim.binding ctx.spec ctx.binding)
  IO.println (toString digest)
  return 0

def claimBindingCmd : Cli.Cmd := `[Cli|
  binding VIA runClaimBinding;
  "Build and persist a `Binding` claim: the role table binds every role and each bound constant meets its specification in this specification set. Prove it once (`ix prove-binding <ixe>`) to discharge the claims that assume their binding (`--assume-binding`; `ix aggregate --binding-proof`, `ix prove --aggregate --ixe --ixes --binding-proof`)."

  FLAGS:
    binding : String; "32-byte hex binding hash of the role table (default: the default role table of the compiled Init)."
]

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
