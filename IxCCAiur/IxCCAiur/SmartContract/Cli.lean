import IxCCAiur.SmartContract.Types
import IxCCAiur.SmartContract.KeyBridge
import IxCCAiur.SmartContract.Pipeline
import IxCCAiur.SmartContract.Manifest
import IxCCAiur.SmartContract.Store
import IxCCAiur.SmartContract.Verify
import Lean.Data.Json

/-! # Certified Smart-Contract CLI (`IxCCAiur.SmartContract.Cli` / `ix-contract`)

Standalone native CLI for compiling, trustlessly verifying, calling, STARK-proving,
pure-Lean verifying, publishing, importing, and executing certified `.ix` smart contracts
against `ix-contract-prover` and `ix-contract-server`.

Strictly 0/0 TCB-clean (Fence 2c): zero direct or transitive `IxVM_A` imports, zero `sorry`,
zero `partial`, zero `unsafe`, zero `native_decide`, zero `bv_decide`. All verification paths
(`verify-bundle`, `verify`, `check-transition`, local checks in `prove`/`import`/`exec`) run
pure Lean (`Verify.verifyCallProof`, `Verify.verifyTransitionProof`, and
`compileContractFunctionsFromString`) without trusting any external Rust verifier or server.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract.Cli

open IxCC.AiurBackend.SmartContract
open IxCC.AiurBackend.SmartContract.Manifest
open IxCC.AiurBackend.SmartContract.Store
open IxCC.AiurBackend.SmartContract.Verify
open Lean (Json ToJson FromJson toJson fromJson?)

/-! ## Usage Text -/

def topUsage : String :=
  "usage: ix-contract <subcommand> [options]\n\n" ++
  "subcommands:\n" ++
  "  compile <file.ix> --fn <name[:spec]>... [--prelude none|nat-bool|certifiedNatBool|blake3|certifiedBlake3]\n" ++
  "          [--state-slots N] [--init N,N,...] --out <dir>\n" ++
  "  verify-bundle <dir> [--store DIR]\n" ++
  "  list [--store DIR]\n" ++
  "  info <contract-or-dir> [--store DIR]\n" ++
  "  call <contract-or-dir> <fn> [--args N,N,...] [--store DIR] [--prover BIN]\n" ++
  "  prove <contract-or-dir> <fn> [--args N,N,...] --out <proof-dir> [--store DIR] [--prover BIN]\n" ++
  "  verify <contract-or-dir> <proof-dir> [--fn NAME] [--store DIR]\n" ++
  "  check-transition <contract-or-dir> <fn> --state <csv> --claims <claims.bin>\n" ++
  "                   --proof <proof.bin> [--store DIR] [--json]\n" ++
  "  publish <file.ix> --fn <name[:spec]>... [--prelude none|nat-bool|certifiedNatBool|blake3|certifiedBlake3]\n" ++
  "          [--state-slots N] [--init N,N,...] [--server URL] [--prover BIN]\n" ++
  "  import <contractId> [--store DIR] [--server URL] [--prover BIN]\n" ++
  "  state <contractId> [--store DIR] [--server URL] [--prover BIN]\n" ++
  "  submit <contractId> <proof-dir> [--fn NAME] [--store DIR] [--server URL] [--prover BIN]\n" ++
  "  exec <contractId> <fn> [--new-state N,N,...] [--args N,N,...]\n" ++
  "       [--store DIR] [--server URL] [--prover BIN]"

/-! ## Pure Helpers & Wire Codecs -/

/-- Strip any trailing `'/'` characters from a URL base string. -/
def stripTrailingSlashes (s : String) : String :=
  let rec dropRev : List Char → List Char
    | '/' :: rest => dropRev rest
    | cs => cs
  String.ofList (dropRev s.toList.reverse).reverse

/-- Check whether `s` is a canonical 64-character lowercase hexadecimal contract ID. -/
def isValidContractId (s : String) : Bool :=
  s.length == 64 && s.toList.all fun c =>
    ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Validate a relative file path (such as `"fns/transfer.vk"` or `"claims.bin"`) so it
cannot escape its enclosing bundle or proof directory. -/
def validateRelPath (rel : String) : Except String System.FilePath := do
  if rel.isEmpty then
    throw "relative path must be non-empty"
  if rel.startsWith "/" || rel.startsWith "\\" then
    throw s!"path must be relative, got '{rel}'"
  if rel.contains '\\' then
    throw s!"path must not contain '\\', got '{rel}'"
  if rel.toList.any (fun c => c.toNat == 0) then
    throw "path must not contain NUL bytes"
  let segs := rel.splitOn "/"
  let safeSegs ← segs.mapM sanitizePathComponent
  match safeSegs with
  | [] => throw "relative path must be non-empty"
  | first :: rest =>
    .ok (rest.foldl (init := System.FilePath.mk first) fun acc seg => acc / seg)

/-- Resolve `(--state-slots, --init)` consistently for `compile` and `publish`. -/
def resolveStateSlotsAndInit (stateSlots? : Option Nat) (init? : Option (List Nat)) :
    Except String (Nat × List Nat) :=
  match stateSlots?, init? with
  | some s, some init =>
    if init.length == s then .ok (s, init)
    else .error s!"--init has {init.length} value(s), but --state-slots is {s}"
  | some s, none => .ok (s, List.replicate s 0)
  | none, some init => .ok (init.length, init)
  | none, none => .ok (0, [])

/-- Encode a `FunctionSpec` into the `PublishFunction` JSON expected by `ix-contract-server`. -/
def publishFunctionJson (spec : FunctionSpec) : Json :=
  match spec.stateMode? with
  | none =>
    Json.mkObj [("name", Json.str spec.name)]
  | some .stateless =>
    Json.mkObj [("name", Json.str spec.name), ("mode", Json.str "stateless")]
  | some .directNat =>
    Json.mkObj [("name", Json.str spec.name), ("mode", Json.str "directNat")]
  | some (.predicate k acceptTag) =>
    Json.mkObj [
      ("name", Json.str spec.name),
      ("mode", Json.str "predicate"),
      ("state_slots", toJson k),
      ("accept_tag", toJson acceptTag)
    ]

/-- Encode the `POST /publish` JSON payload expected by `ix-contract-server`. -/
def publishRequestJson (src : String) (prelude : PreludeTag) (stateSlots : Nat)
    (initialState : List Nat) (specs : List FunctionSpec) : Json :=
  Json.mkObj [
    ("source", Json.str src),
    ("prelude", Json.str prelude.toString),
    ("state_slots", toJson stateSlots),
    ("initial_state", toJson initialState),
    ("functions", Json.arr (specs.map publishFunctionJson).toArray)
  ]

/-- Map a `TransitionOutput` to the `(output_kind, output_value)` wire pair expected by
`ix-contract-server`. -/
def transitionOutputKindAndValue : TransitionOutput → String × Nat
  | .nat v => ("nat", v)
  | .enum tag => ("enum", tag)
  | .unit => ("unit", 0)

/-- Encode a `VerifiedTransition` into the exact `TransitionCheckResult` JSON expected by
`ix-contract-server` on `check-transition --json`. -/
def transitionCheckJson (vt : VerifiedTransition) : Json :=
  let (outputKind, outputValue) := transitionOutputKindAndValue vt.output
  Json.mkObj [
    ("ok", Json.bool true),
    ("old_state", toJson vt.oldState),
    ("new_state", toJson vt.newState),
    ("vk_digest", Json.str vt.vkDigest.toHex),
    ("entry_idx", toJson vt.entryIdx),
    ("action_args", toJson vt.actionArgs),
    ("output_kind", Json.str outputKind),
    ("output_value", toJson outputValue)
  ]

/-- Encode the `POST /contracts/<id>/submit` JSON payload expected by `ix-contract-server`. -/
def submitRequestJson (fnName : String) (claimsBytes proofBytes : ByteArray) : Json :=
  Json.mkObj [
    ("fn", Json.str fnName),
    ("claims_hex", Json.str (bytesToHex claimsBytes)),
    ("proof_hex", Json.str (bytesToHex proofBytes))
  ]

/-- Decode raw prover output words against a function's `ContractAbi`. -/
def decodeOutputWords (abi : ContractAbi) (outWords : List Nat) :
    Except String TransitionOutput :=
  match abi with
  | .nat _ =>
    match outWords with
    | [v] => .ok (.nat v)
    | _ => .error s!"Nat ABI expects 1 output word, got {outWords.length}"
  | .enum _ _ ctorNames _ =>
    if ctorNames.length == 1 then
      match outWords with
      | [] => .ok (.enum 0)
      | _ => .error s!"1-constructor enum ABI expects 0 output words, got {outWords.length}"
    else
      match outWords with
      | [tag] =>
        if tag < ctorNames.length then .ok (.enum tag)
        else .error s!"enum tag {tag} out of range for {ctorNames.length} constructors"
      | _ => .error s!"multi-constructor enum ABI expects 1 output word, got {outWords.length}"
  | .predicate _ =>
    match outWords with
    | [] => .ok .unit
    | _ => .error s!"predicate ABI expects 0 output words, got {outWords.length}"

/-- Format a `StateMode` concisely for CLI summaries. -/
def formatStateMode : StateMode → String
  | .predicate k tag => s!"predicate(slots={k}, accept_tag={tag})"
  | .directNat => "directNat"
  | .stateless => "stateless"

/-- Format a `ContractAbi` concisely for CLI summaries. -/
def formatAbi : ContractAbi → String
  | .nat a => s!"Nat^{a} -> Nat"
  | .enum a ind ctorNames _ => s!"Nat^{a} -> Enum#{ind}({", ".intercalate ctorNames})"
  | .predicate a => s!"Nat^{a} -> Unit"

/-- Format a decoded `TransitionOutput` (including enum constructor name when available). -/
def formatOutput (abi : ContractAbi) (out : TransitionOutput) : String :=
  match abi, out with
  | _, .nat v => s!"{v} (Nat)"
  | .enum _ _ ctorNames _, .enum tag =>
    let ctor := ctorNames[tag]?.getD s!"<tag {tag}>"
    s!"{ctor} (enum tag {tag})"
  | _, .enum tag => s!"enum tag {tag}"
  | _, .unit => "() (unit)"

/-- Format a natural-number list as `[a, b, c]`. -/
def formatNatList (ns : List Nat) : String :=
  "[" ++ ", ".intercalate (ns.map toString) ++ "]"

/-- Build full call arguments for `exec` given `StateMode`, live `currentState`, optional
`newState?`, and `actionArgs`. -/
def buildExecCallArgs (fnName : String) (mode : StateMode) (arity : Nat)
    (currentState : List Nat) (newState? : Option (List Nat)) (actionArgs : List Nat) :
    Except String (List Nat) := do
  let fullArgs ←
    match mode with
    | .predicate k _ =>
      let newState ←
        match newState? with
        | some ns => pure ns
        | none =>
          throw s!"exec ({fnName}): predicate mode with {k} state slot(s) requires --new-state N,N,..."
      if currentState.length != k then
        throw s!"exec ({fnName}): server state length ({currentState.length}) != expected state slots ({k})"
      if newState.length != k then
        throw s!"exec ({fnName}): --new-state length ({newState.length}) != expected state slots ({k})"
      pure (currentState ++ newState ++ actionArgs)
    | .directNat =>
      if newState?.isSome then
        throw s!"exec ({fnName}): --new-state is not used in directNat mode (new state is computed by the function)"
      if currentState.length != 1 then
        throw s!"exec ({fnName}): directNat mode expects 1 server state slot, got {currentState.length}"
      pure (currentState ++ actionArgs)
    | .stateless =>
      if newState?.isSome then
        throw s!"exec ({fnName}): --new-state is not used in stateless mode"
      pure actionArgs
  if fullArgs.length != arity then
    throw s!"exec ({fnName}): constructed {fullArgs.length} argument(s), but function arity is {arity}"
  return fullArgs

/-! ## Subcommand Option Structures & Pure Parsers -/

structure CompileOpts where
  file? : Option String := none
  fnsRev : List FunctionSpec := []
  prelude : PreludeTag := .certifiedNatBool
  stateSlots? : Option Nat := none
  init? : Option (List Nat) := none
  out? : Option String := none
  deriving BEq, Repr

def parseCompileArgs : List String → CompileOpts → Except String CompileOpts
  | [], o => .ok o
  | "--fn" :: specStr :: rest, o => do
    let spec ← parseFunctionSpec specStr
    parseCompileArgs rest { o with fnsRev := spec :: o.fnsRev }
  | "--fn" :: [], _ => .error "compile: missing value for --fn"
  | "--prelude" :: pStr :: rest, o =>
    match PreludeTag.parse? pStr with
    | some tag => parseCompileArgs rest { o with prelude := tag }
    | none => .error s!"compile: invalid --prelude '{pStr}' (expected none, nat-bool, certifiedNatBool, blake3, or certifiedBlake3)"
  | "--prelude" :: [], _ => .error "compile: missing value for --prelude"
  | "--state-slots" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parseCompileArgs rest { o with stateSlots? := some n }
    | none => .error s!"compile: invalid --state-slots '{nStr}' (expected natural number)"
  | "--state-slots" :: [], _ => .error "compile: missing value for --state-slots"
  | "--init" :: csv :: rest, o => do
    let init ← parseNatCsv csv
    parseCompileArgs rest { o with init? := some init }
  | "--init" :: [], _ => .error "compile: missing value for --init"
  | "--out" :: dir :: rest, o => parseCompileArgs rest { o with out? := some dir }
  | "--out" :: [], _ => .error "compile: missing value for --out"
  | "-o" :: dir :: rest, o => parseCompileArgs rest { o with out? := some dir }
  | "-o" :: [], _ => .error "compile: missing value for -o"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"compile: unknown flag '{arg}'"
    else if o.file?.isNone then parseCompileArgs rest { o with file? := some arg }
    else .error s!"compile: unexpected positional argument '{arg}'"

structure StoreTargetOpts where
  target? : Option String := none
  store? : Option String := none
  deriving BEq, Repr

def parseStoreTargetArgs (cmd : String) : List String → StoreTargetOpts → Except String StoreTargetOpts
  | [], o => .ok o
  | "--store" :: dir :: rest, o => parseStoreTargetArgs cmd rest { o with store? := some dir }
  | "--store" :: [], _ => .error s!"{cmd}: missing value for --store"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"{cmd}: unknown flag '{arg}'"
    else if o.target?.isNone then parseStoreTargetArgs cmd rest { o with target? := some arg }
    else .error s!"{cmd}: unexpected positional argument '{arg}'"

def parseListArgs : List String → Option String → Except String (Option String)
  | [], store? => .ok store?
  | "--store" :: dir :: rest, _ => parseListArgs rest (some dir)
  | "--store" :: [], _ => .error "list: missing value for --store"
  | arg :: _, _ => .error s!"list: unexpected argument '{arg}'"

structure CallOpts where
  target? : Option String := none
  fnName? : Option String := none
  args : List Nat := []
  store? : Option String := none
  prover? : Option String := none
  deriving BEq, Repr

def parseCallArgs : List String → CallOpts → Except String CallOpts
  | [], o => .ok o
  | "--args" :: csv :: rest, o => do
    let ns ← parseNatCsv csv
    parseCallArgs rest { o with args := ns }
  | "--args" :: [], _ => .error "call: missing value for --args"
  | "--store" :: dir :: rest, o => parseCallArgs rest { o with store? := some dir }
  | "--store" :: [], _ => .error "call: missing value for --store"
  | "--prover" :: bin :: rest, o => parseCallArgs rest { o with prover? := some bin }
  | "--prover" :: [], _ => .error "call: missing value for --prover"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"call: unknown flag '{arg}'"
    else if o.target?.isNone then parseCallArgs rest { o with target? := some arg }
    else if o.fnName?.isNone then parseCallArgs rest { o with fnName? := some arg }
    else .error s!"call: unexpected positional argument '{arg}'"

structure ProveOpts where
  target? : Option String := none
  fnName? : Option String := none
  args : List Nat := []
  out? : Option String := none
  store? : Option String := none
  prover? : Option String := none
  deriving BEq, Repr

def parseProveArgs : List String → ProveOpts → Except String ProveOpts
  | [], o => .ok o
  | "--args" :: csv :: rest, o => do
    let ns ← parseNatCsv csv
    parseProveArgs rest { o with args := ns }
  | "--args" :: [], _ => .error "prove: missing value for --args"
  | "--out" :: dir :: rest, o => parseProveArgs rest { o with out? := some dir }
  | "--out" :: [], _ => .error "prove: missing value for --out"
  | "-o" :: dir :: rest, o => parseProveArgs rest { o with out? := some dir }
  | "-o" :: [], _ => .error "prove: missing value for -o"
  | "--store" :: dir :: rest, o => parseProveArgs rest { o with store? := some dir }
  | "--store" :: [], _ => .error "prove: missing value for --store"
  | "--prover" :: bin :: rest, o => parseProveArgs rest { o with prover? := some bin }
  | "--prover" :: [], _ => .error "prove: missing value for --prover"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"prove: unknown flag '{arg}'"
    else if o.target?.isNone then parseProveArgs rest { o with target? := some arg }
    else if o.fnName?.isNone then parseProveArgs rest { o with fnName? := some arg }
    else .error s!"prove: unexpected positional argument '{arg}'"

structure VerifyOpts where
  target? : Option String := none
  proofDir? : Option String := none
  fnName? : Option String := none
  store? : Option String := none
  deriving BEq, Repr

def parseVerifyArgs : List String → VerifyOpts → Except String VerifyOpts
  | [], o => .ok o
  | "--fn" :: name :: rest, o => parseVerifyArgs rest { o with fnName? := some name }
  | "--fn" :: [], _ => .error "verify: missing value for --fn"
  | "--store" :: dir :: rest, o => parseVerifyArgs rest { o with store? := some dir }
  | "--store" :: [], _ => .error "verify: missing value for --store"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"verify: unknown flag '{arg}'"
    else if o.target?.isNone then parseVerifyArgs rest { o with target? := some arg }
    else if o.proofDir?.isNone then parseVerifyArgs rest { o with proofDir? := some arg }
    else .error s!"verify: unexpected positional argument '{arg}'"

structure CheckTransitionOpts where
  target? : Option String := none
  fnName? : Option String := none
  state? : Option (List Nat) := none
  claims? : Option String := none
  proof? : Option String := none
  store? : Option String := none
  asJson : Bool := false
  deriving BEq, Repr

def parseCheckTransitionArgs :
    List String → CheckTransitionOpts → Except String CheckTransitionOpts
  | [], o => .ok o
  | "--state" :: csv :: rest, o => do
    let st ← parseNatCsv csv
    parseCheckTransitionArgs rest { o with state? := some st }
  | "--state" :: [], _ => .error "check-transition: missing value for --state"
  | "--claims" :: path :: rest, o => parseCheckTransitionArgs rest { o with claims? := some path }
  | "--claims" :: [], _ => .error "check-transition: missing value for --claims"
  | "--proof" :: path :: rest, o => parseCheckTransitionArgs rest { o with proof? := some path }
  | "--proof" :: [], _ => .error "check-transition: missing value for --proof"
  | "--store" :: dir :: rest, o => parseCheckTransitionArgs rest { o with store? := some dir }
  | "--store" :: [], _ => .error "check-transition: missing value for --store"
  | "--json" :: rest, o => parseCheckTransitionArgs rest { o with asJson := true }
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"check-transition: unknown flag '{arg}'"
    else if o.target?.isNone then parseCheckTransitionArgs rest { o with target? := some arg }
    else if o.fnName?.isNone then parseCheckTransitionArgs rest { o with fnName? := some arg }
    else .error s!"check-transition: unexpected positional argument '{arg}'"

structure PublishOpts where
  file? : Option String := none
  fnsRev : List FunctionSpec := []
  prelude : PreludeTag := .certifiedNatBool
  stateSlots? : Option Nat := none
  init? : Option (List Nat) := none
  server? : Option String := none
  prover? : Option String := none
  deriving BEq, Repr

def parsePublishArgs : List String → PublishOpts → Except String PublishOpts
  | [], o => .ok o
  | "--fn" :: specStr :: rest, o => do
    let spec ← parseFunctionSpec specStr
    parsePublishArgs rest { o with fnsRev := spec :: o.fnsRev }
  | "--fn" :: [], _ => .error "publish: missing value for --fn"
  | "--prelude" :: pStr :: rest, o =>
    match PreludeTag.parse? pStr with
    | some tag => parsePublishArgs rest { o with prelude := tag }
    | none => .error s!"publish: invalid --prelude '{pStr}' (expected none, nat-bool, certifiedNatBool, blake3, or certifiedBlake3)"
  | "--prelude" :: [], _ => .error "publish: missing value for --prelude"
  | "--state-slots" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parsePublishArgs rest { o with stateSlots? := some n }
    | none => .error s!"publish: invalid --state-slots '{nStr}' (expected natural number)"
  | "--state-slots" :: [], _ => .error "publish: missing value for --state-slots"
  | "--init" :: csv :: rest, o => do
    let init ← parseNatCsv csv
    parsePublishArgs rest { o with init? := some init }
  | "--init" :: [], _ => .error "publish: missing value for --init"
  | "--server" :: url :: rest, o => parsePublishArgs rest { o with server? := some url }
  | "--server" :: [], _ => .error "publish: missing value for --server"
  | "--prover" :: bin :: rest, o => parsePublishArgs rest { o with prover? := some bin }
  | "--prover" :: [], _ => .error "publish: missing value for --prover"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"publish: unknown flag '{arg}'"
    else if o.file?.isNone then parsePublishArgs rest { o with file? := some arg }
    else .error s!"publish: unexpected positional argument '{arg}'"

structure ServerContractOpts where
  contractId? : Option String := none
  store? : Option String := none
  server? : Option String := none
  prover? : Option String := none
  deriving BEq, Repr

def parseServerContractArgs (cmd : String) :
    List String → ServerContractOpts → Except String ServerContractOpts
  | [], o => .ok o
  | "--store" :: dir :: rest, o => parseServerContractArgs cmd rest { o with store? := some dir }
  | "--store" :: [], _ => .error s!"{cmd}: missing value for --store"
  | "--server" :: url :: rest, o => parseServerContractArgs cmd rest { o with server? := some url }
  | "--server" :: [], _ => .error s!"{cmd}: missing value for --server"
  | "--prover" :: bin :: rest, o => parseServerContractArgs cmd rest { o with prover? := some bin }
  | "--prover" :: [], _ => .error s!"{cmd}: missing value for --prover"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"{cmd}: unknown flag '{arg}'"
    else if o.contractId?.isNone then parseServerContractArgs cmd rest { o with contractId? := some arg }
    else .error s!"{cmd}: unexpected positional argument '{arg}'"

structure SubmitOpts where
  contractId? : Option String := none
  proofDir? : Option String := none
  fnName? : Option String := none
  store? : Option String := none
  server? : Option String := none
  prover? : Option String := none
  deriving BEq, Repr

def parseSubmitArgs : List String → SubmitOpts → Except String SubmitOpts
  | [], o => .ok o
  | "--fn" :: name :: rest, o => parseSubmitArgs rest { o with fnName? := some name }
  | "--fn" :: [], _ => .error "submit: missing value for --fn"
  | "--store" :: dir :: rest, o => parseSubmitArgs rest { o with store? := some dir }
  | "--store" :: [], _ => .error "submit: missing value for --store"
  | "--server" :: url :: rest, o => parseSubmitArgs rest { o with server? := some url }
  | "--server" :: [], _ => .error "submit: missing value for --server"
  | "--prover" :: bin :: rest, o => parseSubmitArgs rest { o with prover? := some bin }
  | "--prover" :: [], _ => .error "submit: missing value for --prover"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"submit: unknown flag '{arg}'"
    else if o.contractId?.isNone then parseSubmitArgs rest { o with contractId? := some arg }
    else if o.proofDir?.isNone then parseSubmitArgs rest { o with proofDir? := some arg }
    else .error s!"submit: unexpected positional argument '{arg}'"

structure ExecOpts where
  contractId? : Option String := none
  fnName? : Option String := none
  newState? : Option (List Nat) := none
  args : List Nat := []
  store? : Option String := none
  server? : Option String := none
  prover? : Option String := none
  deriving BEq, Repr

def parseExecArgs : List String → ExecOpts → Except String ExecOpts
  | [], o => .ok o
  | "--new-state" :: csv :: rest, o => do
    let ns ← parseNatCsv csv
    parseExecArgs rest { o with newState? := some ns }
  | "--new-state" :: [], _ => .error "exec: missing value for --new-state"
  | "--args" :: csv :: rest, o => do
    let ns ← parseNatCsv csv
    parseExecArgs rest { o with args := ns }
  | "--args" :: [], _ => .error "exec: missing value for --args"
  | "--store" :: dir :: rest, o => parseExecArgs rest { o with store? := some dir }
  | "--store" :: [], _ => .error "exec: missing value for --store"
  | "--server" :: url :: rest, o => parseExecArgs rest { o with server? := some url }
  | "--server" :: [], _ => .error "exec: missing value for --server"
  | "--prover" :: bin :: rest, o => parseExecArgs rest { o with prover? := some bin }
  | "--prover" :: [], _ => .error "exec: missing value for --prover"
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"exec: unknown flag '{arg}'"
    else if o.contractId?.isNone then parseExecArgs rest { o with contractId? := some arg }
    else if o.fnName?.isNone then parseExecArgs rest { o with fnName? := some arg }
    else .error s!"exec: unexpected positional argument '{arg}'"

/-! ## IO Environment, Process, Temp-Dir, and HTTP Helpers -/

private def resolveStoreDir (store? : Option String) : IO System.FilePath :=
  match store? with
  | some p => return System.FilePath.mk p
  | none => defaultStoreDir

private def resolveServerUrl (server? : Option String) : IO String := do
  match server? with
  | some u =>
    let trimmed := u.trimAscii.toString
    if trimmed.isEmpty then
      throw <| IO.userError "--server URL must be non-empty"
    return stripTrailingSlashes trimmed
  | none =>
    match ← IO.getEnv "IX_CONTRACT_SERVER" with
    | some u =>
      let trimmed := u.trimAscii.toString
      if !trimmed.isEmpty then
        return stripTrailingSlashes trimmed
    | none => pure ()
    return "http://127.0.0.1:8787"

private def isRegularFile (p : System.FilePath) : IO Bool := do
  if !(← p.pathExists) then return false
  return !(← p.isDir)

/-- Locate `ix-contract-prover`:
1. explicit `--prover` flag;
2. `$IX_CONTRACT_PROVER` environment variable;
3. `./target/release/ix-contract-prover`;
4. `../target/release/ix-contract-prover`. -/
def resolveProverBin (prover? : Option String) : IO String := do
  if let some p := prover? then
    let trimmed := p.trimAscii.toString
    if trimmed.isEmpty then
      throw <| IO.userError "--prover path must be non-empty"
    return trimmed
  if let some envBin ← IO.getEnv "IX_CONTRACT_PROVER" then
    let trimmed := envBin.trimAscii.toString
    if !trimmed.isEmpty then
      return trimmed
  for candidate in ["./target/release/ix-contract-prover", "../target/release/ix-contract-prover"] do
    if ← isRegularFile (System.FilePath.mk candidate) then
      return candidate
  throw <| IO.userError
    "could not locate 'ix-contract-prover' binary (checked --prover, $IX_CONTRACT_PROVER, \
./target/release/ix-contract-prover, ../target/release/ix-contract-prover).\n\
Build it from the repository root with:\n  \
cargo build --release -p aiur --features parallel --bin ix-contract-prover"

private def combineStderrStdout (stderr stdout : String) : String :=
  let e := stderr.trimAscii.toString
  let o := stdout.trimAscii.toString
  if !e.isEmpty && !o.isEmpty then s!"{e}\n{o}"
  else if !e.isEmpty then e
  else if !o.isEmpty then o
  else "empty output"

private def runProver (proverBin : String) (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := proverBin, args }
  if out.exitCode != 0 then
    let sub := args[0]?.getD ""
    let detail := combineStderrStdout out.stderr out.stdout
    throw <| IO.userError s!"ix-contract-prover {sub} failed (exit {out.exitCode}): {detail}"
  return out.stdout

private def withTempDir {α : Type} (label : String) (k : System.FilePath → IO α) : IO α := do
  let base ←
    match ← IO.getEnv "TMPDIR" with
    | some d =>
      let t := d.trimAscii.toString
      pure (if t.isEmpty then System.FilePath.mk "/tmp" else System.FilePath.mk t)
    | none => pure (System.FilePath.mk "/tmp")
  let ns ← IO.monoNanosNow
  let mut chosen? : Option System.FilePath := none
  for attempt in [:32] do
    if chosen?.isNone then
      let cand := base / s!"ix-contract-{label}-{ns}-{attempt}"
      if !(← cand.pathExists) then
        IO.FS.createDirAll cand
        chosen? := some cand
  let dir ←
    match chosen? with
    | some d => pure d
    | none => throw <| IO.userError s!"failed to allocate unique temporary directory under '{base}'"
  try
    k dir
  finally
    try
      IO.FS.removeDirAll dir
    catch _ =>
      pure ()

private def parseJsonText (ctx raw : String) : IO Json :=
  IO.ofExcept <| (Json.parse raw).mapError fun e => s!"{ctx}: invalid JSON: {e}"

private def httpGetToFile (proverBin baseUrl path : String) (outPath : System.FilePath) : IO Unit := do
  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  let url := s!"{stripTrailingSlashes baseUrl}{path}"
  let _ ← runProver proverBin #["http", "--method", "GET", "--url", url, "--out-file", outPath.toString]

private def httpGetJson (proverBin baseUrl path : String) : IO Json := do
  let url := s!"{stripTrailingSlashes baseUrl}{path}"
  let raw ← runProver proverBin #["http", "--method", "GET", "--url", url]
  parseJsonText s!"GET {path}" raw

private def httpPostJson (proverBin baseUrl path : String) (body : Json) : IO Json := do
  withTempDir "http" fun tmpDir => do
    let reqPath := tmpDir / "body.json"
    IO.FS.writeFile reqPath body.compress
    let url := s!"{stripTrailingSlashes baseUrl}{path}"
    let raw ← runProver proverBin
      #["http", "--method", "POST", "--url", url, "--body-file", reqPath.toString]
    parseJsonText s!"POST {path}" raw

private def resolveContractIdForServer (store? : Option String) (target : String) : IO String := do
  if isValidContractId target then
    return target
  let storeDir ← resolveStoreDir store?
  let dir ← resolveContractDir storeDir target
  let manifest ← readManifest dir
  return manifest.contractId

private def requireFnManifest (manifest : ContractManifest) (fnName : String) :
    IO FunctionManifest := do
  match manifest.findFn? fnName with
  | some f => return f
  | none =>
    let avail := ", ".intercalate (manifest.functions.map (·.name))
    throw <| IO.userError
      s!"function '{fnName}' not found in contract {manifest.contractId} (available: {avail})"

private def readVerifiedVkBytes (bundleDir : System.FilePath) (fnManifest : FunctionManifest) :
    IO ByteArray := do
  let vkRel ← IO.ofExcept <|
    (validateRelPath fnManifest.vkPath).mapError fun e =>
      s!"unsafe vk_path for '{fnManifest.name}': {e}"
  let vkBytes ← IO.FS.readBinFile (bundleDir / vkRel)
  let got := blake3Addr vkBytes
  unless got == fnManifest.binding.vkDigest do
    throw <| IO.userError
      s!"{fnManifest.name}: .vk BLAKE3 digest mismatch (got {got}, expected {fnManifest.binding.vkDigest})"
  return vkBytes

private def printManifestSummary (manifest : ContractManifest) (header : String)
    (bundleDir? : Option System.FilePath := none) : IO Unit := do
  IO.println header
  if let some dir := bundleDir? then
    IO.println s!"  bundle_dir:    {dir}"
  IO.println s!"  contract_id:   {manifest.contractId}"
  IO.println s!"  source_addr:   {manifest.sourceAddr}"
  IO.println s!"  syntax_addr:   {manifest.syntaxAddr}"
  IO.println s!"  env_root:      {manifest.envRoot}"
  IO.println s!"  prelude:       {manifest.prelude}"
  IO.println s!"  state_slots:   {manifest.stateSlots}"
  IO.println s!"  initial_state: {formatNatList manifest.initialState}"
  IO.println s!"  functions ({manifest.functions.length}):"
  for f in manifest.functions do
    let b := f.binding
    IO.println s!"    - {f.name}: mode={formatStateMode f.stateMode}, entry_idx={b.entryIdx}, abi={formatAbi b.abi}, has_fixed_tables={b.hasFixedTables}"
    IO.println s!"      vk_digest:      {b.vkDigest}"
    IO.println s!"      package_digest: {b.packageDigest}"

private def loadProofDirSpec (proofDir : System.FilePath) (expectedContractId? : Option String)
    (fnOverride? : Option String) : IO (String × System.FilePath × System.FilePath × Option ProofMetadata) := do
  let callJsonPath := proofDir / "call.json"
  if ← isRegularFile callJsonPath then
    let raw ← IO.FS.readFile callJsonPath
    let json ← parseJsonText callJsonPath.toString raw
    let callMeta ← IO.ofExcept <|
      (fromJson? json : Except String ProofMetadata).mapError fun e =>
        s!"invalid {callJsonPath}: {e}"
    if let some expId := expectedContractId? then
      unless callMeta.contractId == expId do
        throw <| IO.userError
          s!"proof call.json contract_id ({callMeta.contractId}) != target contract_id ({expId})"
    let fnName ←
      match fnOverride? with
      | some ov =>
        unless ov == callMeta.fnName do
          throw <| IO.userError s!"--fn '{ov}' does not match call.json fn_name '{callMeta.fnName}'"
        pure ov
      | none => pure callMeta.fnName
    let claimsRel ← IO.ofExcept (validateRelPath callMeta.claimsFile)
    let proofRel ← IO.ofExcept (validateRelPath callMeta.proofFile)
    return (fnName, proofDir / claimsRel, proofDir / proofRel, some callMeta)
  else
    let fnName ←
      match fnOverride? with
      | some name => pure name
      | none =>
        throw <| IO.userError
          s!"'{callJsonPath}' not found; pass --fn NAME explicitly"
    return (fnName, proofDir / "claims.bin", proofDir / "proof.bin", none)

private def checkBindingFieldEq (ctx fnName fieldName : String) {α : Type} [BEq α] [ToString α]
    (got expected : α) : IO Unit := do
  unless got == expected do
    throw <| IO.userError
      s!"{ctx} ({fnName}): binding.{fieldName} mismatch (server={expected}, recompiled={got})"

/-! ## Subcommand Implementations -/

/-- `compile <file.ix> --fn <name[:spec]>... [--prelude ...] [--state-slots N] [--init ...] --out <dir>` -/
def cmdCompile (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseCompileArgs args {})
  let filePath ←
    match o.file? with
    | some f => pure f
    | none => throw <| IO.userError "compile: missing <file.ix>"
  let outDir ←
    match o.out? with
    | some d => pure d
    | none => throw <| IO.userError "compile: missing --out <dir>"
  let specs := o.fnsRev.reverse
  if specs.isEmpty then
    throw <| IO.userError "compile: at least one --fn <name[:spec]> is required"
  let (stateSlots, initialState) ← IO.ofExcept (resolveStateSlotsAndInit o.stateSlots? o.init?)
  let src ← IO.FS.readFile (System.FilePath.mk filePath)
  let fnNames := specs.map (·.name)
  let opts : CompileOptions := { fileName := filePath, prelude := o.prelude.toPreludeMode }
  let (fe, arts) ← IO.ofExcept (compileContractFunctionsFromString src fnNames opts)
  let outPath := System.FilePath.mk outDir
  let manifest ← writeBundle outPath src fe o.prelude stateSlots initialState (specs.zip arts)
  printManifestSummary manifest "Compiled certified smart-contract bundle:" (some outPath)

/-- `verify-bundle <dir> [--store DIR]` -/
def cmdVerifyBundle (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseStoreTargetArgs "verify-bundle" args {})
  let target ←
    match o.target? with
    | some t => pure t
    | none => throw <| IO.userError "verify-bundle: missing <dir>"
  let storeDir ← resolveStoreDir o.store?
  let bundleDir ← resolveContractDir storeDir target
  let manifest ← verifyBundleAgainstSource bundleDir
  printManifestSummary manifest "OK: bundle verified trustlessly against source.ix:" (some bundleDir)

/-- `list [--store DIR]` -/
def cmdList (args : List String) : IO Unit := do
  let store? ← IO.ofExcept (parseListArgs args none)
  let storeDir ← resolveStoreDir store?
  let contracts ← listInstalledContracts storeDir
  if contracts.isEmpty then
    IO.println s!"No contracts installed in {storeDir}."
    return
  IO.println s!"Installed contracts in {storeDir} ({contracts.length}):"
  for m in contracts do
    let fnSummary := ", ".intercalate <| m.functions.map fun f =>
      s!"{f.name} ({formatStateMode f.stateMode})"
    IO.println s!"  {m.contractId}  slots={m.stateSlots}  init={formatNatList m.initialState}  fns=[{fnSummary}]"

/-- `info <contract-or-dir> [--store DIR]` -/
def cmdInfo (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseStoreTargetArgs "info" args {})
  let target ←
    match o.target? with
    | some t => pure t
    | none => throw <| IO.userError "info: missing <contract-or-dir>"
  let storeDir ← resolveStoreDir o.store?
  let bundleDir ← resolveContractDir storeDir target
  let manifest ← readManifest bundleDir
  printManifestSummary manifest "Smart-contract manifest:" (some bundleDir)

/-- `call <contract-or-dir> <fn> [--args N,N,...] [--store DIR] [--prover BIN]` -/
def cmdCall (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseCallArgs args {})
  let target ←
    match o.target? with
    | some t => pure t
    | none => throw <| IO.userError "call: missing <contract-or-dir>"
  let fnName ←
    match o.fnName? with
    | some f => pure f
    | none => throw <| IO.userError "call: missing <fn>"
  let storeDir ← resolveStoreDir o.store?
  let bundleDir ← resolveContractDir storeDir target
  let manifest ← readManifest bundleDir
  let fnManifest ← requireFnManifest manifest fnName
  unless o.args.length == fnManifest.binding.arity do
    throw <| IO.userError
      s!"call ({fnName}): got {o.args.length} argument(s), expected arity {fnManifest.binding.arity}"
  let _ ← readFunctionArtifacts bundleDir fnManifest
  let ixaRel ← IO.ofExcept (validateRelPath fnManifest.ixaPath)
  let ixaPath := bundleDir / ixaRel
  let proverBin ← resolveProverBin o.prover?
  let stdout ← runProver proverBin
    #["exec", "--ixa", ixaPath.toString, "--args", formatNatCsv o.args]
  let json ← parseJsonText "ix-contract-prover exec" stdout
  let entryIdx ← IO.ofExcept (json.getObjValAs? Nat "entry_idx")
  unless entryIdx == fnManifest.binding.entryIdx do
    throw <| IO.userError
      s!"call ({fnName}): prover entry_idx ({entryIdx}) != manifest entry_idx ({fnManifest.binding.entryIdx})"
  let outWords ← IO.ofExcept (json.getObjValAs? (List Nat) "output")
  let decoded ← IO.ofExcept (decodeOutputWords fnManifest.binding.abi outWords)
  IO.println s!"contract_id: {manifest.contractId}"
  IO.println s!"fn:          {fnManifest.name} (entry_idx={entryIdx})"
  IO.println s!"args:        {formatNatList o.args}"
  IO.println s!"output:      {formatOutput fnManifest.binding.abi decoded}"
  IO.println s!"raw_output:  {formatNatList outWords}"

/-- `prove <contract-or-dir> <fn> [--args N,N,...] --out <proof-dir> [--store DIR] [--prover BIN]` -/
def cmdProve (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseProveArgs args {})
  let target ←
    match o.target? with
    | some t => pure t
    | none => throw <| IO.userError "prove: missing <contract-or-dir>"
  let fnName ←
    match o.fnName? with
    | some f => pure f
    | none => throw <| IO.userError "prove: missing <fn>"
  let proofDirStr ←
    match o.out? with
    | some d => pure d
    | none => throw <| IO.userError "prove: missing --out <proof-dir>"
  let storeDir ← resolveStoreDir o.store?
  let bundleDir ← resolveContractDir storeDir target
  let manifest ← readManifest bundleDir
  let fnManifest ← requireFnManifest manifest fnName
  unless o.args.length == fnManifest.binding.arity do
    throw <| IO.userError
      s!"prove ({fnName}): got {o.args.length} argument(s), expected arity {fnManifest.binding.arity}"
  let (_, vkBytes) ← readFunctionArtifacts bundleDir fnManifest
  let ixaRel ← IO.ofExcept (validateRelPath fnManifest.ixaPath)
  let vkRel ← IO.ofExcept (validateRelPath fnManifest.vkPath)
  let ixaPath := bundleDir / ixaRel
  let vkPath := bundleDir / vkRel
  let proofDir := System.FilePath.mk proofDirStr
  IO.FS.createDirAll proofDir
  let proofPath := proofDir / "proof.bin"
  let claimsPath := proofDir / "claims.bin"
  let proverMetaPath := proofDir / "prover-meta.json"
  let proverBin ← resolveProverBin o.prover?
  let stdout ← runProver proverBin #[
    "prove",
    "--ixa", ixaPath.toString,
    "--args", formatNatCsv o.args,
    "--expect-vk", vkPath.toString,
    "--out-proof", proofPath.toString,
    "--out-claims", claimsPath.toString,
    "--out-meta", proverMetaPath.toString
  ]
  let json ← parseJsonText "ix-contract-prover prove" stdout
  let proverEntryIdx ← IO.ofExcept (json.getObjValAs? Nat "entry_idx")
  let proverVkDigest ← IO.ofExcept (json.getObjValAs? String "vk_digest")
  let proverOutput ← IO.ofExcept (json.getObjValAs? (List Nat) "output")
  let proofBytesLen ← IO.ofExcept (json.getObjValAs? Nat "proof_bytes")
  let claimsBytesLen ← IO.ofExcept (json.getObjValAs? Nat "claims_bytes")
  let proveMs ← IO.ofExcept (json.getObjValAs? Nat "prove_ms")
  unless proverEntryIdx == fnManifest.binding.entryIdx do
    throw <| IO.userError
      s!"prove ({fnName}): prover entry_idx ({proverEntryIdx}) != manifest entry_idx ({fnManifest.binding.entryIdx})"
  unless proverVkDigest == fnManifest.binding.vkDigest.toHex do
    throw <| IO.userError
      s!"prove ({fnName}): prover vk_digest ({proverVkDigest}) != manifest vk_digest ({fnManifest.binding.vkDigest})"
  let claimsBytes ← IO.FS.readBinFile claimsPath
  let proofBytes ← IO.FS.readBinFile proofPath
  let vc ← IO.ofExcept (verifyCallProof fnManifest.binding vkBytes claimsBytes proofBytes)
  let expectedOut ← IO.ofExcept (expectedOutputWords fnManifest.binding.abi vc.output)
  unless expectedOut == proverOutput do
    throw <| IO.userError
      s!"prove ({fnName}): decoded claim output words ({formatNatList expectedOut}) != prover output ({formatNatList proverOutput})"
  let callMeta : ProofMetadata := {
    contractId := manifest.contractId
    fnName := fnManifest.name
    entryIdx := fnManifest.binding.entryIdx
    vkDigest := fnManifest.binding.vkDigest
    args := vc.args
    output := expectedOut
    claimsFile := "claims.bin"
    proofFile := "proof.bin"
  }
  IO.FS.writeFile (proofDir / "call.json") ((toJson callMeta).pretty ++ "\n")
  IO.println s!"OK: proved and pure-Lean verified call to '{fnManifest.name}':"
  IO.println s!"  contract_id:  {manifest.contractId}"
  IO.println s!"  vk_digest:    {fnManifest.binding.vkDigest}"
  IO.println s!"  args:         {formatNatList vc.args}"
  IO.println s!"  output:       {formatOutput fnManifest.binding.abi vc.output}"
  IO.println s!"  proof_bytes:  {proofBytesLen} (claims: {claimsBytesLen} bytes, prove_ms: {proveMs})"
  IO.println s!"  proof_dir:    {proofDir}"

/-- `verify <contract-or-dir> <proof-dir> [--fn NAME] [--store DIR]` -/
def cmdVerify (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseVerifyArgs args {})
  let target ←
    match o.target? with
    | some t => pure t
    | none => throw <| IO.userError "verify: missing <contract-or-dir>"
  let proofDirStr ←
    match o.proofDir? with
    | some d => pure d
    | none => throw <| IO.userError "verify: missing <proof-dir>"
  let storeDir ← resolveStoreDir o.store?
  let bundleDir ← resolveContractDir storeDir target
  let manifest ← readManifest bundleDir
  let proofDir := System.FilePath.mk proofDirStr
  let (fnName, claimsPath, proofPath, callMeta?) ←
    loadProofDirSpec proofDir (some manifest.contractId) o.fnName?
  let fnManifest ← requireFnManifest manifest fnName
  if let some callMeta := callMeta? then
    unless callMeta.vkDigest == fnManifest.binding.vkDigest do
      throw <| IO.userError
        s!"verify ({fnName}): call.json vk_digest ({callMeta.vkDigest}) != manifest vk_digest ({fnManifest.binding.vkDigest})"
    unless callMeta.entryIdx == fnManifest.binding.entryIdx do
      throw <| IO.userError
        s!"verify ({fnName}): call.json entry_idx ({callMeta.entryIdx}) != manifest entry_idx ({fnManifest.binding.entryIdx})"
  let (_, vkBytes) ← readFunctionArtifacts bundleDir fnManifest
  let claimsBytes ← IO.FS.readBinFile claimsPath
  let proofBytes ← IO.FS.readBinFile proofPath
  let vc ← IO.ofExcept (verifyCallProof fnManifest.binding vkBytes claimsBytes proofBytes)
  if let some callMeta := callMeta? then
    unless vc.args == callMeta.args do
      throw <| IO.userError
        s!"verify ({fnName}): verified claim args ({formatNatList vc.args}) != call.json args ({formatNatList callMeta.args})"
  IO.println s!"OK: pure-Lean STARK verification passed for '{fnManifest.name}':"
  IO.println s!"  contract_id: {manifest.contractId}"
  IO.println s!"  entry_idx:   {vc.entryIdx}"
  IO.println s!"  vk_digest:   {vc.vkDigest}"
  IO.println s!"  args:        {formatNatList vc.args}"
  IO.println s!"  output:      {formatOutput fnManifest.binding.abi vc.output}"

/-- `check-transition <contract-or-dir> <fn> --state <csv> --claims <claims.bin> --proof <proof.bin> [--store DIR] [--json]` -/
def cmdCheckTransition (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseCheckTransitionArgs args {})
  let target ←
    match o.target? with
    | some t => pure t
    | none => throw <| IO.userError "check-transition: missing <contract-or-dir>"
  let fnName ←
    match o.fnName? with
    | some f => pure f
    | none => throw <| IO.userError "check-transition: missing <fn>"
  let claimsPathStr ←
    match o.claims? with
    | some p => pure p
    | none => throw <| IO.userError "check-transition: missing --claims <claims.bin>"
  let proofPathStr ←
    match o.proof? with
    | some p => pure p
    | none => throw <| IO.userError "check-transition: missing --proof <proof.bin>"
  let storeDir ← resolveStoreDir o.store?
  let bundleDir ← resolveContractDir storeDir target
  let manifest ← readManifest bundleDir
  let fnManifest ← requireFnManifest manifest fnName
  let currentState ←
    match o.state? with
    | some st => pure st
    | none =>
      match fnManifest.stateMode with
      | .stateless => pure []
      | _ => throw <| IO.userError "check-transition: missing --state <csv>"
  let vkBytes ← readVerifiedVkBytes bundleDir fnManifest
  let claimsBytes ← IO.FS.readBinFile (System.FilePath.mk claimsPathStr)
  let proofBytes ← IO.FS.readBinFile (System.FilePath.mk proofPathStr)
  let vt ← IO.ofExcept <|
    verifyTransitionProof fnManifest.binding fnManifest.stateMode currentState
      vkBytes claimsBytes proofBytes
  if o.asJson then
    IO.println (transitionCheckJson vt).compress
  else
    IO.println s!"OK: pure-Lean state-transition verification passed for '{fnManifest.name}':"
    IO.println s!"  contract_id: {manifest.contractId}"
    IO.println s!"  mode:        {formatStateMode vt.mode}"
    IO.println s!"  transition:  {formatNatList vt.oldState} -> {formatNatList vt.newState}"
    IO.println s!"  action_args: {formatNatList vt.actionArgs}"
    IO.println s!"  output:      {formatOutput fnManifest.binding.abi vt.output}"
    IO.println s!"  vk_digest:   {vt.vkDigest}"

/-- `publish <file.ix> --fn <name[:spec]>... [--prelude ...] [--state-slots N] [--init ...] [--server URL] [--prover BIN]` -/
def cmdPublish (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parsePublishArgs args {})
  let filePath ←
    match o.file? with
    | some f => pure f
    | none => throw <| IO.userError "publish: missing <file.ix>"
  let specs := o.fnsRev.reverse
  if specs.isEmpty then
    throw <| IO.userError "publish: at least one --fn <name[:spec]> is required"
  let (stateSlots, initialState) ← IO.ofExcept (resolveStateSlotsAndInit o.stateSlots? o.init?)
  let src ← IO.FS.readFile (System.FilePath.mk filePath)
  let baseUrl ← resolveServerUrl o.server?
  let proverBin ← resolveProverBin o.prover?
  let reqBody := publishRequestJson src o.prelude stateSlots initialState specs
  let resp ← httpPostJson proverBin baseUrl "/publish" reqBody
  let contractId ← IO.ofExcept (resp.getObjValAs? String "contract_id")
  let already := (resp.getObjValAs? Bool "already_published").toOption.getD false
  let statusStr := if already then "already published" else "published"
  IO.println s!"OK: contract {statusStr} on {baseUrl}:"
  IO.println s!"  contract_id: {contractId}"
  if let .ok stateObj := resp.getObjVal? "state" then
    if let .ok st := stateObj.getObjValAs? (List Nat) "state" then
      let seq := (stateObj.getObjValAs? Nat "seq").toOption.getD 0
      IO.println s!"  state:       {formatNatList st} (seq={seq})"
  if let .ok manJson := resp.getObjVal? "manifest" then
    if let .ok manifest := (fromJson? manJson : Except String ContractManifest) then
      IO.println s!"  functions ({manifest.functions.length}):"
      for f in manifest.functions do
        IO.println s!"    - {f.name}: mode={formatStateMode f.stateMode}, vk_digest={f.binding.vkDigest}"

/-- `import <contractId> [--store DIR] [--server URL] [--prover BIN]` -/
def cmdImport (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseServerContractArgs "import" args {})
  let contractId ←
    match o.contractId? with
    | some id => pure id
    | none => throw <| IO.userError "import: missing <contractId>"
  let safeId ← IO.ofExcept (sanitizePathComponent contractId)
  unless isValidContractId safeId do
    throw <| IO.userError s!"import: contractId must be 64 lowercase hex characters, got '{contractId}'"
  let storeDir ← resolveStoreDir o.store?
  let baseUrl ← resolveServerUrl o.server?
  let proverBin ← resolveProverBin o.prover?
  withTempDir "import" fun tmpDir => do
    -- 1. Download manifest.json and source.ix from the untrusted server.
    httpGetToFile proverBin baseUrl s!"/contracts/{safeId}" (tmpDir / "manifest.json")
    let manifest ← readManifest tmpDir
    unless manifest.version == 1 do
      throw <| IO.userError s!"import: unsupported manifest version {manifest.version}"
    unless manifest.contractId == safeId do
      throw <| IO.userError
        s!"import: server manifest contract_id ({manifest.contractId}) != requested ({safeId})"
    unless manifest.contractId == manifest.sourceAddr.toHex do
      throw <| IO.userError
        s!"import: manifest contract_id ({manifest.contractId}) != source_addr ({manifest.sourceAddr})"
    unless manifest.initialState.length == manifest.stateSlots do
      throw <| IO.userError
        s!"import: manifest initial_state length ({manifest.initialState.length}) != state_slots ({manifest.stateSlots})"
    if manifest.functions.isEmpty then
      throw <| IO.userError "import: manifest contains no functions"

    let mut seenNames : List String := []
    for f in manifest.functions do
      let safeFn ← IO.ofExcept (sanitizePathComponent f.name)
      if seenNames.contains safeFn then
        throw <| IO.userError s!"import: duplicate function '{safeFn}' in manifest"
      seenNames := safeFn :: seenNames

    httpGetToFile proverBin baseUrl s!"/contracts/{safeId}/source" (tmpDir / "source.ix")
    for f in manifest.functions do
      let ixaRel ← IO.ofExcept (validateRelPath f.ixaPath)
      let vkRel ← IO.ofExcept (validateRelPath f.vkPath)
      httpGetToFile proverBin baseUrl s!"/contracts/{safeId}/fn/{f.name}/ixa" (tmpDir / ixaRel)
      httpGetToFile proverBin baseUrl s!"/contracts/{safeId}/fn/{f.name}/vk" (tmpDir / vkRel)

    -- 2. Trustlessly recompile source.ix locally in pure Lean and verify EVERY byte bit-for-bit.
    let rawSrcBytes ← IO.FS.readBinFile (tmpDir / "source.ix")
    let src ←
      match String.fromUTF8? rawSrcBytes with
      | some s => pure s
      | none => throw <| IO.userError "import: downloaded source.ix is not valid UTF-8"
    let computedSrcAddr := blake3Addr rawSrcBytes
    unless computedSrcAddr == manifest.sourceAddr do
      throw <| IO.userError
        s!"import: BLAKE3(source.ix) ({computedSrcAddr}) != manifest.source_addr ({manifest.sourceAddr})"
    unless blake3Addr src.toUTF8 == manifest.sourceAddr do
      throw <| IO.userError
        "import: source.ix UTF-8 re-encoding digest mismatch"

    let fnNames := manifest.functions.map (·.name)
    let opts : CompileOptions := { prelude := manifest.prelude.toPreludeMode }
    let (fe, arts) ←
      match compileContractFunctionsFromString src fnNames opts with
      | .ok res => pure res
      | .error e =>
        throw <| IO.userError s!"import: trustless local recompilation failed: {e}"

    unless fe.sourceAddr == manifest.sourceAddr do
      throw <| IO.userError
        s!"import: recompiled source_addr ({fe.sourceAddr}) != manifest ({manifest.sourceAddr})"
    unless fe.syntaxAddr == manifest.syntaxAddr do
      throw <| IO.userError
        s!"import: recompiled syntax_addr ({fe.syntaxAddr}) != manifest ({manifest.syntaxAddr})"
    unless fe.envRoot == manifest.envRoot do
      throw <| IO.userError
        s!"import: recompiled env_root ({fe.envRoot}) != manifest ({manifest.envRoot})"
    unless arts.length == manifest.functions.length do
      throw <| IO.userError
        s!"import: recompiled {arts.length} function(s), manifest lists {manifest.functions.length}"

    for (fnManifest, art) in manifest.functions.zip arts do
      let expected := fnManifest.binding
      let got := art.binding
      checkBindingFieldEq "import" fnManifest.name "source_addr" got.sourceAddr expected.sourceAddr
      checkBindingFieldEq "import" fnManifest.name "syntax_addr" got.syntaxAddr expected.syntaxAddr
      checkBindingFieldEq "import" fnManifest.name "env_root" got.envRoot expected.envRoot
      checkBindingFieldEq "import" fnManifest.name "target_name" got.targetName expected.targetName
      checkBindingFieldEq "import" fnManifest.name "target_addr" got.targetAddr expected.targetAddr
      checkBindingFieldEq "import" fnManifest.name "entry_name" got.entryName expected.entryName
      checkBindingFieldEq "import" fnManifest.name "entry_idx" got.entryIdx expected.entryIdx
      checkBindingFieldEq "import" fnManifest.name "arity" got.arity expected.arity
      unless got.abi == expected.abi do
        throw <| IO.userError
          s!"import ({fnManifest.name}): binding.abi mismatch (server={repr expected.abi}, recompiled={repr got.abi})"
      checkBindingFieldEq "import" fnManifest.name "package_digest" got.packageDigest expected.packageDigest
      checkBindingFieldEq "import" fnManifest.name "vk_digest" got.vkDigest expected.vkDigest
      checkBindingFieldEq "import" fnManifest.name "has_fixed_tables" got.hasFixedTables expected.hasFixedTables
      unless got == expected do
        throw <| IO.userError s!"import ({fnManifest.name}): ContractBinding struct mismatch"

      let _ ← IO.ofExcept <|
        resolveStateMode { name := fnManifest.name, stateMode? := some fnManifest.stateMode }
          manifest.stateSlots got.abi

      let (ixaBytes, vkBytes) ← readFunctionArtifacts tmpDir fnManifest
      unless ixaBytes == art.ixaBytes do
        throw <| IO.userError
          s!"import ({fnManifest.name}): downloaded .ixa does not match locally compiled .ixa bit-for-bit"
      unless vkBytes == art.vkBytes do
        throw <| IO.userError
          s!"import ({fnManifest.name}): downloaded .vk does not match locally compiled .vk bit-for-bit"
      unless KeyBridge.contractKeySafetyOk art.key do
        throw <| IO.userError
          s!"import ({fnManifest.name}): KeyBridge.contractKeySafetyOk failed on compiled key"
      unless Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk vkBytes do
        throw <| IO.userError
          s!"import ({fnManifest.name}): FixedTables.programKeyBoundsOk failed on .vk bytes"
      unless CertiFri.P3.Wire.encodeKey art.key == vkBytes do
        throw <| IO.userError
          s!"import ({fnManifest.name}): encodeKey art.key does not match .vk bytes"
      match CertiFri.P3.Wire.decodeKey vkBytes with
      | none =>
        throw <| IO.userError
          s!"import ({fnManifest.name}): CertiFri.P3.Wire.decodeKey returned none"
      | some decodedKey =>
        unless CertiFri.P3.Wire.encodeKey decodedKey == vkBytes do
          throw <| IO.userError
            s!"import ({fnManifest.name}): decodeKey/encodeKey roundtrip mismatch"
        unless decodedKey.params == art.key.params &&
               decodedKey.circuits.size == art.key.circuits.size &&
               decodedKey.preprocessedIndices == art.key.preprocessedIndices do
          throw <| IO.userError
            s!"import ({fnManifest.name}): decoded key structure mismatch with compiled key"
        unless KeyBridge.contractKeySafetyOk decodedKey do
          throw <| IO.userError
            s!"import ({fnManifest.name}): decoded key failed KeyBridge.contractKeySafetyOk"

    -- 3. Install the complete verified bundle (including locally certified contract.ixe).
    let destDir := storeDir / safeId
    let specs : List FunctionSpec := manifest.functions.map fun f =>
      { name := f.name, stateMode? := some f.stateMode }
    let installed ← writeBundle destDir src fe manifest.prelude manifest.stateSlots
      manifest.initialState (specs.zip arts)
    printManifestSummary installed
      s!"OK: imported and trustlessly verified contract from {baseUrl}:" (some destDir)

/-- `state <contractId> [--store DIR] [--server URL] [--prover BIN]` -/
def cmdState (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseServerContractArgs "state" args {})
  let target ←
    match o.contractId? with
    | some id => pure id
    | none => throw <| IO.userError "state: missing <contractId>"
  let contractId ← resolveContractIdForServer o.store? target
  let baseUrl ← resolveServerUrl o.server?
  let proverBin ← resolveProverBin o.prover?
  let resp ← httpGetJson proverBin baseUrl s!"/contracts/{contractId}/state"
  let st ← IO.ofExcept (resp.getObjValAs? (List Nat) "state")
  let seq ← IO.ofExcept (resp.getObjValAs? Nat "seq")
  let history ← IO.ofExcept (resp.getObjValAs? (List Json) "history")
  IO.println s!"contract_id: {contractId}"
  IO.println s!"seq:         {seq}"
  IO.println s!"state:       {formatNatList st}"
  IO.println s!"history ({history.length}):"
  for entry in history do
    let eSeq := (entry.getObjValAs? Nat "seq").toOption.getD 0
    let eFn := (entry.getObjValAs? String "fn").toOption.getD "?"
    let eOld := (entry.getObjValAs? (List Nat) "old_state").toOption.getD []
    let eNew := (entry.getObjValAs? (List Nat) "new_state").toOption.getD []
    let eArgs := (entry.getObjValAs? (List Nat) "action_args").toOption.getD []
    IO.println s!"  #{eSeq} {eFn}({formatNatCsv eArgs}): {formatNatList eOld} -> {formatNatList eNew}"

/-- `submit <contractId> <proof-dir> [--fn NAME] [--store DIR] [--server URL] [--prover BIN]` -/
def cmdSubmit (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseSubmitArgs args {})
  let target ←
    match o.contractId? with
    | some id => pure id
    | none => throw <| IO.userError "submit: missing <contractId>"
  let proofDirStr ←
    match o.proofDir? with
    | some d => pure d
    | none => throw <| IO.userError "submit: missing <proof-dir>"
  let contractId ← resolveContractIdForServer o.store? target
  let proofDir := System.FilePath.mk proofDirStr
  let (fnName, claimsPath, proofPath, _) ←
    loadProofDirSpec proofDir (some contractId) o.fnName?
  let claimsBytes ← IO.FS.readBinFile claimsPath
  let proofBytes ← IO.FS.readBinFile proofPath
  let baseUrl ← resolveServerUrl o.server?
  let proverBin ← resolveProverBin o.prover?
  let body := submitRequestJson fnName claimsBytes proofBytes
  let resp ← httpPostJson proverBin baseUrl s!"/contracts/{contractId}/submit" body
  let oldState ← IO.ofExcept (resp.getObjValAs? (List Nat) "old_state")
  let newState ← IO.ofExcept (resp.getObjValAs? (List Nat) "new_state")
  let seq ← IO.ofExcept (resp.getObjValAs? Nat "seq")
  let vkDigest ← IO.ofExcept (resp.getObjValAs? String "vk_digest")
  let outKind ← IO.ofExcept (resp.getObjValAs? String "output_kind")
  let outVal ← IO.ofExcept (resp.getObjValAs? Nat "output_value")
  IO.println s!"OK: transition accepted by {baseUrl}:"
  IO.println s!"  contract_id: {contractId}"
  IO.println s!"  fn:          {fnName}"
  IO.println s!"  transition:  {formatNatList oldState} -> {formatNatList newState}"
  IO.println s!"  seq:         {seq}"
  IO.println s!"  output:      {outKind}({outVal})"
  IO.println s!"  vk_digest:   {vkDigest}"

/-- `exec <contractId> <fn> [--new-state N,N,...] [--args N,N,...] [--store DIR] [--server URL] [--prover BIN]` -/
def cmdExec (args : List String) : IO Unit := do
  let o ← IO.ofExcept (parseExecArgs args {})
  let target ←
    match o.contractId? with
    | some id => pure id
    | none => throw <| IO.userError "exec: missing <contractId>"
  let fnName ←
    match o.fnName? with
    | some f => pure f
    | none => throw <| IO.userError "exec: missing <fn>"
  let storeDir ← resolveStoreDir o.store?
  let bundleDir ← resolveContractDir storeDir target
  let manifest ← readManifest bundleDir
  let fnManifest ← requireFnManifest manifest fnName
  let (_, vkBytes) ← readFunctionArtifacts bundleDir fnManifest
  let ixaRel ← IO.ofExcept (validateRelPath fnManifest.ixaPath)
  let vkRel ← IO.ofExcept (validateRelPath fnManifest.vkPath)
  let ixaPath := bundleDir / ixaRel
  let vkPath := bundleDir / vkRel
  let baseUrl ← resolveServerUrl o.server?
  let proverBin ← resolveProverBin o.prover?

  -- 1. Fetch live state from server.
  let stateResp ← httpGetJson proverBin baseUrl s!"/contracts/{manifest.contractId}/state"
  let currentState ← IO.ofExcept (stateResp.getObjValAs? (List Nat) "state")

  -- 2. Construct full call arguments according to StateMode.
  let fullArgs ← IO.ofExcept <|
    buildExecCallArgs fnManifest.name fnManifest.stateMode fnManifest.binding.arity
      currentState o.newState? o.args

  -- 3. Prove, locally pure-Lean verify transition, and submit to server.
  withTempDir "exec" fun tmpDir => do
    let proofPath := tmpDir / "proof.bin"
    let claimsPath := tmpDir / "claims.bin"
    let proverMetaPath := tmpDir / "prover-meta.json"
    let stdout ← runProver proverBin #[
      "prove",
      "--ixa", ixaPath.toString,
      "--args", formatNatCsv fullArgs,
      "--expect-vk", vkPath.toString,
      "--out-proof", proofPath.toString,
      "--out-claims", claimsPath.toString,
      "--out-meta", proverMetaPath.toString
    ]
    let proverJson ← parseJsonText "ix-contract-prover prove" stdout
    let proveMs ← IO.ofExcept (proverJson.getObjValAs? Nat "prove_ms")
    let proofBytesLen ← IO.ofExcept (proverJson.getObjValAs? Nat "proof_bytes")
    let claimsBytes ← IO.FS.readBinFile claimsPath
    let proofBytes ← IO.FS.readBinFile proofPath

    let vt ← IO.ofExcept <|
      verifyTransitionProof fnManifest.binding fnManifest.stateMode currentState
        vkBytes claimsBytes proofBytes

    let body := submitRequestJson fnManifest.name claimsBytes proofBytes
    let resp ← httpPostJson proverBin baseUrl s!"/contracts/{manifest.contractId}/submit" body
    let respOld ← IO.ofExcept (resp.getObjValAs? (List Nat) "old_state")
    let respNew ← IO.ofExcept (resp.getObjValAs? (List Nat) "new_state")
    let seq ← IO.ofExcept (resp.getObjValAs? Nat "seq")
    unless respOld == vt.oldState && respNew == vt.newState do
      throw <| IO.userError
        s!"exec ({fnManifest.name}): server transition ({formatNatList respOld} -> {formatNatList respNew}) \
!= locally verified ({formatNatList vt.oldState} -> {formatNatList vt.newState})"
    IO.println s!"OK: proved, pure-Lean verified, and committed transition on {baseUrl}:"
    IO.println s!"  contract_id: {manifest.contractId}"
    IO.println s!"  fn:          {fnManifest.name}"
    IO.println s!"  transition:  {formatNatList vt.oldState} -> {formatNatList vt.newState}"
    IO.println s!"  seq:         {seq}"
    IO.println s!"  output:      {formatOutput fnManifest.binding.abi vt.output}"
    IO.println s!"  vk_digest:   {vt.vkDigest}"
    IO.println s!"  proof_bytes: {proofBytesLen} (prove_ms: {proveMs})"

/-! ## Top-Level Dispatcher -/

def dispatch (args : List String) : IO UInt32 := do
  match args with
  | [] =>
    IO.eprintln topUsage
    return 2
  | "-h" :: _ | "--help" :: _ | "help" :: _ =>
    IO.println topUsage
    return 0
  | cmd :: rest =>
    if rest == ["-h"] || rest == ["--help"] then
      IO.println topUsage
      return 0
    try
      match cmd with
      | "compile" => cmdCompile rest
      | "verify-bundle" => cmdVerifyBundle rest
      | "list" => cmdList rest
      | "info" => cmdInfo rest
      | "call" => cmdCall rest
      | "prove" => cmdProve rest
      | "verify" => cmdVerify rest
      | "check-transition" => cmdCheckTransition rest
      | "publish" => cmdPublish rest
      | "import" => cmdImport rest
      | "state" => cmdState rest
      | "submit" => cmdSubmit rest
      | "exec" => cmdExec rest
      | other =>
        IO.eprintln s!"error: unknown subcommand '{other}'"
        IO.eprintln topUsage
        return 2
      return 0
    catch err =>
      IO.eprintln s!"error: {err.toString}"
      return 1

/-! ## Pure Unit Tests -/

section Tests

#guard stripTrailingSlashes "http://127.0.0.1:8787///" == "http://127.0.0.1:8787"
#guard stripTrailingSlashes "http://127.0.0.1:8787" == "http://127.0.0.1:8787"

#guard isValidContractId (IxCC.Ixon.Address.replicate 0xab).toHex == true
#guard isValidContractId "abcd" == false
#guard isValidContractId (String.ofList (List.replicate 64 'A')) == false

#guard (validateRelPath "fns/transfer.ixa").isOk == true
#guard (validateRelPath "claims.bin").isOk == true
#guard (validateRelPath "../escape.vk").isOk == false
#guard (validateRelPath "/abs/path").isOk == false

#guard resolveStateSlotsAndInit (some 2) (some [100, 200]) == .ok (2, [100, 200])
#guard resolveStateSlotsAndInit (some 2) none == .ok (2, [0, 0])
#guard resolveStateSlotsAndInit (some 0) (some []) == .ok (0, [])
#guard resolveStateSlotsAndInit none (some [10, 20]) == .ok (2, [10, 20])
#guard resolveStateSlotsAndInit none none == .ok (0, [])
#guard (resolveStateSlotsAndInit (some 2) (some [10])).isOk == false

#guard match parseCompileArgs
    ["vault.ix", "--fn", "transfer:pred:2:1", "--fn", "fee:stateless",
     "--prelude", "nat-bool", "--state-slots", "2", "--init", "1000,2000", "--out", "/tmp/b"] {} with
  | .ok o =>
    o.file? == some "vault.ix" &&
    o.fnsRev.reverse == [
      { name := "transfer", stateMode? := some (.predicate 2 1) },
      { name := "fee", stateMode? := some .stateless }
    ] &&
    o.prelude == .certifiedNatBool &&
    o.stateSlots? == some 2 &&
    o.init? == some [1000, 2000] &&
    o.out? == some "/tmp/b"
  | .error _ => false

#guard match parseCompileArgs
    ["merkle.ix", "--fn", "verify:stateless", "--prelude", "blake3", "--out", "/tmp/m"] {} with
  | .ok o =>
    o.file? == some "merkle.ix" &&
    o.fnsRev.reverse == [{ name := "verify", stateMode? := some .stateless }] &&
    o.prelude == .certifiedBlake3 &&
    o.out? == some "/tmp/m"
  | .error _ => false

#guard match parseCheckTransitionArgs
    ["bundle", "fee", "--state", "", "--claims", "c.bin", "--proof", "p.bin", "--json"] {} with
  | .ok o =>
    o.target? == some "bundle" &&
    o.fnName? == some "fee" &&
    o.state? == some [] &&
    o.claims? == some "c.bin" &&
    o.proof? == some "p.bin" &&
    o.asJson == true
  | .error _ => false

#guard buildExecCallArgs "transfer" (.predicate 2 1) 5 [1000, 2000] (some [900, 2100]) [100] ==
  .ok [1000, 2000, 900, 2100, 100]
#guard buildExecCallArgs "inc" .directNat 2 [42] none [5] == .ok [42, 5]
#guard buildExecCallArgs "fee" .stateless 1 [1000, 2000] none [50] == .ok [50]
#guard (buildExecCallArgs "transfer" (.predicate 2 1) 5 [1000, 2000] none [100]).isOk == false
#guard (buildExecCallArgs "inc" .directNat 2 [42] (some [47]) [5]).isOk == false

private def sampleVt : VerifiedTransition := {
  entryIdx := 0
  vkDigest := IxCC.Ixon.Address.replicate 0x11
  mode := .predicate 2 1
  oldState := [1000, 2000]
  newState := [900, 2100]
  actionArgs := [100]
  args := [1000, 2000, 900, 2100, 100]
  output := .enum 1
  claimsBytes := ByteArray.empty
}

#guard match transitionCheckJson sampleVt with
  | j =>
    j.getObjValAs? (List Nat) "old_state" == .ok [1000, 2000] &&
    j.getObjValAs? (List Nat) "new_state" == .ok [900, 2100] &&
    j.getObjValAs? String "vk_digest" == .ok (IxCC.Ixon.Address.replicate 0x11).toHex &&
    j.getObjValAs? Nat "entry_idx" == .ok 0 &&
    j.getObjValAs? (List Nat) "action_args" == .ok [100] &&
    j.getObjValAs? String "output_kind" == .ok "enum" &&
    j.getObjValAs? Nat "output_value" == .ok 1

end Tests

end IxCC.AiurBackend.SmartContract.Cli

def main (args : List String) : IO UInt32 :=
  IxCC.AiurBackend.SmartContract.Cli.dispatch args
