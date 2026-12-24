import IxCCAiur.SmartContract.Types
import Lean.Data.Json

/-! # Smart-Contract Bundle Manifest & JSON Wire Codecs (`IxCCAiur.SmartContract.Manifest`)

Pure, total, `IO`-free JSON codecs and CLI specification parsers for certified `.ix`
smart-contract bundles, state-transition modes, ABI descriptors, and proof call metadata.

All wire schemas use canonical `snake_case` field names matching `ix-contract-server`,
with zero `IO`, zero `partial`, zero `unsafe`, and strictly 0/0 TCB-clean imports.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SmartContract.Manifest

open IxCC.AiurBackend.SmartContract
open Lean (Json ToJson FromJson toJson fromJson?)

/-! ## Hex, CSV, and Address JSON Helpers -/

private def hexNibbleChar (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Encode raw bytes as lowercase hexadecimal (`2 * bs.size` characters). -/
def bytesToHex (bs : ByteArray) : String :=
  bs.data.foldl (init := "") fun acc b =>
    let n := b.toNat
    (acc.push (hexNibbleChar (n / 16))).push (hexNibbleChar (n % 16))

private def parseHexByteNibble? (b : UInt8) : Option UInt8 :=
  let n := b.toNat
  if 48 ≤ n && n ≤ 57 then some (b - 48)
  else if 97 ≤ n && n ≤ 102 then some (b - 87)
  else if 65 ≤ n && n ≤ 70 then some (b - 55)
  else none

/-- Decode a strict even-length ASCII hexadecimal string (lowercase or uppercase) into bytes. -/
def hexToBytes? (s : String) : Option ByteArray := Id.run do
  let bs := s.toUTF8
  if bs.size % 2 != 0 then
    return none
  let n := bs.size / 2
  let mut out : Array UInt8 := Array.emptyWithCapacity n
  for i in [:n] do
    let some bHi := bs[2 * i]? | return none
    let some bLo := bs[2 * i + 1]? | return none
    let some hi := parseHexByteNibble? bHi | return none
    let some lo := parseHexByteNibble? bLo | return none
    out := out.push ((hi <<< 4) ||| lo)
  return some ⟨out⟩

/-- Parse a comma-separated list of base-10 natural numbers (`""` → `.ok []`;
`"1000,2000"` → `.ok [1000, 2000]`). Rejects empty elements and non-numeric tokens. -/
def parseNatCsv (s : String) : Except String (List Nat) :=
  let trimmed := s.trimAscii.toString
  if trimmed.isEmpty then
    .ok []
  else
    (trimmed.splitOn ",").mapM fun part =>
      let tok := part.trimAscii.toString
      if tok.isEmpty then
        .error s!"parseNatCsv: empty element in '{s}'"
      else
        match tok.toNat? with
        | some n => .ok n
        | none => .error s!"parseNatCsv: invalid natural number '{tok}'"

/-- Format a list of natural numbers as a comma-separated string. -/
def formatNatCsv (ns : List Nat) : String :=
  ",".intercalate (ns.map toString)

/-- Encode a 32-byte content address as a 64-character lowercase hex JSON string. -/
def addrToJson (a : IxCC.Ixon.Address) : Lean.Json :=
  Lean.Json.str a.toHex

/-- Decode a 64-character hexadecimal JSON string into a 32-byte `IxCC.Ixon.Address`. -/
def addrFromJson? (j : Lean.Json) : Except String IxCC.Ixon.Address := do
  let s ← j.getStr?
  match hexAddr? s with
  | some a => .ok a
  | none => .error s!"expected 64-character hex address, got '{s}'"

instance : ToJson IxCC.Ixon.Address := ⟨addrToJson⟩
instance : FromJson IxCC.Ixon.Address := ⟨addrFromJson?⟩

/-! ## Core Contract Wire Codecs (`StateMode`, `TransitionOutput`, `ContractAbi`, `PreludeTag`) -/

instance : ToJson StateMode where
  toJson
    | .predicate k acceptTag =>
      Json.mkObj [
        ("kind", Json.str "predicate"),
        ("state_slots", toJson k),
        ("accept_tag", toJson acceptTag)
      ]
    | .directNat => Json.mkObj [("kind", Json.str "directNat")]
    | .stateless => Json.mkObj [("kind", Json.str "stateless")]

instance : FromJson StateMode where
  fromJson? j := do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "predicate" =>
      let stateSlots ← j.getObjValAs? Nat "state_slots"
      let acceptTag ← j.getObjValAs? Nat "accept_tag"
      .ok (.predicate stateSlots acceptTag)
    | "directNat" => .ok .directNat
    | "stateless" => .ok .stateless
    | other => .error s!"StateMode: unknown kind '{other}'"

instance : ToJson TransitionOutput where
  toJson
    | .nat v => Json.mkObj [("kind", Json.str "nat"), ("value", toJson v)]
    | .enum tag => Json.mkObj [("kind", Json.str "enum"), ("tag", toJson tag)]
    | .unit => Json.mkObj [("kind", Json.str "unit")]

instance : FromJson TransitionOutput where
  fromJson? j := do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "nat" => .nat <$> j.getObjValAs? Nat "value"
    | "enum" => .enum <$> j.getObjValAs? Nat "tag"
    | "unit" => .ok .unit
    | other => .error s!"TransitionOutput: unknown kind '{other}'"

instance : ToJson ContractAbi where
  toJson
    | .nat arity =>
      Json.mkObj [
        ("kind", Json.str "nat"),
        ("arity", toJson arity)
      ]
    | .enum arity ind ctorNames ctorAddrs =>
      Json.mkObj [
        ("kind", Json.str "enum"),
        ("arity", toJson arity),
        ("ind", toJson ind),
        ("ctor_names", toJson ctorNames),
        ("ctor_addrs", Json.arr (ctorAddrs.map addrToJson).toArray)
      ]
    | .predicate arity =>
      Json.mkObj [
        ("kind", Json.str "predicate"),
        ("arity", toJson arity)
      ]

instance : FromJson ContractAbi where
  fromJson? j := do
    let kind ← j.getObjValAs? String "kind"
    match kind with
    | "nat" =>
      let arity ← j.getObjValAs? Nat "arity"
      .ok (.nat arity)
    | "enum" =>
      let arity ← j.getObjValAs? Nat "arity"
      let ind ← j.getObjValAs? Nat "ind"
      let ctorNames ← j.getObjValAs? (List String) "ctor_names"
      let ctorAddrJsons ← j.getObjValAs? (List Json) "ctor_addrs"
      let ctorAddrs ← ctorAddrJsons.mapM addrFromJson?
      if ctorNames.length != ctorAddrs.length then
        .error s!"ContractAbi.enum: ctor_names length ({ctorNames.length}) != ctor_addrs length ({ctorAddrs.length})"
      else
        .ok (.enum arity ind ctorNames ctorAddrs)
    | "predicate" =>
      let arity ← j.getObjValAs? Nat "arity"
      .ok (.predicate arity)
    | other => .error s!"ContractAbi: unknown kind '{other}'"

/-- Serializable subset of `PreludeMode` recorded in contract bundle manifests. -/
inductive PreludeTag where
  | none
  | certifiedNatBool
  | certifiedBlake3
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Convert a serializable `PreludeTag` to the compiler's `PreludeMode`. -/
def PreludeTag.toPreludeMode : PreludeTag → PreludeMode
  | .none => .none
  | .certifiedNatBool => .certifiedNatBool
  | .certifiedBlake3 => .certifiedBlake3

/-- Parse a CLI or configuration prelude selector (`"none"`, `"nat-bool"`,
`"certifiedNatBool"`, `"blake3"`, `"certifiedBlake3"`). -/
def PreludeTag.parse? : String → Option PreludeTag
  | "none" => some .none
  | "nat-bool" => some .certifiedNatBool
  | "certifiedNatBool" => some .certifiedNatBool
  | "blake3" => some .certifiedBlake3
  | "certifiedBlake3" => some .certifiedBlake3
  | _ => Option.none

/-- Canonical string name of a `PreludeTag`. -/
def PreludeTag.toString : PreludeTag → String
  | .none => "none"
  | .certifiedNatBool => "certifiedNatBool"
  | .certifiedBlake3 => "certifiedBlake3"

instance : ToString PreludeTag := ⟨PreludeTag.toString⟩

instance : ToJson PreludeTag where
  toJson t := Json.str t.toString

instance : FromJson PreludeTag where
  fromJson? j := do
    let s ← j.getStr?
    match s with
    | "none" => .ok .none
    | "certifiedNatBool" => .ok .certifiedNatBool
    | "certifiedBlake3" => .ok .certifiedBlake3
    | other =>
      .error s!"PreludeTag: expected 'none', 'certifiedNatBool', or 'certifiedBlake3', got '{other}'"

/-! ## `ContractBinding`, `FunctionManifest`, `ContractManifest`, `ProofMetadata` -/

instance : ToJson ContractBinding where
  toJson b :=
    Json.mkObj [
      ("source_addr", addrToJson b.sourceAddr),
      ("syntax_addr", addrToJson b.syntaxAddr),
      ("env_root", addrToJson b.envRoot),
      ("target_name", Json.str b.targetName),
      ("target_addr", addrToJson b.targetAddr),
      ("entry_name", Json.str b.entryName),
      ("entry_idx", toJson b.entryIdx),
      ("arity", toJson b.arity),
      ("abi", toJson b.abi),
      ("package_digest", addrToJson b.packageDigest),
      ("vk_digest", addrToJson b.vkDigest),
      ("has_fixed_tables", toJson b.hasFixedTables)
    ]

instance : FromJson ContractBinding where
  fromJson? j := do
    let sourceAddr ← j.getObjVal? "source_addr" >>= addrFromJson?
    let syntaxAddr ← j.getObjVal? "syntax_addr" >>= addrFromJson?
    let envRoot ← j.getObjVal? "env_root" >>= addrFromJson?
    let targetName ← j.getObjValAs? String "target_name"
    let targetAddr ← j.getObjVal? "target_addr" >>= addrFromJson?
    let entryName ← j.getObjValAs? String "entry_name"
    let entryIdx ← j.getObjValAs? Nat "entry_idx"
    let arity ← j.getObjValAs? Nat "arity"
    let abi ← j.getObjValAs? ContractAbi "abi"
    if arity != abi.arity then
      throw s!"ContractBinding: arity ({arity}) does not match abi.arity ({abi.arity})"
    let packageDigest ← j.getObjVal? "package_digest" >>= addrFromJson?
    let vkDigest ← j.getObjVal? "vk_digest" >>= addrFromJson?
    let hasFixedTables ← j.getObjValAs? Bool "has_fixed_tables"
    .ok {
      sourceAddr
      syntaxAddr
      envRoot
      targetName
      targetAddr
      entryName
      entryIdx
      arity
      abi
      packageDigest
      vkDigest
      hasFixedTables
    }

/-- Manifest record for a single public function in a smart-contract bundle. -/
structure FunctionManifest where
  name : String
  stateMode : StateMode
  binding : ContractBinding
  ixaPath : String
  vkPath : String
  deriving BEq, DecidableEq, Repr, Inhabited

instance : ToJson FunctionManifest where
  toJson f :=
    Json.mkObj [
      ("name", Json.str f.name),
      ("state_mode", toJson f.stateMode),
      ("binding", toJson f.binding),
      ("ixa_path", Json.str f.ixaPath),
      ("vk_path", Json.str f.vkPath)
    ]

instance : FromJson FunctionManifest where
  fromJson? j := do
    let name ← j.getObjValAs? String "name"
    let stateMode ← j.getObjValAs? StateMode "state_mode"
    let binding ← j.getObjValAs? ContractBinding "binding"
    let ixaPath ← j.getObjValAs? String "ixa_path"
    let vkPath ← j.getObjValAs? String "vk_path"
    .ok { name, stateMode, binding, ixaPath, vkPath }

/-- Top-level `manifest.json` record for a certified smart-contract bundle. -/
structure ContractManifest where
  version : Nat := 1
  contractId : String
  sourceAddr : IxCC.Ixon.Address
  syntaxAddr : IxCC.Ixon.Address
  envRoot : IxCC.Ixon.Address
  prelude : PreludeTag
  stateSlots : Nat
  initialState : List Nat
  functions : List FunctionManifest
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Look up a public function entry by name inside a `ContractManifest`. -/
def ContractManifest.findFn? (m : ContractManifest) (name : String) : Option FunctionManifest :=
  m.functions.find? fun f => f.name == name

instance : ToJson ContractManifest where
  toJson m :=
    Json.mkObj [
      ("version", toJson m.version),
      ("contract_id", Json.str m.contractId),
      ("source_addr", addrToJson m.sourceAddr),
      ("syntax_addr", addrToJson m.syntaxAddr),
      ("env_root", addrToJson m.envRoot),
      ("prelude", toJson m.prelude),
      ("state_slots", toJson m.stateSlots),
      ("initial_state", toJson m.initialState),
      ("functions", toJson m.functions)
    ]

instance : FromJson ContractManifest where
  fromJson? j := do
    let version ← j.getObjValAs? Nat "version"
    if version != 1 then
      throw s!"ContractManifest: unsupported version {version} (expected 1)"
    let contractId ← j.getObjValAs? String "contract_id"
    let sourceAddr ← j.getObjVal? "source_addr" >>= addrFromJson?
    let syntaxAddr ← j.getObjVal? "syntax_addr" >>= addrFromJson?
    let envRoot ← j.getObjVal? "env_root" >>= addrFromJson?
    let prelude ← j.getObjValAs? PreludeTag "prelude"
    let stateSlots ← j.getObjValAs? Nat "state_slots"
    let initialState ← j.getObjValAs? (List Nat) "initial_state"
    let functions ← j.getObjValAs? (List FunctionManifest) "functions"
    .ok {
      version
      contractId
      sourceAddr
      syntaxAddr
      envRoot
      prelude
      stateSlots
      initialState
      functions
    }

/-- Metadata written as `call.json` beside `claims.bin` and `proof.bin` by `ix-contract prove`. -/
structure ProofMetadata where
  contractId : String
  fnName : String
  entryIdx : Nat
  vkDigest : IxCC.Ixon.Address
  args : List Nat
  output : List Nat
  claimsFile : String := "claims.bin"
  proofFile : String := "proof.bin"
  deriving BEq, DecidableEq, Repr, Inhabited

instance : ToJson ProofMetadata where
  toJson p :=
    Json.mkObj [
      ("contract_id", Json.str p.contractId),
      ("fn_name", Json.str p.fnName),
      ("entry_idx", toJson p.entryIdx),
      ("vk_digest", addrToJson p.vkDigest),
      ("args", toJson p.args),
      ("output", toJson p.output),
      ("claims_file", Json.str p.claimsFile),
      ("proof_file", Json.str p.proofFile)
    ]

instance : FromJson ProofMetadata where
  fromJson? j := do
    let contractId ← j.getObjValAs? String "contract_id"
    let fnName ← j.getObjValAs? String "fn_name"
    let entryIdx ← j.getObjValAs? Nat "entry_idx"
    let vkDigest ← j.getObjVal? "vk_digest" >>= addrFromJson?
    let args ← j.getObjValAs? (List Nat) "args"
    let output ← j.getObjValAs? (List Nat) "output"
    let claimsFile ←
      match j.getObjVal? "claims_file" with
      | .ok v => v.getStr?
      | .error _ => .ok "claims.bin"
    let proofFile ←
      match j.getObjVal? "proof_file" with
      | .ok v => v.getStr?
      | .error _ => .ok "proof.bin"
    .ok { contractId, fnName, entryIdx, vkDigest, args, output, claimsFile, proofFile }

/-! ## CLI Function Spec Parsing & State-Mode Resolution -/

/-- CLI function specification parsed from `--fn name[:spec]`. -/
structure FunctionSpec where
  name : String
  stateMode? : Option StateMode := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Parse a `--fn name[:spec]` flag value.
Supported forms:
- `"foo"` (infer state mode from `stateSlots` and `ContractAbi`)
- `"foo:stateless"`
- `"foo:direct"` / `"foo:directNat"`
- `"foo:pred:<k>"` / `"foo:predicate:<k>"` (`acceptTag := 1`)
- `"foo:pred:<k>:<tag>"` / `"foo:predicate:<k>:<tag>"` -/
def parseFunctionSpec (s : String) : Except String FunctionSpec := do
  let parts := s.splitOn ":"
  match parts with
  | [] => .error "parseFunctionSpec: empty function spec"
  | [name] =>
    if name.isEmpty then .error s!"parseFunctionSpec: empty function name in '{s}'"
    else .ok { name, stateMode? := none }
  | [name, modeStr] =>
    if name.isEmpty then .error s!"parseFunctionSpec: empty function name in '{s}'"
    else
      match modeStr with
      | "stateless" => .ok { name, stateMode? := some .stateless }
      | "direct" | "directNat" => .ok { name, stateMode? := some .directNat }
      | other => .error s!"parseFunctionSpec: invalid mode '{other}' in '{s}'"
  | [name, modeStr, kStr] =>
    if name.isEmpty then .error s!"parseFunctionSpec: empty function name in '{s}'"
    else if modeStr == "pred" || modeStr == "predicate" then
      match kStr.toNat? with
      | some k => .ok { name, stateMode? := some (.predicate k 1) }
      | none => .error s!"parseFunctionSpec: invalid state slot count '{kStr}' in '{s}'"
    else
      .error s!"parseFunctionSpec: unexpected mode '{modeStr}' with 1 parameter in '{s}'"
  | [name, modeStr, kStr, tagStr] =>
    if name.isEmpty then .error s!"parseFunctionSpec: empty function name in '{s}'"
    else if modeStr == "pred" || modeStr == "predicate" then
      match kStr.toNat?, tagStr.toNat? with
      | some k, some tag => .ok { name, stateMode? := some (.predicate k tag) }
      | none, _ => .error s!"parseFunctionSpec: invalid state slot count '{kStr}' in '{s}'"
      | _, none => .error s!"parseFunctionSpec: invalid accept tag '{tagStr}' in '{s}'"
    else
      .error s!"parseFunctionSpec: unexpected mode '{modeStr}' with 2 parameters in '{s}'"
  | _ => .error s!"parseFunctionSpec: too many ':' segments in '{s}'"

/-- Resolve and validate a `FunctionSpec`'s `StateMode` against `stateSlots` and the
function's compiled `ContractAbi`.
- Explicit `.predicate k tag` requires `.enum arity _ ctors _` with `2 * k ≤ arity` and `tag < ctors.length`.
- Explicit `.directNat` requires `.nat arity` with `1 ≤ arity`.
- Explicit `.stateless` is compatible with any ABI.
- Unspecified (`none`) infers `.predicate stateSlots 1` if `stateSlots > 0` and `.enum` with
  `2 * stateSlots ≤ arity` and `1 < ctors.length`, else `.directNat` if `stateSlots == 1` and
  `.nat` with `1 ≤ arity`, else `.stateless`. -/
def resolveStateMode (spec : FunctionSpec) (stateSlots : Nat) (abi : ContractAbi) :
    Except String StateMode :=
  match spec.stateMode? with
  | some (.predicate k tag) =>
    match abi with
    | .enum arity _ ctors _ =>
      if !(2 * k ≤ arity) then
        .error s!"resolveStateMode ({spec.name}): predicate({k}, {tag}) requires arity ≥ {2 * k}, got {arity}"
      else if !(tag < ctors.length) then
        .error s!"resolveStateMode ({spec.name}): accept_tag {tag} out of range for enum with {ctors.length} constructors"
      else
        .ok (.predicate k tag)
    | _ =>
      .error s!"resolveStateMode ({spec.name}): predicate mode requires an enum-returning ABI"
  | some .directNat =>
    match abi with
    | .nat arity =>
      if 1 ≤ arity then .ok .directNat
      else .error s!"resolveStateMode ({spec.name}): directNat requires arity ≥ 1, got {arity}"
    | _ =>
      .error s!"resolveStateMode ({spec.name}): directNat mode requires a Nat-returning ABI"
  | some .stateless => .ok .stateless
  | none =>
    match abi with
    | .enum arity _ ctors _ =>
      if stateSlots > 0 && 2 * stateSlots ≤ arity && 1 < ctors.length then
        .ok (.predicate stateSlots 1)
      else
        .ok .stateless
    | .nat arity =>
      if stateSlots == 1 && 1 ≤ arity then
        .ok .directNat
      else
        .ok .stateless
    | .predicate _ => .ok .stateless

/-! ## Pure Roundtrip & Validation Unit Tests -/

section Tests

private def sampleAddr (b : UInt8) : IxCC.Ixon.Address :=
  IxCC.Ixon.Address.replicate b

private def jsonRoundtrip {α : Type} [ToJson α] [FromJson α] [BEq α] (x : α) : Bool :=
  match Json.parse (toJson x).pretty with
  | .error _ => false
  | .ok parsed =>
    match (fromJson? parsed : Except String α) with
    | .ok y => x == y
    | .error _ => false

-- Hex helpers
#guard bytesToHex ByteArray.empty == ""
#guard bytesToHex (ByteArray.mk #[0x00, 0x09, 0x0a, 0x5f, 0xab, 0xff]) == "00090a5fabff"
#guard hexToBytes? "" == some ByteArray.empty
#guard hexToBytes? "00090A5faBfF" == some (ByteArray.mk #[0x00, 0x09, 0x0a, 0x5f, 0xab, 0xff])
#guard hexToBytes? "0" == none
#guard hexToBytes? "0x00" == none
#guard hexToBytes? "zz" == none
#guard (hexToBytes? (bytesToHex (sampleAddr 0x42).hash) == some (sampleAddr 0x42).hash)

-- CSV helpers
#guard parseNatCsv "" == .ok []
#guard parseNatCsv "   " == .ok []
#guard parseNatCsv "1000,2000" == .ok [1000, 2000]
#guard parseNatCsv " 0 , 42 , 999999 " == .ok [0, 42, 999999]
#guard (parseNatCsv "1,,2").isOk == false
#guard (parseNatCsv "1,abc").isOk == false
#guard formatNatCsv [] == ""
#guard formatNatCsv [1000, 2000] == "1000,2000"
#guard parseNatCsv (formatNatCsv [0, 1, 1000, 2000]) == .ok [0, 1, 1000, 2000]

-- Address JSON roundtrip
#guard (addrFromJson? (addrToJson (sampleAddr 0xab)) == .ok (sampleAddr 0xab))
#guard (addrFromJson? (Json.str "not-hex")).isOk == false
#guard (addrFromJson? (Json.str "abcd")).isOk == false

-- Core codecs
#guard jsonRoundtrip (StateMode.predicate 2 1)
#guard jsonRoundtrip StateMode.directNat
#guard jsonRoundtrip StateMode.stateless
#guard jsonRoundtrip (TransitionOutput.nat 12345)
#guard jsonRoundtrip (TransitionOutput.enum 1)
#guard jsonRoundtrip TransitionOutput.unit
#guard jsonRoundtrip (ContractAbi.nat 3)
#guard jsonRoundtrip (ContractAbi.enum 5 7 ["reject", "accept"] [sampleAddr 1, sampleAddr 2])
#guard jsonRoundtrip (ContractAbi.predicate 4)
#guard jsonRoundtrip PreludeTag.none
#guard jsonRoundtrip PreludeTag.certifiedNatBool
#guard PreludeTag.parse? "none" == some .none
#guard PreludeTag.parse? "nat-bool" == some .certifiedNatBool
#guard PreludeTag.parse? "certifiedNatBool" == some .certifiedNatBool
#guard PreludeTag.parse? "invalid" == none

private def sampleBindingNat : ContractBinding := {
  sourceAddr := sampleAddr 0x01
  syntaxAddr := sampleAddr 0x02
  envRoot := sampleAddr 0x03
  targetName := "increment"
  targetAddr := sampleAddr 0x04
  entryName := "Ix.main0"
  entryIdx := 0
  arity := 2
  abi := .nat 2
  packageDigest := sampleAddr 0x05
  vkDigest := sampleAddr 0x06
  hasFixedTables := true
}

private def sampleBindingEnum : ContractBinding := {
  sourceAddr := sampleAddr 0x01
  syntaxAddr := sampleAddr 0x02
  envRoot := sampleAddr 0x03
  targetName := "transfer"
  targetAddr := sampleAddr 0x07
  entryName := "Ix.main0"
  entryIdx := 0
  arity := 5
  abi := .enum 5 11 ["reject", "accept"] [sampleAddr 0x10, sampleAddr 0x11]
  packageDigest := sampleAddr 0x08
  vkDigest := sampleAddr 0x09
  hasFixedTables := false
}

private def sampleFnNat : FunctionManifest := {
  name := "increment"
  stateMode := .directNat
  binding := sampleBindingNat
  ixaPath := "fns/increment.ixa"
  vkPath := "fns/increment.vk"
}

private def sampleFnEnum : FunctionManifest := {
  name := "transfer"
  stateMode := .predicate 2 1
  binding := sampleBindingEnum
  ixaPath := "fns/transfer.ixa"
  vkPath := "fns/transfer.vk"
}

private def sampleManifest : ContractManifest := {
  version := 1
  contractId := (sampleAddr 0x01).toHex
  sourceAddr := sampleAddr 0x01
  syntaxAddr := sampleAddr 0x02
  envRoot := sampleAddr 0x03
  prelude := .certifiedNatBool
  stateSlots := 2
  initialState := [1000, 2000]
  functions := [sampleFnEnum, sampleFnNat]
}

private def sampleProofMeta : ProofMetadata := {
  contractId := (sampleAddr 0x01).toHex
  fnName := "transfer"
  entryIdx := 0
  vkDigest := sampleAddr 0x09
  args := [1000, 2000, 900, 2100, 100]
  output := [1]
}

#guard jsonRoundtrip sampleBindingNat
#guard jsonRoundtrip sampleBindingEnum
#guard jsonRoundtrip sampleFnNat
#guard jsonRoundtrip sampleFnEnum
#guard jsonRoundtrip sampleManifest
#guard PreludeTag.parse? "blake3" == some .certifiedBlake3
#guard PreludeTag.parse? "certifiedBlake3" == some .certifiedBlake3
#guard PreludeTag.certifiedBlake3.toString == "certifiedBlake3"
#guard match PreludeTag.certifiedBlake3.toPreludeMode with | .certifiedBlake3 => true | _ => false
#guard jsonRoundtrip PreludeTag.certifiedBlake3
#guard sampleManifest.findFn? "transfer" == some sampleFnEnum
#guard sampleManifest.findFn? "missing" == none
#guard jsonRoundtrip sampleProofMeta

-- FunctionSpec parsing
#guard parseFunctionSpec "foo" == .ok { name := "foo", stateMode? := none }
#guard parseFunctionSpec "foo:stateless" == .ok { name := "foo", stateMode? := some .stateless }
#guard parseFunctionSpec "foo:direct" == .ok { name := "foo", stateMode? := some .directNat }
#guard parseFunctionSpec "foo:directNat" == .ok { name := "foo", stateMode? := some .directNat }
#guard parseFunctionSpec "foo:pred:2" == .ok { name := "foo", stateMode? := some (.predicate 2 1) }
#guard parseFunctionSpec "foo:pred:2:0" == .ok { name := "foo", stateMode? := some (.predicate 2 0) }
#guard parseFunctionSpec "foo:predicate:3:2" == .ok { name := "foo", stateMode? := some (.predicate 3 2) }
#guard (parseFunctionSpec "").isOk == false
#guard (parseFunctionSpec ":stateless").isOk == false
#guard (parseFunctionSpec "foo:bogus").isOk == false
#guard (parseFunctionSpec "foo:pred:x").isOk == false
#guard (parseFunctionSpec "foo:pred:2:x").isOk == false
#guard (parseFunctionSpec "foo:pred:2:1:0").isOk == false

-- resolveStateMode
private def sampleEnumAbi : ContractAbi :=
  .enum 5 0 ["reject", "accept"] [sampleAddr 1, sampleAddr 2]

#guard resolveStateMode { name := "step" } 2 sampleEnumAbi == .ok (.predicate 2 1)
#guard resolveStateMode { name := "step" } 3 sampleEnumAbi == .ok .stateless
#guard resolveStateMode { name := "step" } 0 sampleEnumAbi == .ok .stateless
#guard resolveStateMode { name := "inc" } 1 (.nat 2) == .ok .directNat
#guard resolveStateMode { name := "inc" } 1 (.nat 0) == .ok .stateless
#guard resolveStateMode { name := "inc" } 2 (.nat 2) == .ok .stateless
#guard resolveStateMode { name := "step", stateMode? := some (.predicate 2 0) } 2 sampleEnumAbi ==
  .ok (.predicate 2 0)
#guard (resolveStateMode { name := "step", stateMode? := some (.predicate 3 1) } 3 sampleEnumAbi).isOk == false
#guard (resolveStateMode { name := "step", stateMode? := some (.predicate 2 2) } 2 sampleEnumAbi).isOk == false
#guard (resolveStateMode { name := "step", stateMode? := some (.predicate 1 0) } 1 (.nat 3)).isOk == false
#guard resolveStateMode { name := "inc", stateMode? := some .directNat } 1 (.nat 1) == .ok .directNat
#guard (resolveStateMode { name := "inc", stateMode? := some .directNat } 1 (.nat 0)).isOk == false
#guard (resolveStateMode { name := "inc", stateMode? := some .directNat } 1 sampleEnumAbi).isOk == false
#guard resolveStateMode { name := "v", stateMode? := some .stateless } 2 sampleEnumAbi == .ok .stateless

end Tests

end IxCC.AiurBackend.SmartContract.Manifest
