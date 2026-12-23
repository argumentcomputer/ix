module
public import Cli
public import Ix.Common
public import Ix.Version
public import Ix.TagRegistry
public import Ix.Diagnostics.Report
public import Ix.Cli.Options

/-! # `ix catalog`: Assemble, Verify, and Inspect `.ixc` Catalog Manifests

Pure artifact algebra over anonymous `.ixe` pieces (`crates/ixon/src/catalog.rs`, via
`crates/ffi/src/catalog.rs` binary `IxON` `E9 04`/`E9 0F` endpoints). Zero JSON
marshaling or `Lean.Json.parse` is used anywhere in this command: every FFI call
passes typed Lean structs encoded as canonical `TagN(4)` binary buffers.

On disk a `.ixc` is a self-contained directory:
```text
<name>.ixc/
  manifest        the binary manifest
  <label>.ixe     one piece per member (label = filename stem)
```
`assemble` ingests external pieces by hard link (copy fallback), moving no bytes on the same
filesystem; the binary manifest itself is the machine-readable record (`ix catalog info`). -/

set_option autoImplicit false

public section

namespace Ix.Cli.CatalogCmd

open Ix.Cli.Options

/-! ## Binary `IxON` (`E9 04` / `E9 0F`) FFI Endpoints (Zero JSON) -/

@[extern "rs_catalog_assemble_ixon"]
opaque rsCatalogAssembleIxonFFI : @& String → @& ByteArray → IO ByteArray

@[extern "rs_catalog_verify_ixon"]
opaque rsCatalogVerifyIxonFFI : @& String → Bool → IO ByteArray

@[extern "rs_catalog_info_ixon"]
opaque rsCatalogInfoIxonFFI : @& String → IO ByteArray

@[extern "rs_merge_anon_ixon"]
opaque rsMergeAnonIxonFFI : @& String → @& ByteArray → IO ByteArray

-- Legacy FFI declarations retained solely for out-of-scope callers
-- (`Tests/Ix/{Catalog,CatalogDedup,TruthMines,ClaimPolicyCli}.lean`, `CatalogAggregate.lean`).
@[extern "rs_catalog_assemble"]
opaque rsCatalogAssembleFFI : @& String → @& String → IO String

@[extern "rs_catalog_verify"]
opaque rsCatalogVerifyFFI : @& String → Bool → IO String

@[extern "rs_catalog_info"]
opaque rsCatalogInfoFFI : @& String → IO String

/-! ## Canonical Binary `IxON` Codec Mirroring `crates/ixon/src/catalog_wire.rs` -/

def msgCatalogAssembleReq : UInt8 := 0x01
def msgCatalogSummaryResp : UInt8 := 0x02
def msgCatalogVerifyResp  : UInt8 := 0x03
def msgMergeAnonReq       : UInt8 := 0x04
def msgMergeAnonResp      : UInt8 := 0x05

/-- Mandatory byte-4 `ToolReportKind` for `E9 0F` catalog/merge responses (`0x02`). -/
def toolReportCatalogKind : UInt8 := Ix.Diagnostics.ToolReportKind.catalogReport.toTag

structure MemberSpecWire where
  path : String
  label : String
  toolchain : String
  sourcePin : String
  deps : Array Nat
  deriving BEq, Repr, Inhabited

structure CatalogMemberWire where
  envRoot : ByteArray
  binding : ByteArray
  constCount : Nat
  label : String
  toolchain : String
  sourcePin : String
  deps : Array Nat
  preimage : Option ByteArray
  deriving BEq, Repr, Inhabited

structure CatalogSummaryWire where
  membersRoot : ByteArray
  contentRoot : ByteArray
  manifestBytes : Nat
  isChunked : Bool
  out : Option String
  members : Array CatalogMemberWire
  deriving BEq, Repr, Inhabited

structure CatalogVerifyWire where
  membersRoot : ByteArray
  contentRoot : ByteArray
  members : Nat
  unionConsts : Nat
  deep : Bool
  isChunked : Bool
  proofVerified : Bool
  deriving BEq, Repr, Inhabited

structure MergeAnonRespWire where
  root : ByteArray
  consts : Nat
  blobs : Nat
  bytes : Nat
  out : String
  deriving BEq, Repr, Inhabited

private abbrev PutM := StateM ByteArray
private structure GetState where
  idx : Nat := 0
  bytes : ByteArray := .empty
private abbrev GetM := EStateM String GetState

private def putU8 (b : UInt8) : PutM Unit :=
  StateT.modifyGet fun s => ((), s.push b)

private def putBytes (bs : ByteArray) : PutM Unit :=
  StateT.modifyGet fun s => ((), s.append bs)

private def putTagN0 (v : Nat) : PutM Unit := do
  if v < 128 then
    putU8 v.toUInt8
  else if v < 16512 then
    let d := v - 128
    putU8 (0x80 + d / 256).toUInt8
    putU8 (d % 256).toUInt8
  else if v < 82048 then
    let d := v - 16512
    putU8 0xC0
    putU8 (d % 256).toUInt8
    putU8 ((d / 256) % 256).toUInt8
  else if v < 16859264 then
    let d := v - 82048
    putU8 0xC1
    putU8 (d % 256).toUInt8
    putU8 ((d / 256) % 256).toUInt8
    putU8 ((d / 65536) % 256).toUInt8
  else if v < 4311826560 then
    let d := v - 16859264
    putU8 0xC2
    for k in [0:4] do
      putU8 ((d >>> (8 * k)) % 256).toUInt8
  else
    let d := v - 4311826560
    putU8 0xC3
    for k in [0:8] do
      putU8 ((d >>> (8 * k)) % 256).toUInt8

private def getU8 : GetM UInt8 := do
  let st ← get
  if h : st.idx < st.bytes.size then
    set { st with idx := st.idx + 1 }
    return st.bytes[st.idx]'h
  else
    throw "catalog_wire: unexpected EOF"

private def getBool : GetM Bool := do
  match (← getU8) with
  | 0 => return false
  | 1 => return true
  | v => throw s!"catalog_wire: invalid bool byte {v}"

private def getBytes (n : Nat) : GetM ByteArray := do
  let st ← get
  if st.idx + n ≤ st.bytes.size then
    set { st with idx := st.idx + n }
    return st.bytes.extract st.idx (st.idx + n)
  else
    throw s!"catalog_wire: EOF reading {n} bytes"

private def getLE (n : Nat) : GetM Nat := do
  let bs ← getBytes n
  let mut acc : Nat := 0
  for i in [0:n] do
    acc := acc + bs[i]!.toNat * (1 <<< (8 * i))
  return acc

private def getTagN0 : GetM Nat := do
  let b ← getU8
  if b < 0x80 then return b.toNat
  else if b < 0xC0 then
    let lo ← getU8
    return 128 + (b.toNat - 0x80) * 256 + lo.toNat
  else if b == 0xC0 then return 16512 + (← getLE 2)
  else if b == 0xC1 then return 82048 + (← getLE 3)
  else if b == 0xC2 then return 16859264 + (← getLE 4)
  else if b == 0xC3 then return 4311826560 + (← getLE 8)
  else throw s!"catalog_wire: invalid TagN(0) lead byte {b}"

private def putStr (s : String) : PutM Unit := do
  let bs := s.toUTF8
  putTagN0 bs.size
  putBytes bs

private def getStr : GetM String := do
  let len ← getTagN0
  let bs ← getBytes len
  if hv : bs.IsValidUTF8 then
    return String.fromUTF8 bs hv
  else
    throw "catalog_wire: invalid UTF-8 string"

private def getOptStr : GetM (Option String) := do
  match (← getU8) with
  | 0 => return none
  | 1 => return some (← getStr)
  | v => throw s!"catalog_wire: invalid option byte {v}"

private def getOptBytes32 : GetM (Option ByteArray) := do
  match (← getU8) with
  | 0 => return none
  | 1 => return some (← getBytes 32)
  | v => throw s!"catalog_wire: invalid opt addr byte {v}"

private def runPut (m : PutM Unit) : ByteArray := (m.run .empty).2

private def runGetExact {α : Type} (tag : Ix.TagRegistry.ObjectTag) (msg : UInt8)
    (bytes : ByteArray) (m : GetM α) : Except String α := do
  if bytes.size < 5 then
    throw "catalog_wire: truncated header"
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false)
      (maxMinor? := some Ix.IxVersion.current.minor) with
  | .error e => throw s!"catalog_wire: invalid E9 header: {repr e}"
  | .ok h =>
    if h.tag != tag then
      throw s!"catalog_wire: expected {repr tag}, got {repr h.tag}"
    if bytes[4]! != msg then
      throw s!"catalog_wire: expected msg {msg}, got {bytes[4]!}"
    let payload := bytes.extract 5 bytes.size
    match m.run { idx := 0, bytes := payload } with
    | .ok a st =>
      if st.idx == payload.size then .ok a
      else .error s!"catalog_wire: trailing bytes ({st.idx} of {payload.size})"
    | .error e _ => .error e

def encodeCatalogAssembleReq (members : Array MemberSpecWire) : ByteArray :=
  runPut do
    putBytes (Ix.TagRegistry.encodeHeader .ixcCatalog Ix.IxVersion.current)
    putU8 msgCatalogAssembleReq
    putTagN0 members.size
    for m in members do
      putStr m.path
      putStr m.label
      putStr m.toolchain
      putStr m.sourcePin
      putTagN0 m.deps.size
      for d in m.deps do putTagN0 d

def decodeCatalogSummaryResp (bytes : ByteArray) : Except String CatalogSummaryWire :=
  runGetExact .ixcCatalog msgCatalogSummaryResp bytes do
    let membersRoot ← getBytes 32
    let contentRoot ← getBytes 32
    let manifestBytes ← getTagN0
    let isChunked ← getBool
    let out ← getOptStr
    let count ← getTagN0
    let st0 ← get
    if count > st0.bytes.size - st0.idx then
      throw "catalog_wire: member count exceeds remaining bytes"
    let mut members : Array CatalogMemberWire := Array.mkEmpty count
    for _ in [0:count] do
      let envRoot ← getBytes 32
      let binding ← getBytes 32
      let constCount ← getTagN0
      let label ← getStr
      let toolchain ← getStr
      let sourcePin ← getStr
      let depCount ← getTagN0
      let st1 ← get
      if depCount > st1.bytes.size - st1.idx then
        throw "catalog_wire: dep count exceeds remaining bytes"
      let mut deps : Array Nat := Array.mkEmpty depCount
      for _ in [0:depCount] do deps := deps.push (← getTagN0)
      let preimage ← getOptBytes32
      members := members.push { envRoot, binding, constCount, label, toolchain, sourcePin, deps, preimage }
    return { membersRoot, contentRoot, manifestBytes, isChunked, out, members }

private def runGetExactToolReport {α : Type} (msg : UInt8)
    (bytes : ByteArray) (m : GetM α) : Except String α := do
  if bytes.size < 6 then
    throw "catalog_wire: truncated E9 0F ToolReport header"
  match Ix.TagRegistry.peekHeader bytes (allowTestOnly := false)
      (maxMinor? := some Ix.IxVersion.current.minor) with
  | .error e => throw s!"catalog_wire: invalid E9 0F header: {repr e}"
  | .ok h =>
    if h.tag != .toolReport then
      throw s!"catalog_wire: expected toolReport, got {repr h.tag}"
    if bytes[4]! != toolReportCatalogKind then
      throw s!"catalog_wire: expected ToolReportKind.catalogReport (0x02), got {bytes[4]!}"
    if bytes[5]! != msg then
      throw s!"catalog_wire: expected catalog report msg {msg}, got {bytes[5]!}"
    let payload := bytes.extract 6 bytes.size
    match m.run { idx := 0, bytes := payload } with
    | .ok a st =>
      if st.idx == payload.size then .ok a
      else .error s!"catalog_wire: trailing bytes ({st.idx} of {payload.size})"
    | .error e _ => .error e

def decodeCatalogVerifyResp (bytes : ByteArray) : Except String CatalogVerifyWire :=
  runGetExactToolReport msgCatalogVerifyResp bytes do
    let membersRoot ← getBytes 32
    let contentRoot ← getBytes 32
    let members ← getTagN0
    let unionConsts ← getTagN0
    let deep ← getBool
    let isChunked ← getBool
    let proofVerified ← getBool
    return { membersRoot, contentRoot, members, unionConsts, deep, isChunked, proofVerified }

def encodeMergeAnonReq (pieces : Array String) : ByteArray :=
  runPut do
    putBytes (Ix.TagRegistry.encodeHeader .ixcCatalog Ix.IxVersion.current)
    putU8 msgMergeAnonReq
    putTagN0 pieces.size
    for p in pieces do putStr p

def decodeMergeAnonResp (bytes : ByteArray) : Except String MergeAnonRespWire :=
  runGetExactToolReport msgMergeAnonResp bytes do
    let root ← getBytes 32
    let consts ← getTagN0
    let blobs ← getTagN0
    let byteCount ← getTagN0
    let out ← getStr
    return { root, consts, blobs, bytes := byteCount, out }

-- Compile-time byte-4 discriminator invariant (cross-variant decoder tests live in `Tests/Ix/ToolReportTests.lean`).
example : toolReportCatalogKind = 0x02 := Ix.Diagnostics.ToolReportKind.toTag_catalogReport

private def hexBytes (bs : ByteArray) : String := Id.run do
  let digits := #['0','1','2','3','4','5','6','7','8','9','a','b','c','d','e','f']
  let mut s := ""
  for i in [0:bs.size] do
    let b := bs[i]!.toNat
    s := s.push digits[b >>> 4]!
    s := s.push digits[b &&& 0xF]!
  return s

private def commaList (s : String) : List String :=
  (s.splitOn ",").filter (!·.isEmpty)

private def parseDeps (raw : String) (memberCount : Nat) :
    Except String (Array (Array Nat)) := do
  let mut deps : Array (Array Nat) := .replicate memberCount #[]
  for entry in (raw.splitOn ";").filter (!·.isEmpty) do
    match entry.splitOn ":" with
    | [idxS, depsS] =>
      let some idx := idxS.toNat?
        | throw s!"--deps: bad member index `{idxS}`"
      unless idx < memberCount do
        throw s!"--deps: member index {idx} out of range ({memberCount} pieces)"
      let mut ds : Array Nat := #[]
      for d in commaList depsS do
        let some dn := d.toNat?
          | throw s!"--deps: bad dep index `{d}`"
        unless dn < idx do
          throw s!"--deps: member {idx} depends on {dn}, which is not \
strictly before it (topo order, deps first)"
        ds := ds.push dn
      deps := deps.set! idx ds
    | _ => throw s!"--deps: bad entry `{entry}` (want `member:dep,dep`)"
  return deps

private def perPiece (p : Cli.Parsed) (flag : String) (n : Nat)
    (dflt : String) : Except String (Array String) :=
  match (p.flag? flag).map (·.as! String) with
  | none => .ok (.replicate n dflt)
  | some raw =>
    let xs := raw.splitOn ","
    if xs.length == 1 then .ok (.replicate n xs[0]!)
    else if xs.length == n then .ok xs.toArray
    else .error s!"--{flag}: {xs.length} values for {n} pieces"

private def formatCatalogSummary (s : CatalogSummaryWire) : String :=
  let profile := if s.isChunked then "chunked" else "fat"
  let header := s!"members_root: {hexBytes s.membersRoot}\ncontent_root: {hexBytes s.contentRoot}\nprofile: {profile}\nmanifest_bytes: {s.manifestBytes}\nmembers: {s.members.size}"
  let rows := s.members.toList.map fun m =>
    let deps := ",".intercalate (m.deps.toList.map toString)
    s!"  - {m.label}: consts={m.constCount} env={hexBytes m.envRoot} binding={hexBytes m.binding} toolchain={m.toolchain} pin={m.sourcePin} deps=[{deps}]"
  "\n".intercalate (header :: rows)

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
  let reqMembers : Array MemberSpecWire := (pieces.zipIdx.map fun (path, i) =>
    { path, label := labels[i]!, toolchain := toolchains[i]!,
      sourcePin := pins[i]!, deps := deps[i]! }).toArray
  try
    let respBytes ← rsCatalogAssembleIxonFFI out (encodeCatalogAssembleReq reqMembers)
    let summary ← IO.ofExcept (decodeCatalogSummaryResp respBytes)
    IO.println s!"[catalog] {n} member(s) → {out} (manifest {summary.manifestBytes} bytes)"
    IO.println s!"[catalog] members_root {hexBytes summary.membersRoot}"
    IO.println s!"[catalog] content_root {hexBytes summary.contentRoot}"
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
    let respBytes ← rsCatalogVerifyIxonFFI ixc deep
    let v ← IO.ofExcept (decodeCatalogVerifyResp respBytes)
    let profile := if v.isChunked then "chunked" else "fat"
    IO.println s!"[catalog] structure-ok (structural hash check only; no STARK proof verified): {v.members} member(s), {v.unionConsts} union constants ({profile}{if deep then ", deep" else ""})"
    IO.println s!"[catalog] members_root {hexBytes v.membersRoot}"
    IO.println s!"[catalog] content_root {hexBytes v.contentRoot}"
    IO.println s!"[catalog] proof_verified {v.proofVerified}"
    return exitOk
  catch e =>
    IO.eprintln s!"error: {e.toString}"
    return exitError

def runInfo (p : Cli.Parsed) : IO UInt32 := do
  let some ixcArg := p.positionalArg? "ixc"
    | p.printError "error: must specify the .ixc path"
      return exitUsage
  try
    let respBytes ← rsCatalogInfoIxonFFI (ixcArg.as! String)
    let summary ← IO.ofExcept (decodeCatalogSummaryResp respBytes)
    IO.println (formatCatalogSummary summary)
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
    outFlag "Output .ixc directory (required; manifest written atomically)."
  ]

def catalogVerifyCmd : Cli.Cmd :=
  withFlags `[Cli|
    verify VIA runVerify;
    "Verify a self-contained .ixc directory (recomputes members_root and content_root; --deep re-hashes and loads every piece)"

    FLAGS:
      deep; "Also re-hash every file against the manifest and fully verify each piece load."

    ARGS:
      ixc : String; "Path to the .ixc directory."
  ] #[]

def catalogInfoCmd : Cli.Cmd :=
  withFlags `[Cli|
    info VIA runInfo;
    "Print a .ixc directory's manifest (decoded from binary IxON E9 04 FFI buffer)"

    ARGS:
      ixc : String; "Path to the .ixc directory."
  ] #[]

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
