import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxonSchedule
import IxCCAiur.IxVM.PinChecks
import Ix.Cert.ProgramBridge.CompiledPackageChecks
import Ix.Cert.V7.Params
import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Address.Pure

/-! # The shipped-link gate, as Lean functions

`Scripts/CheckIxvmFir.lean` is the CI gate on the shipped IxVM-C artifact. This module holds what
that program computes, so that the gate's verdict is a Lean Boolean a theorem can speak about:

- `front`, `link`: the front and the link of the shipped build (`ixcc-aiur --preset ixvm
  --certified-build --stream-elim`), with every option of the link written out;
- `perChipConfig`: the per-chip build configuration of the shipped build;
- `checks`: the gate's checks on a linked program, its per-chip build, its key and the committed
  pins, each with the name the gate prints;
- `ok`: their conjunction, the gate's verdict.

`ShippedLinkGateSound.lean` proves that `ok = true` gives the conclusion of the pinned headline
theorems (`Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked`
and its two-run sibling). That file is not linked into the gate; this one is, so it imports only
what the gate already imports. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.ShippedLinkGate

/-! ## The shipped front and link -/

/-- The root the shipped build compiles. -/
def roots : List String := ["IxCCAiur.IxVM.verify"]

/-- `--preset ixvm`: the fuel-erase floor. -/
def fuelEraseMin : Nat := 2 ^ 62 - 1

/-- The production IxVM-C build passes `--blake2b-rounds 6` with the pinned profile.
This selects two six-round unrolled calls for the twelve BLAKE2b rounds. -/
def compression : Driver.CompressionOptions :=
  { linkBlake3 := true, witnessIO := true, entryName := some "IxVM::verify_claim",
    blake2bRounds := 6 }

/-- The certified auto-hints front of the shipped build on closure bytes, with the front
inputs `ci` (`Driver.certifiedFrontInputs` of the closure's embedded schedule). -/
def front (bytes : ByteArray) (ci : Driver.CertifiedFrontInputs) :
    Except String Driver.Front :=
  Driver.frontAutoCertified bytes roots ci.limits ci.noInlineAddrs ci.frontOpts

/-- The link of the shipped build: `--preset ixvm --certified-build --stream-elim` on the front
`fr`, with the row profile `profileRows` (`--profile-rows`). -/
def link (ci : Driver.CertifiedFrontInputs) (fr : Driver.Front)
    (profileRows : Std.HashMap String Nat) : Except String Driver.TypedLinked :=
  Driver.linkTypedWithEnv (some fr.input.env) fr.levels.src fr.levels.fir 0 ci.sched
    (inlineFuse := true) (partialEval := false) (fieldLower := false)
    (compression := compression) (fuelErase := true) (fuelEraseMin := fuelEraseMin)
    (deadFieldErase := true) (constFold := true) (partialEvalTargeted := false)
    (certifiedLink := true) (paramsEntry := true) (streamElim := true)
    (profileRows := profileRows)

/-- The per-chip build configuration of the shipped build. -/
def perChipConfig (ci : Driver.CertifiedFrontInputs) : Ix.Cert.ProgramBridge.PerChipConfig :=
  { config := ci.sched.aiurConfig
    perChipDegreeBudget := true
    logBlowup := 2
    extDegree := Aiur.Optimized.DegreeBudget.v6ExtDegree
    isZk := false }

/-- The entry index of the shipped key. -/
def entryIdx : Nat := 0

/-! ## Encodings and pins -/

/-- `encodeFixedSource` of `IxCCAiur/Main.lean` (the driver's executable, which the gate cannot
import): the canonical little-endian `u64` layout of a fixed source. -/
def encodeFixedSource (s : Ix.Cert.MultiStark.FixedTables.Source) : ByteArray := Id.run do
  let push (b : ByteArray) (n : Nat) : ByteArray :=
    (List.range 8).foldl (init := b) fun acc i => acc.push (UInt8.ofNat ((n >>> (8 * i)) % 256))
  let mut b := push ByteArray.empty s.tables.size
  for t in s.tables do
    b := push b t.size
    b := push b (t.getD 0 #[]).size
    for row in t do
      for cell in row do
        b := push b cell
  b := push b s.maps.size
  for (i, o) in s.maps do
    b := push b i
    b := push b o
  return b

/-- The fixed-source bytes of a per-chip build. -/
def sourceBytes {source : Aiur.Generic.Source Ix.Cert.MultiStark.Fp} {entry : String}
    {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip source entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) : ByteArray :=
  encodeFixedSource
    (Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val
      (Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex))

/-- The committed pins the gate compares the link against. -/
structure Pins where
  /-- `tools/ixvm-c.pin.json`, parsed. -/
  pin : Lean.Json
  /-- The text of `tools/ixvm-c.pin.json`. -/
  pinText : String
  /-- The text of `tools/formal-aiur.keys`. -/
  keysText : String
  /-- The bytes of `tools/ixvm-c.certified-bindings.json`. -/
  allowlistBytes : ByteArray
  /-- `tools/ixvm-c.certified-bindings.json`, parsed. -/
  allowlist : CertifiedBindings23.CertifiedBindingAllowlist
  /-- The shipped package (`ixvm-c.ixa`). -/
  packageBytes : ByteArray

/-- Field `i` of the one line of the keys file that starts with `name`. -/
def keysField (keysText : String) (name : String) (i : Nat) : Option String :=
  let keysLines := keysText.splitOn "\n" |>.map (·.trimAscii.toString)
  match keysLines.filter (·.startsWith s!"{name} ") with
  | [line] => (line.splitOn " ")[i]?
  | _ => none

/-- Decode a 64-hex (32-byte BLAKE3) digest string into raw bytes, or `ByteArray.empty` if absent
or malformed. -/
def digestOf (hex? : Option String) : ByteArray :=
  let hexNibble (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  match hex? with
  | none => ByteArray.empty
  | some h =>
    if h.length != 64 then ByteArray.empty
    else
      let cs := h.toList.toArray
      Id.run do
        let mut out := ByteArray.emptyWithCapacity 32
        for i in [:32] do
          match hexNibble cs[2 * i]!, hexNibble cs[2 * i + 1]! with
          | some hi, some lo => out := out.push (UInt8.ofNat (hi * 16 + lo))
          | _, _ => return ByteArray.empty
        return out

/-- The package digest the keys file pins for `ixvm-c`. -/
def Pins.pkgDigest (pins : Pins) : ByteArray := digestOf (keysField pins.keysText "ixvm-c" 1)

/-- The key digest the keys file pins for `ixvm-c`. -/
def Pins.vkDigest (pins : Pins) : ByteArray := digestOf (keysField pins.keysText "ixvm-c" 2)

/-! ## The checks -/

/-- **The gate's checks**, in the order and under the names `Scripts/CheckIxvmFir.lean` prints
them: on the front `fr`, the linked program `l`, its per-chip build `pc` with exported execution
`ex`, the key `key`, and the committed pins. `ci` is the front inputs the schedule bindings are
authenticated against. -/
def checks (ci : Driver.CertifiedFrontInputs) (fr : Driver.Front) (l : Driver.TypedLinked)
    {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) (key : Cryptix.CertiFRI.P3.Wire.Key)
    (pins : Pins) : List (String × Bool) :=
  let pin := pins.pin
  -- The certified bindings allowlist, as the driver loads and checks it.
  let alDigest? := ((pin.getObjValAs? String "certified_bindings_allowlist_blake3").toOption.bind
    fun h => (CertifiedBuild.parseHexDigest64 "certified_bindings_allowlist_blake3" h).toOption)
  -- `hStrict`, in the theorem's form, then as the driver evaluates it.
  let strictThm := (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true 0
    (some fr) none CertifiedBuild.expectedCertifiedRootName true true true true).strictOk
  let rootAddr? := ((pin.getObjValAs? String "root_address").toOption.bind
    fun h => (CertifiedBuild.parseHexDigest64 "root_address" h).toOption)
  let strictDrv := (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true 0
    (some fr) (some pins.allowlist) CertifiedBuild.expectedCertifiedRootName true true true true
    rootAddr?).strictOk
  -- `hPtrSlope`, `hPtrSlack` (and the pin's record of them).
  let fir := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let plan := l.bigNatPlan
  let ptrSlope := CertifiedBuild.activePtrEqSlope fir cert l.resolvedSched plan
  let ptrSlack := CertifiedBuild.activePtrEqSlack fir cert l.resolvedSched plan
  -- The key and the fixed source of the per-chip build.
  let vkBytes := Cryptix.CertiFRI.P3.Wire.encodeKey key
  let bc := Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex
  let fixedSrc := Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val bc
  let pkgHex := Driver.blake3Hex pins.packageBytes
  let vkHex := Driver.blake3Hex vkBytes
  -- The committed pins: `tools/ixvm-c.pin.json` and the `ixvm-c` lines of `tools/formal-aiur.keys`.
  let pinPkgHex := (pin.getObjValAs? String "package_blake3").toOption
  let keysPkgHex := keysField pins.keysText "ixvm-c" 1
  let keysVkHex := keysField pins.keysText "ixvm-c" 2
  let keysEntry := (keysField pins.keysText "ixvm-c" 3).bind String.toNat?
  let keysPinHex := keysField pins.keysText "ixvm-c-pin" 1
  let sys? := key.toPinnedSystem
  let fnCount := pc.cert.compiled.inlined.program.functions.length
  let maxExpand := pc.cert.compiled.inlined.maxExpandDepth
  let rom := IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
    pc.cert.specialized.program.enums 1 (2 ^ 39)
  [ -- `fr.userFir` (what the driver links) is `fr.levels.fir` (what the theorem links).
    ("front: no temporary roots (userFir = levels.fir)", fr.origRootCount.isNone),
    ("allowlist: B2M16 equals the pin",
      alDigest?.isSome &&
        (CertifiedBuild.checkAllowlistDigest pins.allowlistBytes alDigest?).toBool),
    ("allowlist: schedule bindings authenticated",
      CertifiedBindings23.checkScheduleBindingsAllowlist ci.sched pins.allowlist),
    ("allowlist: validated against the front",
      (CertifiedBuild.validateAllowlistAgainstFront pins.allowlist fr.input.env fr.levels.src
        fr.userFir).toBool),
    ("fuel-erase: no rejects (--preset ixvm)", CertifiedBuild.checkFuelEraseNoExtRejects l),
    ("hStrict: strictOk (theorem form)", strictThm),
    ("strictOk (driver form: allowlist, pinned root address)", rootAddr?.isSome && strictDrv),
    ("hLinked: checkLinked", StreamBindings.checkLinked l),
    (s!"hPtrSlope: activePtrEqSlope = 1 (got {ptrSlope})", ptrSlope == 1),
    (s!"hPtrSlack: activePtrEqSlack = 54 (got {ptrSlack})", ptrSlack == 54),
    ("pin ptr_slope/ptr_slack equal the link's",
      (pin.getObjValAs? Nat "ptr_slope").toOption == some ptrSlope &&
        (pin.getObjValAs? Nat "ptr_slack").toOption == some ptrSlack),
    ("hFuel, hFold: pin fuel_erase_min = 2^62-1, const_fold",
      (pin.getObjValAs? Nat "fuel_erase_min").toOption == some fuelEraseMin &&
        (pin.getObjValAs? Bool "const_fold").toOption == some true),
    (s!"package BLAKE3 {pkgHex} = pin package_blake3 = keys ixvm-c",
      pinPkgHex == some pkgHex && keysPkgHex == some pkgHex),
    (s!"key BLAKE3 {vkHex} = keys ixvm-c", keysVkHex == some vkHex),
    ("keys ixvm-c entry = pin entry_index = 0",
      keysEntry == some entryIdx &&
        (pin.getObjValAs? Nat "entry_index").toOption == some entryIdx),
    ("keys ixvm-c-pin = BLAKE3 of the pin file",
      keysPinHex == some (Driver.blake3Hex pins.pinText.toUTF8)),
    ("hsys: toPinnedSystem", sys?.isSome),
    ("hdec: decodeKey (encodeKey key) re-encodes to the same bytes",
      match Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes with
      | some k => (Cryptix.CertiFRI.P3.Wire.encodeKey k).data == vkBytes.data
      | none => false),
    ("hkey: Pinned.keyOk", Ix.Cert.MultiStark.Pinned.keyOk key),
    ("hbase: Pinned.keyedBaseOk", Ix.Cert.MultiStark.Pinned.keyedBaseOk key),
    ("hplain: Pinned.keyedPlainOk", Ix.Cert.MultiStark.Pinned.keyedPlainOk key),
    ("hfixed: Pinned.noFixedOk = false", !Ix.Cert.MultiStark.Pinned.noFixedOk key),
    ("hroot: rootChecksFields16B",
      IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pc.cert
        (Ix.Cert.IxVMBridge.callableIndexFast bc) entryIdx),
    ("package bytes = encoding of this link's certificate",
      Ix.Cert.ProgramBridge.checkCompiledIxVMPackageBytesPerChip pc ex pins.packageBytes),
    ("hpin: checkCompiledIxVMKeyPinPerChip",
      Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex pins.packageBytes vkBytes
        (sourceBytes pc ex) pins.pkgDigest pins.vkDigest),
    ("hT: fixedTraceOk (fixedTraceOkExec, equal by fixedTraceOkExec_eq)",
      match sys? with
      | some sys => Ix.Cert.MultiStark.FixedTables.fixedTraceOkExec sys
          (Ix.Cert.MultiStark.FixedTables.fixedTrace sys fixedSrc.fixedTables)
      | none => false),
    (s!"hCount: 1706 inlined functions (got {fnCount})", fnCount == 1706),
    (s!"hExpand: maxExpandDepth 5 (got {maxExpand})", maxExpand == 5),
    (s!"hRom: effectiveRomDepthBound = 29279994647674880 (got {rom})",
      rom == 29279994647674880),
    ("hbl, hqn, hqpow: logBlowup 2, numQueries ≥ 128, queryPowBits 20",
      key.params.logBlowup == 2 && decide (128 ≤ key.params.numQueries) &&
        key.params.queryPowBits == 20) ]

/-- All checks of a list hold. -/
def allHold (cs : List (String × Bool)) : Bool := cs.all (·.2)

/-- **The gate's verdict**: every check of `checks` holds. -/
def ok (ci : Driver.CertifiedFrontInputs) (fr : Driver.Front) (l : Driver.TypedLinked)
    {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) (key : Cryptix.CertiFRI.P3.Wire.Key)
    (pins : Pins) : Bool :=
  allHold (checks ci fr l pc ex key pins)

/-! ## Live Ix 0.6 Pure Protocol `v7` + 128-Hex `B2M16` + 41-Chip Vectorized Link Gate -/

/-- Lowercase hexadecimal character predicate. -/
def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- True iff `s` is a canonical lowercase 64-hex (32-byte BLAKE3) digest. -/
def isLowerHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all isLowerHexChar

/-- True iff `s` is a canonical lowercase 128-hex (64-byte `B2M16`) digest. -/
def isLowerHex128 (s : String) : Bool :=
  s.length == 128 && s.toList.all isLowerHexChar

/-- Decode a strict 128-hex (64-byte `B2M16`) digest string into raw bytes, or `ByteArray.empty`
if absent or malformed. -/
def digest64Of (hex? : Option String) : ByteArray :=
  let hexNibble (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  match hex? with
  | none => ByteArray.empty
  | some h =>
    if h.length != 128 then ByteArray.empty
    else
      let cs := h.toList.toArray
      Id.run do
        let mut out := ByteArray.emptyWithCapacity 64
        for i in [:64] do
          match hexNibble cs[2 * i]!, hexNibble cs[2 * i + 1]! with
          | some hi, some lo => out := out.push (UInt8.ofNat (hi * 16 + lo))
          | _, _ => return ByteArray.empty
        return out

/-- Strictly decode a canonical lowercase 128-hex (64-byte `B2M16`) digest string into a
64-byte `ByteArray`, returning `none` if absent, non-canonical, or malformed. -/
def digest64Of? (hex? : Option String) : Option ByteArray :=
  match hex? with
  | none => none
  | some h =>
    if isLowerHex128 h then
      let bs := digest64Of (some h)
      if bs.size == 64 then some bs else none
    else none

/-- Canonical lowercase hexadecimal encoding of a `ByteArray`. -/
def lowerHexOfBytes (bs : ByteArray) : String :=
  let hexDigit (n : Nat) : Char :=
    if n < 10 then Char.ofNat ('0'.toNat + n)
    else Char.ofNat ('a'.toNat + (n - 10))
  String.ofList (bs.data.toList.flatMap fun b =>
    [hexDigit (b.toNat / 16), hexDigit (b.toNat % 16)])

/-- Extract `k.sys.fri.numQueries` from decoded Pure Protocol `v7` verifying-key bytes
(`0` if decoding fails). Used by `ShippedLinkGateSound` so FRI query counts are bound to the
decoded key rather than left as an unconstrained parameter. -/
def v7KeyNumQueries (vkV7Bytes : ByteArray) : Nat :=
  match Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes with
  | some k => k.sys.fri.numQueries
  | none => 0

/-- Pure Protocol `v7` FRI parameter constants matching `tools/formal-aiur.keys` and
`Ix.Cert.V7.innerLb3Arity16Params`. -/
def v7LogBlowup : Nat := 3
def v7MaxLogArity : Nat := 4
def v7LogFinalPolyLen : Nat := 8
def v7NumQueries : Nat := 187
def v7QueryPowBits : Nat := 28
def v7ExtDegree : Nat := Ix.Cert.V7.ExtDegree.fp5.degree

/-- Live Ix 0.6 `ixvm-c` pin dimensions matching `tools/ixvm-c.pin.json`. -/
def v7InlinedFnCount : Nat := 1706
def v7MaxExpandDepth : Nat := 5
def v7VectorizedCount : Nat := 41
def v7AllowlistCount : Nat := 29

/-- Exact `parameters` header line pinned in `tools/formal-aiur.keys`. -/
def v7ParametersLine : String :=
  "parameters protocol v7 log_blowup 3 max_log_arity 4 log_final_poly_len 8 num_queries 187 query_pow_bits 28"

/-- Pure Protocol `v7` per-chip build configuration (`lb=3`, quintic `Fp^5`, transparent). -/
def v7PerChipConfig (ci : Driver.CertifiedFrontInputs) : Ix.Cert.ProgramBridge.PerChipConfig :=
  { config := ci.sched.aiurConfig
    perChipDegreeBudget := true
    logBlowup := v7LogBlowup
    extDegree := v7ExtDegree
    isZk := false }

/-- Pure Protocol `v7-zk` per-chip build configuration (`lb=3`, quintic `Fp^5`, hiding). -/
def v7ZkPerChipConfig (ci : Driver.CertifiedFrontInputs) : Ix.Cert.ProgramBridge.PerChipConfig :=
  { config := ci.sched.aiurConfig
    perChipDegreeBudget := true
    logBlowup := v7LogBlowup
    extDegree := v7ExtDegree
    isZk := true }

/-- Check that `tools/formal-aiur.keys` carries the exact locked Pure Protocol `v7` parameters
line (`lb=3, mla=4, lfp=8, q=187, qpow=28`). -/
def checkV7ParametersLine (keysText : String) : Bool :=
  (keysText.splitOn "\n" |>.map (·.trimAscii.toString)).any (· == v7ParametersLine)

/-- Extract the 128-hex `B2M16` verifying-key digest from the unique `vk-b2m16 <name> <digest>`
line of `tools/formal-aiur.keys`. -/
def keysVkB2m16 (keysText : String) (name : String) : Option String :=
  let keysLines := keysText.splitOn "\n" |>.map (·.trimAscii.toString)
  match keysLines.filter (·.startsWith s!"vk-b2m16 {name} ") with
  | [line] => (line.splitOn " ")[2]?
  | _ => none

/-- Convert `Cryptix.CertiFRI.FriParams` (at `capHeight = 0`) into `Ix.Cert.V7.V7Params`. -/
def friToV7Params (fri : Cryptix.CertiFRI.FriParams) : Ix.Cert.V7.V7Params where
  logBlowup := fri.logBlowup
  numQueries := fri.numQueries
  commitPowBits := fri.commitPowBits
  queryPowBits := fri.queryPowBits
  maxLogArity := fri.maxLogArity
  logFinalPolyLen := fri.logFinalPolyLen
  capHeight := 0

/-- Check that decoded Pure Protocol `v7` `FriParams` satisfy the shipped `ixvm-c` parameters
(`lb=3, mla=4, lfp=8, q ≥ 187, qpow=28, cpow=0`). -/
def checkV7FriParams (fri : Cryptix.CertiFRI.FriParams) : Bool :=
  fri.logBlowup == v7LogBlowup &&
  fri.maxLogArity == v7MaxLogArity &&
  fri.logFinalPolyLen == v7LogFinalPolyLen &&
  decide (v7NumQueries ≤ fri.numQueries) &&
  fri.queryPowBits == v7QueryPowBits &&
  fri.commitPowBits == 0

/-- Check all live Ix 0.6 Pure Protocol `v7`, 128-hex `B2M16`, and 41-chip vectorization pin
metadata fields against `tools/ixvm-c.pin.json` and `tools/formal-aiur.keys`. -/
def checkPinV7B2M16Metadata (pin : Lean.Json) (keysText : String) : Bool :=
  let rootHex? := (pin.getObjValAs? String "root_address").toOption
  let alHex? := (pin.getObjValAs? String "certified_bindings_allowlist_blake3").toOption
  let vkB2m16Hex? := keysVkB2m16 keysText "ixvm-c"
  let vk64B2m16Hex? := keysVkB2m16 keysText "ixvm-c-vk64"
  rootHex?.any isLowerHex128 &&
  alHex?.any isLowerHex128 &&
  vkB2m16Hex?.any isLowerHex128 &&
  vk64B2m16Hex?.any isLowerHex128 &&
  checkV7ParametersLine keysText &&
  (pin.getObjValAs? Bool "vectorized").toOption == some true &&
  (pin.getObjValAs? Nat "vectorized_count").toOption == some v7VectorizedCount &&
  (pin.getObjValAs? Nat "certified_bindings_allowlist_count").toOption == some v7AllowlistCount &&
  (pin.getObjValAs? Nat "inlined_fn_count").toOption == some v7InlinedFnCount &&
  (pin.getObjValAs? Nat "max_expand_depth").toOption == some v7MaxExpandDepth &&
  (pin.getObjValAs? Nat "ptr_slope").toOption == some 1 &&
  (pin.getObjValAs? Nat "ptr_slack").toOption == some 54 &&
  (pin.getObjValAs? Nat "rom_depth").toOption == some 29279994647674880 &&
  (pin.getObjValAs? Nat "fuel_erase_min").toOption == some fuelEraseMin &&
  (pin.getObjValAs? Bool "const_fold").toOption == some true &&
  (pin.getObjValAs? Bool "inline_fuse").toOption == some true &&
  (pin.getObjValAs? Bool "byte_list_elim").toOption == some true &&
  (pin.getObjValAs? Bool "params_stream_entry").toOption == some true

/-- Decoded Pure Protocol `v7` key predicate checked inside `v7Checks` and `checkV7KeyPin`:
enforces `checkV7FriParams`, `pinningOkV7`, `admissibleHeightOkV7`, `!hasForbiddenMemseg`,
`maxLogDegree == v7MaxLogDegree`, and BOTH committed 128-hex `B2M16` digests (`<progName>` =
full raw `.vk` `B2M16` digest, `<progName>-vk64` = layout-8 header `vkDigest64`). -/
def checkV7KeyDecodedPin (vkV7Bytes : ByteArray)
    (k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key) (keysText : String)
    (progName : String := "ixvm-c") : Bool :=
  checkV7FriParams k.sys.fri &&
  MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys &&
  MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys &&
  !Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits &&
  k.sys.maxLogDegree == MultiStark.V7.PureVerifierV7.v7MaxLogDegree k.sys.fri.logBlowup false &&
  digest64Of? (keysVkB2m16 keysText progName) == some (_root_.Address.b2m16Pure vkV7Bytes).hash &&
  digest64Of? (keysVkB2m16 keysText s!"{progName}-vk64") == some k.vkDigest64.toBytes

/-- Standalone Pure Protocol `v7` verifying-key + dual 128-hex `B2M16` pin check matching
`PureVerifierV7.decodeV7Key` and `StarkKey.validateV7`. -/
def checkV7KeyPin (vkV7Bytes : ByteArray) (keysText : String)
    (progName : String := "ixvm-c") : Bool :=
  match Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes with
  | some k => checkV7KeyDecodedPin vkV7Bytes k keysText progName
  | none => false

/-- **Live Ix 0.6 Pure Protocol `v7` + 29-binding `B2M16` + 41-chip horizontally vectorized
link-gate checks:** validates every compiler, allowlist, 29-binding `B2M16`, `VectorizedPlan`,
pin-metadata, 128-hex digest, and Pure `v7` `decodeV7Key` (`lb=3, mla=4, lfp=8, q≥187, qpow=28`,
`pinningOkV7`, `admissibleHeightOkV7`, `v7MaxLogDegree`, dual `ixvm-c` / `ixvm-c-vk64` B2M16
pins) guard on a certified horizontally vectorized `ixvm-c` build. -/
def v7Checks (ci : Driver.CertifiedFrontInputs) (fr : Driver.Front) (l : Driver.TypedLinked)
    {id : String → Except String Nat}
    (vcert : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp)
    (vkV7Bytes : ByteArray)
    (pins : Pins) : List (String × Bool) :=
  let pin := pins.pin
  let alDigest? := ((pin.getObjValAs? String "certified_bindings_allowlist_blake3").toOption.bind
    fun h => (CertifiedBuild.parseHexDigest64 "certified_bindings_allowlist_blake3" h).toOption)
  let rootAddr? := ((pin.getObjValAs? String "root_address").toOption.bind
    fun h => (CertifiedBuild.parseHexDigest64 "root_address" h).toOption)
  let strictThm := (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true 0
    (some fr) none CertifiedBuild.expectedCertifiedRootName true true true true).strictOk
  let strictDrv := (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true 0
    (some fr) (some pins.allowlist) CertifiedBuild.expectedCertifiedRootName true true true true
    rootAddr?).strictOk
  let fir := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let plan := l.bigNatPlan
  let ptrSlope := CertifiedBuild.activePtrEqSlope fir cert l.resolvedSched plan
  let ptrSlack := CertifiedBuild.activePtrEqSlack fir cert l.resolvedSched plan
  let bc := Ix.Cert.ProgramBridge.certBytecodeOf vcert.base ex
  let pkgHex := Driver.blake3Hex pins.packageBytes
  let pinPkgHex := (pin.getObjValAs? String "package_blake3").toOption
  let keysPkgHex := keysField pins.keysText "ixvm-c" 1
  let keysEntry := (keysField pins.keysText "ixvm-c" 3).bind String.toNat?
  let keysPinHex := keysField pins.keysText "ixvm-c-pin" 1
  let fnCount := vcert.base.compiled.inlined.program.functions.length
  let maxExpand := vcert.base.compiled.inlined.maxExpandDepth
  let rom := IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound vcert.base.compiled.system
    vcert.base.specialized.program.enums 1 (2 ^ 39)
  [ ("front: no temporary roots (userFir = levels.fir)", fr.origRootCount.isNone),
    ("allowlist: 128-hex B2M16 digest equals pin",
      alDigest?.isSome &&
        (CertifiedBuild.checkAllowlistDigest pins.allowlistBytes alDigest?).toBool),
    (s!"allowlist: count = 29 (got {pins.allowlist.length})",
      pins.allowlist.length == v7AllowlistCount),
    ("allowlist: schedule bindings authenticated",
      CertifiedBindings23.checkScheduleBindingsAllowlist ci.sched pins.allowlist),
    ("allowlist: validated against the front",
      (CertifiedBuild.validateAllowlistAgainstFront pins.allowlist fr.input.env fr.levels.src
        fr.userFir).toBool),
    ("fuel-erase: no rejects (--preset ixvm)", CertifiedBuild.checkFuelEraseNoExtRejects l),
    ("hStrict: strictOk (theorem form)", strictThm),
    ("strictOk (driver form: 29-binding allowlist, 128-hex B2M16 root_address)",
      rootAddr?.isSome && strictDrv),
    ("hLinked29: checkLinkedB2M16_29 (29 live B2M16 bindings, zero blake3.*)",
      StreamBindings.checkLinkedB2M16_29 fr.levels.src l),
    (s!"hVectorized: VectorizedPlan.checkValidLanesCapped & {v7VectorizedCount} vectorized chips (got {vcert.entries.length})",
      vcert.vplan.checkValidLanesCapped && vcert.entries.length == v7VectorizedCount),
    ("hPinV7Meta: pin Pure v7 + 128-hex B2M16 + vectorized=true/41 + 1706 fns + keys parameters v7",
      checkPinV7B2M16Metadata pin pins.keysText),
    (s!"hPtrSlope: activePtrEqSlope = 1 (got {ptrSlope})", ptrSlope == 1),
    (s!"hPtrSlack: activePtrEqSlack = 54 (got {ptrSlack})", ptrSlack == 54),
    (s!"package BLAKE3 {pkgHex} = pin package_blake3 = keys ixvm-c",
      pinPkgHex == some pkgHex && keysPkgHex == some pkgHex),
    ("keys ixvm-c entry = pin entry_index = 0",
      keysEntry == some entryIdx &&
        (pin.getObjValAs? Nat "entry_index").toOption == some entryIdx),
    ("keys ixvm-c-pin = BLAKE3 of the pin file",
      keysPinHex == some (Driver.blake3Hex pins.pinText.toUTF8)),
    ("hroot: rootChecksFields16B",
      IxCCAiur.IxVM.CompiledChain.rootChecksFields16B vcert.base
        (Ix.Cert.IxVMBridge.callableIndexFast bc) entryIdx),
    (s!"hCount: 1706 inlined functions (got {fnCount})", fnCount == v7InlinedFnCount),
    (s!"hExpand: maxExpandDepth 5 (got {maxExpand})", maxExpand == v7MaxExpandDepth),
    (s!"hRom: effectiveRomDepthBound = 29279994647674880 (got {rom})",
      rom == 29279994647674880),
    ("hV7Key: decodeV7Key + CDHZ25 lb=3 mla=4 lfp=8 q≥187 qpow=28 + pinningOkV7 + v7MaxLogDegree + ixvm-c & ixvm-c-vk64 B2M16 match",
      match Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes with
      | some k => checkV7KeyDecodedPin vkV7Bytes k pins.keysText "ixvm-c"
      | none => false) ]

/-- **Live Ix 0.6 Pure Protocol `v7` + 29-binding `B2M16` + 41-chip vectorized gate verdict.** -/
def shippedV7LinkGate (ci : Driver.CertifiedFrontInputs) (fr : Driver.Front) (l : Driver.TypedLinked)
    {id : String → Except String Nat}
    (vcert : Ix.Cert.ProgramBridge.CompiledVectorizedCertOf l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp)
    (vkV7Bytes : ByteArray)
    (pins : Pins) : Bool :=
  allHold (v7Checks ci fr l vcert ex vkV7Bytes pins)

/-- Live Ix 0.6 link + pin + 29-binding `B2M16` + Pure `v7` metadata checks (runnable directly
from the per-chip build without requiring a pre-encoded `vkV7Bytes` blob). -/
def v7LinkMetadataChecks (ci : Driver.CertifiedFrontInputs) (fr : Driver.Front)
    (l : Driver.TypedLinked) {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) (pins : Pins) : List (String × Bool) :=
  let pin := pins.pin
  let alDigest? := ((pin.getObjValAs? String "certified_bindings_allowlist_blake3").toOption.bind
    fun h => (CertifiedBuild.parseHexDigest64 "certified_bindings_allowlist_blake3" h).toOption)
  let rootAddr? := ((pin.getObjValAs? String "root_address").toOption.bind
    fun h => (CertifiedBuild.parseHexDigest64 "root_address" h).toOption)
  let strictThm := (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true 0
    (some fr) none CertifiedBuild.expectedCertifiedRootName true true true true).strictOk
  let strictDrv := (CertifiedBuild.evaluateCertifiedCutoverChecks l fuelEraseMin true 0
    (some fr) (some pins.allowlist) CertifiedBuild.expectedCertifiedRootName true true true true
    rootAddr?).strictOk
  let fir := StructuredEntry.functionsOnly l.firWork
  let cert := l.lowered.cert
  let plan := l.bigNatPlan
  let ptrSlope := CertifiedBuild.activePtrEqSlope fir cert l.resolvedSched plan
  let ptrSlack := CertifiedBuild.activePtrEqSlack fir cert l.resolvedSched plan
  let bc := Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex
  let pkgHex := Driver.blake3Hex pins.packageBytes
  let pinPkgHex := (pin.getObjValAs? String "package_blake3").toOption
  let keysPkgHex := keysField pins.keysText "ixvm-c" 1
  let keysEntry := (keysField pins.keysText "ixvm-c" 3).bind String.toNat?
  let keysPinHex := keysField pins.keysText "ixvm-c-pin" 1
  let fnCount := pc.cert.compiled.inlined.program.functions.length
  let maxExpand := pc.cert.compiled.inlined.maxExpandDepth
  let rom := IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound pc.cert.compiled.system
    pc.cert.specialized.program.enums 1 (2 ^ 39)
  [ ("front: no temporary roots (userFir = levels.fir)", fr.origRootCount.isNone),
    ("allowlist: 128-hex B2M16 digest equals pin",
      alDigest?.isSome &&
        (CertifiedBuild.checkAllowlistDigest pins.allowlistBytes alDigest?).toBool),
    (s!"allowlist: count = 29 (got {pins.allowlist.length})",
      pins.allowlist.length == v7AllowlistCount),
    ("allowlist: schedule bindings authenticated",
      CertifiedBindings23.checkScheduleBindingsAllowlist ci.sched pins.allowlist),
    ("allowlist: validated against the front",
      (CertifiedBuild.validateAllowlistAgainstFront pins.allowlist fr.input.env fr.levels.src
        fr.userFir).toBool),
    ("fuel-erase: no rejects (--preset ixvm)", CertifiedBuild.checkFuelEraseNoExtRejects l),
    ("hStrict: strictOk (theorem form)", strictThm),
    ("strictOk (driver form: 29-binding allowlist, 128-hex B2M16 root_address)",
      rootAddr?.isSome && strictDrv),
    ("hLinked29: checkLinkedB2M16_29 (29 live B2M16 bindings, zero blake3.*)",
      StreamBindings.checkLinkedB2M16_29 fr.levels.src l),
    ("hPinV7Meta: pin Pure v7 + 128-hex B2M16 + vectorized=true/41 + 1706 fns + keys parameters v7",
      checkPinV7B2M16Metadata pin pins.keysText),
    (s!"hPtrSlope: activePtrEqSlope = 1 (got {ptrSlope})", ptrSlope == 1),
    (s!"hPtrSlack: activePtrEqSlack = 54 (got {ptrSlack})", ptrSlack == 54),
    (s!"package BLAKE3 {pkgHex} = pin package_blake3 = keys ixvm-c",
      pinPkgHex == some pkgHex && keysPkgHex == some pkgHex),
    ("keys ixvm-c entry = pin entry_index = 0",
      keysEntry == some entryIdx &&
        (pin.getObjValAs? Nat "entry_index").toOption == some entryIdx),
    ("keys ixvm-c-pin = BLAKE3 of the pin file",
      keysPinHex == some (Driver.blake3Hex pins.pinText.toUTF8)),
    ("hroot: rootChecksFields16B",
      IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pc.cert
        (Ix.Cert.IxVMBridge.callableIndexFast bc) entryIdx),
    (s!"hCount: 1706 inlined functions (got {fnCount})", fnCount == v7InlinedFnCount),
    (s!"hExpand: maxExpandDepth 5 (got {maxExpand})", maxExpand == v7MaxExpandDepth),
    (s!"hRom: effectiveRomDepthBound = 29279994647674880 (got {rom})",
      rom == 29279994647674880) ]

def okV7Metadata (ci : Driver.CertifiedFrontInputs) (fr : Driver.Front) (l : Driver.TypedLinked)
    {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp) (pins : Pins) : Bool :=
  allHold (v7LinkMetadataChecks ci fr l pc ex pins)

/-! ## Soundness & Concrete Non-Vacuity Controls (`checkV7KeyPin`) -/

/-- Unpack every `CDHZ25`, `pinningOkV7`, `admissibleHeightOkV7`, `v7MaxLogDegree`,
forbidden-`MEMSEG`, and dual 128-hex `B2M16` digest (`<progName>` = `b2m16Pure vkV7Bytes` AND
`<progName>-vk64` = `k.vkDigest64.toBytes`) invariant from `checkV7KeyDecodedPin = true`. -/
theorem checkV7KeyDecodedPin_sound {vkV7Bytes : ByteArray}
    {k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key} {keysText progName : String}
    (h : checkV7KeyDecodedPin vkV7Bytes k keysText progName = true) :
    checkV7FriParams k.sys.fri = true ∧
    Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true ∧
    MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 k.sys.fri = true ∧
    k.sys.fri.logBlowup = 3 ∧
    k.sys.fri.maxLogArity = 4 ∧
    k.sys.fri.logFinalPolyLen = 8 ∧
    187 ≤ k.sys.fri.numQueries ∧
    k.sys.fri.queryPowBits = 28 ∧
    k.sys.fri.commitPowBits = 0 ∧
    MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
    MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
    Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
    k.sys.maxLogDegree = MultiStark.V7.PureVerifierV7.v7MaxLogDegree k.sys.fri.logBlowup false ∧
    k.sys.maxLogDegree = 25 ∧
    digest64Of? (keysVkB2m16 keysText progName) = some (_root_.Address.b2m16Pure vkV7Bytes).hash ∧
    digest64Of? (keysVkB2m16 keysText s!"{progName}-vk64") = some k.vkDigest64.toBytes := by
  unfold checkV7KeyDecodedPin at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hFri, hPinV7⟩, hAdmH⟩, hNoMemseg⟩, hMaxDegEq⟩, hFullDig⟩, hVk64Dig⟩ := h
  have hFri' := hFri
  unfold checkV7FriParams v7LogBlowup v7MaxLogArity v7LogFinalPolyLen
    v7NumQueries v7QueryPowBits at hFri'
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFri'
  obtain ⟨⟨⟨⟨⟨hlb3, hmla4⟩, hlfp8⟩, hq187⟩, hqpow28⟩, hcpow0⟩ := hFri'
  have hCdhz : Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true := by
    unfold Ix.Cert.V7.meetsCdhz25Floor friToV7Params
    simp [hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0]
  have hCdhzFri : MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri 0 k.sys.fri = true := by
    unfold MultiStark.V7.PureVerifierV7.meetsCdhz25FloorFri
    simp [hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0]
  have hMaxDeg25 : k.sys.maxLogDegree = 25 := by
    rw [hMaxDegEq, hlb3]; rfl
  exact ⟨hFri, hCdhz, hCdhzFri, hlb3, hmla4, hlfp8, hq187, hqpow28, hcpow0,
    hPinV7, hAdmH, hNoMemseg, hMaxDegEq, hMaxDeg25, hFullDig, hVk64Dig⟩

/-- Unpack `checkV7KeyPin = true` into the decoded `DecodedV7Key`, `v7KeyNumQueries` equality
(`187 ≤ k.sys.fri.numQueries`), and both exact 64-byte `B2M16` digest pins. -/
theorem checkV7KeyPin_sound {vkV7Bytes : ByteArray} {keysText progName : String}
    (h : checkV7KeyPin vkV7Bytes keysText progName = true) :
    ∃ k : Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key,
      Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes = some k ∧
      v7KeyNumQueries vkV7Bytes = k.sys.fri.numQueries ∧
      checkV7FriParams k.sys.fri = true ∧
      Ix.Cert.V7.meetsCdhz25Floor (friToV7Params k.sys.fri) = true ∧
      187 ≤ k.sys.fri.numQueries ∧
      MultiStark.V7.PureVerifierV7.pinningOkV7 false k.sys = true ∧
      MultiStark.V7.PureVerifierV7.admissibleHeightOkV7 false 0 k.sys = true ∧
      Ix.Cert.MultiStark.V7PureVerifier.ixV7RomPolicy.hasForbiddenMemseg k.sys.circuits = false ∧
      k.sys.maxLogDegree = 25 ∧
      digest64Of? (keysVkB2m16 keysText progName) = some (_root_.Address.b2m16Pure vkV7Bytes).hash ∧
      digest64Of? (keysVkB2m16 keysText s!"{progName}-vk64") = some k.vkDigest64.toBytes := by
  unfold checkV7KeyPin at h
  cases hdk : Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkV7Bytes with
  | none => rw [hdk] at h; exact nomatch h
  | some k =>
    rw [hdk] at h
    obtain ⟨hFri, hCdhz, _, _, _, _, hq187, _, _, hPinV7, hAdmH, hNoMemseg, _, hMaxDeg25,
      hFullDig, hVk64Dig⟩ := checkV7KeyDecodedPin_sound h
    refine ⟨k, rfl, ?_, hFri, hCdhz, hq187, hPinV7, hAdmH, hNoMemseg, hMaxDeg25,
      hFullDig, hVk64Dig⟩
    simp [v7KeyNumQueries, hdk]

/-- info: 'IxCC.AiurBackend.ShippedLinkGate.checkV7KeyPin_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checkV7KeyPin_sound

/-- Concrete layout-8 Pure Protocol `v7` verifying-key bytes (`lb=3, mla=4, lfp=8, q=187,
qpow=28, pinning=1`) used to verify non-vacuity of `checkV7KeyPin` and dual-digest separation
(`vk-b2m16 ixvm-c` = `b2m16Pure vkV7Bytes` vs `vk-b2m16 ixvm-c-vk64` = `k.vkDigest64`). -/
def sampleV7KeyBytes : ByteArray :=
  Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk 187 1

/-- Keys-file excerpt pinning BOTH `vk-b2m16 ixvm-c` (full raw `.vk` `B2M16` digest) and
`vk-b2m16 ixvm-c-vk64` (layout-8 header `vkDigest64`) for `sampleV7KeyBytes`. -/
def sampleV7KeysText : String :=
  let fullHex := lowerHexOfBytes (_root_.Address.b2m16Pure sampleV7KeyBytes).hash
  let vk64Hex := lowerHexOfBytes (sampleV7KeyBytes.extract 6 70)
  s!"{v7ParametersLine}\nvk-b2m16 ixvm-c {fullHex}\nvk-b2m16 ixvm-c-vk64 {vk64Hex}\n"

/-- Adversarial keys-file excerpt reproducing the J1 conflation bug: puts the header `vkDigest64`
into `vk-b2m16 ixvm-c` instead of `b2m16Pure sampleV7KeyBytes`. -/
def sampleV7KeysTextConflated : String :=
  let vk64Hex := lowerHexOfBytes (sampleV7KeyBytes.extract 6 70)
  s!"{v7ParametersLine}\nvk-b2m16 ixvm-c {vk64Hex}\nvk-b2m16 ixvm-c-vk64 {vk64Hex}\n"

-- Elaboration-time executable controls on concrete layout-8 `sampleV7KeyBytes`:
#guard checkV7KeyPin sampleV7KeyBytes sampleV7KeysText "ixvm-c" == true
#guard ((_root_.Address.b2m16Pure sampleV7KeyBytes).hash != sampleV7KeyBytes.extract 6 70)
#guard checkV7KeyPin sampleV7KeyBytes sampleV7KeysTextConflated "ixvm-c" == false
#guard checkV7KeyPin (Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk 186 1) sampleV7KeysText "ixvm-c" == false
#guard checkV7KeyPin ByteArray.empty sampleV7KeysText "ixvm-c" == false

/-- Negative control (kernel-checked): sub-floor CDHZ25 queries (`numQueries = 186 < 187`)
are rejected by `checkV7KeyPin`. -/
theorem checkV7KeyPin_rejects_subfloor_queries :
    checkV7KeyPin (Ix.Cert.MultiStark.StarkKey.sampleValidV7FullVk 186 1)
      sampleV7KeysText "ixvm-c" = false := by
  decide

/-- Negative control (kernel-checked): empty verifying-key bytes are rejected by `checkV7KeyPin`. -/
theorem checkV7KeyPin_rejects_empty :
    checkV7KeyPin ByteArray.empty sampleV7KeysText "ixvm-c" = false := by
  decide

end IxCC.AiurBackend.ShippedLinkGate
