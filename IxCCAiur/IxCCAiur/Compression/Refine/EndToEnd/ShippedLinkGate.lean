import IxCCAiur.Compression.Refine.EndToEnd.StreamLinkedCheck
import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.IxonSchedule
import IxCCAiur.IxVM.PinChecks
import Ix.Cert.ProgramBridge.CompiledPackageChecks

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

/-- `--preset ixvm`: the link's compression options. -/
def compression : Driver.CompressionOptions :=
  { linkBlake3 := true, witnessIO := true, entryName := some "IxVM::verify_claim" }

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
    ("allowlist: BLAKE3 equals the pin",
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
    ("hroot: rootChecksFields8B",
      IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert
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
    (s!"hCount: 2335 inlined functions (got {fnCount})", fnCount == 2335),
    (s!"hExpand: maxExpandDepth 3 (got {maxExpand})", maxExpand == 3),
    (s!"hRom: effectiveRomDepthBound = 36338859297996800 (got {rom})",
      rom == 36338859297996800),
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

end IxCC.AiurBackend.ShippedLinkGate
