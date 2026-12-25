import IxCCAiur.Schedule
import IxCCAiur.ScheduleJson
import IxCC.Ixon.V3.Env
import IxCC.Ixon.V3.Support
import IxCC.Src.Hints

/-! # Ixon §7 Native Binary Circuit Schedule & Guess Codec (`IxCCAiur.IxonSchedule`)

Pure-Lean binary decoder (and canonical encoder) for operational `Ix.Circuit`
scheduling directives and Tier-2 `guess f c θ [θc]` specifications embedded in
the unhashed §7 metadata trailer (`TagN(4, 0xE, 24)` = `[0xE8, 0x10]`) of an
`.ixe` environment.

* **Zero JSON**: reads native Ixon binary `TagN` + 32-byte `Address` payloads
  directly from `IxCC.Ixon.V3.Env.metadata : ByteArray` (or straight from `.ixe`
  bytes via `fromIxeBytesFast`).
* **Zero TCB expansion**: `IxCC.Ixon.V3.Env` keeps treating `metadata` as
  untrusted opaque bytes; every decoded `CircuitSchedule` and `Src.Proposal` is
  checked fail-closed by `IxCCAiur` and `IxCC.Src.Table.Validate`.
* **100% backwards-compatible**: legacy `.ixe` files ending after §6 (`comms`)
  or carrying empty metadata decode to `.ok none`.
* **Bit-exact lockstep** with `Ix/Ixon/CircuitMeta.lean` and Rust
  `crates/ixon/src/circuit_meta.rs`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.IxonSchedule

open IxCC.Ixon
open IxCC.AiurBackend.Schedule

/-- TagN (`f = 4`) flag for the §7 circuit-metadata section (`0xE`). -/
def sectionFlag : UInt8 := 0xE

/-- TagN (`f = 4`) variant value for §7 circuit metadata (`24`, wire bytes `0xE8 0x10`). -/
def sectionVariant : UInt64 := 24

/-- Inner payload schema version for §7 circuit metadata. -/
def schemaVersion : UInt8 := 1

/-! ## Low-level pure binary primitives -/

private def natToU64Checked (ctx : String) (n : Nat) : Except String UInt64 :=
  if n < UInt64.size then .ok n.toUInt64
  else .error s!"ixon-schedule: {ctx} value {n} exceeds UInt64 range"

private def natToU64Put (ctx : String) (n : Nat) : ExceptT String _root_.Ixon.PutM UInt64 :=
  match natToU64Checked ctx n with
  | .ok v => pure v
  | .error e => throw e

private def putBinStr (s : String) : _root_.Ixon.PutM Unit := do
  let bytes := s.toUTF8
  _root_.Ixon.putTagN 0 0 bytes.size.toUInt64
  _root_.Ixon.putBytes bytes

private def getBinStr (ctx : String) : _root_.Ixon.GetM String := do
  let len := (← _root_.Ixon.getTagN 0).value
  let st ← get
  if len.toNat > st.bytes.size - st.idx then
    throw s!"ixon-schedule: {ctx} string length {len} exceeds remaining {st.bytes.size - st.idx} bytes"
  let bytes ← _root_.Ixon.getBytes len.toNat
  match String.fromUTF8? bytes with
  | some s => return s
  | none => throw s!"ixon-schedule: invalid UTF-8 in {ctx}"

private def getIxCCAddress (ctx : String) : _root_.Ixon.GetM IxCC.Ixon.Address := do
  let bytes ← _root_.Ixon.getBytes 64
  match IxCC.Ixon.Address.ofBytes? bytes with
  | some a => return a
  | none => throw s!"ixon-schedule: truncated 64-byte {ctx} address"

private def skipBytes (n : Nat) : _root_.Ixon.GetM Unit := do
  let st ← get
  if n > st.bytes.size - st.idx then
    throw s!"ixon-schedule: unexpected EOF while skipping {n} bytes (have {st.bytes.size - st.idx})"
  set { st with idx := st.idx + n }

/-! ## Component binary codecs -/

private def putRepr : CircuitRepr → ExceptT String _root_.Ixon.PutM Unit
  | .field => _root_.Ixon.putU8 0
  | .u32 => _root_.Ixon.putU8 1
  | .u64 => _root_.Ixon.putU8 2
  | .limbs count bits => do
    if count == 0 || bits == 0 then
      throw s!"ixon-schedule: limbs count ({count}) and bits ({bits}) must be >= 1"
    let c64 ← natToU64Put "limbs.count" count
    let b64 ← natToU64Put "limbs.bits" bits
    _root_.Ixon.putU8 3
    _root_.Ixon.putTagN 0 0 c64
    _root_.Ixon.putTagN 0 0 b64
  | .flatArray len => do
    if len == 0 then
      throw "ixon-schedule: flatArray len must be >= 1"
    let l64 ← natToU64Put "flatArray.len" len
    _root_.Ixon.putU8 4
    _root_.Ixon.putTagN 0 0 l64
  | .wordStream => _root_.Ixon.putU8 5

private def getRepr : _root_.Ixon.GetM CircuitRepr := do
  match ← _root_.Ixon.getU8 with
  | 0 => return .field
  | 1 => return .u32
  | 2 => return .u64
  | 3 =>
    let count := (← _root_.Ixon.getTagN 0).value.toNat
    let bits := (← _root_.Ixon.getTagN 0).value.toNat
    if count == 0 || bits == 0 then
      throw s!"ixon-schedule: limbs count ({count}) and bits ({bits}) must be >= 1"
    return .limbs count bits
  | 4 =>
    let len := (← _root_.Ixon.getTagN 0).value.toNat
    if len == 0 then
      throw "ixon-schedule: flatArray len must be >= 1"
    return .flatArray len
  | 5 => return .wordStream
  | t => throw s!"ixon-schedule: invalid CircuitRepr tag {t}"

private def putFnSchedule (fs : FnSchedule) : ExceptT String _root_.Ixon.PutM Unit := do
  if let some g := fs.group then
    if g.isEmpty then throw "ixon-schedule: FnSchedule.group must be non-empty"
  if let some u := fs.unroll then
    if u == 0 then throw "ixon-schedule: FnSchedule.unroll must be >= 1"
  if let some l := fs.lanes then
    if l == 0 then throw "ixon-schedule: FnSchedule.lanes must be >= 1"
  if let some intr := fs.intrinsic then
    if intr.isEmpty then throw "ixon-schedule: FnSchedule.intrinsic must be non-empty"
  if let some fp := fs.fuelParam then
    if fp.isEmpty then throw "ixon-schedule: FnSchedule.fuelParam must be non-empty"
  if fs.fuelParam.isSome && fs.noFuel then
    throw "ixon-schedule: FnSchedule cannot set both fuelParam and noFuel"
  let inlineBits : UInt64 := match fs.inline with
    | .auto => 0
    | .always => 1
    | .never => 2
  let mut mask : UInt64 := inlineBits
  if fs.group.isSome then mask := mask ||| 0x004
  if fs.unroll.isSome then mask := mask ||| 0x008
  if fs.lanes.isSome then mask := mask ||| 0x010
  if fs.isStatic then mask := mask ||| 0x020
  if fs.repr.isSome then mask := mask ||| 0x040
  if fs.intrinsic.isSome then mask := mask ||| 0x080
  if fs.splitFastpath then mask := mask ||| 0x100
  if fs.fuelParam.isSome then mask := mask ||| 0x200
  if fs.noFuel then mask := mask ||| 0x400
  _root_.Ixon.putTagN 0 0 mask
  if let some g := fs.group then putBinStr g
  if let some u := fs.unroll then
    let u64 ← natToU64Put "FnSchedule.unroll" u
    _root_.Ixon.putTagN 0 0 u64
  if let some l := fs.lanes then
    let l64 ← natToU64Put "FnSchedule.lanes" l
    _root_.Ixon.putTagN 0 0 l64
  if let some r := fs.repr then putRepr r
  if let some intr := fs.intrinsic then putBinStr intr
  if let some fp := fs.fuelParam then putBinStr fp

private def getFnSchedule : _root_.Ixon.GetM FnSchedule := do
  let mask := (← _root_.Ixon.getTagN 0).value
  if mask >= 0x800 then
    throw s!"ixon-schedule: reserved bits set in FnSchedule mask {mask}"
  let inline ← match mask &&& 3 with
    | 0 => pure InlinePolicy.auto
    | 1 => pure .always
    | 2 => pure .never
    | x => throw s!"ixon-schedule: invalid inline policy tag {x}"
  let group ← if (mask &&& 0x004) != 0 then do
      let s ← getBinStr "FnSchedule.group"
      if s.isEmpty then throw "ixon-schedule: FnSchedule.group must be non-empty"
      pure (some s)
    else pure none
  let unroll ← if (mask &&& 0x008) != 0 then do
      let u := (← _root_.Ixon.getTagN 0).value.toNat
      if u == 0 then throw "ixon-schedule: FnSchedule.unroll must be >= 1"
      pure (some u)
    else pure none
  let lanes ← if (mask &&& 0x010) != 0 then do
      let l := (← _root_.Ixon.getTagN 0).value.toNat
      if l == 0 then throw "ixon-schedule: FnSchedule.lanes must be >= 1"
      pure (some l)
    else pure none
  let isStatic := (mask &&& 0x020) != 0
  let repr ← if (mask &&& 0x040) != 0 then
      some <$> getRepr
    else pure none
  let intrinsic ← if (mask &&& 0x080) != 0 then do
      let s ← getBinStr "FnSchedule.intrinsic"
      if s.isEmpty then throw "ixon-schedule: FnSchedule.intrinsic must be non-empty"
      pure (some s)
    else pure none
  let splitFastpath := (mask &&& 0x100) != 0
  let fuelParam ← if (mask &&& 0x200) != 0 then do
      let s ← getBinStr "FnSchedule.fuelParam"
      if s.isEmpty then throw "ixon-schedule: FnSchedule.fuelParam must be non-empty"
      pure (some s)
    else pure none
  let noFuel := (mask &&& 0x400) != 0
  if fuelParam.isSome && noFuel then
    throw "ixon-schedule: FnSchedule cannot set both fuelParam and noFuel"
  return { inline, group, unroll, lanes, isStatic, repr, intrinsic, splitFastpath, fuelParam, noFuel }

private def putBudget (b : Budget) : ExceptT String _root_.Ixon.PutM Unit := do
  let mut mask : UInt8 := 0
  if b.maxChips.isSome then mask := mask ||| 1
  if b.maxColumns.isSome then mask := mask ||| 2
  if b.maxCallsPerChip.isSome then mask := mask ||| 4
  if b.maxMemoryPerChip.isSome then mask := mask ||| 8
  if b.maxTotalColumns.isSome then mask := mask ||| 16
  _root_.Ixon.putU8 mask
  if let some n := b.maxChips then
    _root_.Ixon.putTagN 0 0 (← natToU64Put "budget.maxChips" n)
  if let some n := b.maxColumns then
    _root_.Ixon.putTagN 0 0 (← natToU64Put "budget.maxColumns" n)
  if let some n := b.maxCallsPerChip then
    _root_.Ixon.putTagN 0 0 (← natToU64Put "budget.maxCallsPerChip" n)
  if let some n := b.maxMemoryPerChip then
    _root_.Ixon.putTagN 0 0 (← natToU64Put "budget.maxMemoryPerChip" n)
  if let some n := b.maxTotalColumns then
    _root_.Ixon.putTagN 0 0 (← natToU64Put "budget.maxTotalColumns" n)

private def getBudget : _root_.Ixon.GetM Budget := do
  let mask ← _root_.Ixon.getU8
  if mask >= 32 then
    throw s!"ixon-schedule: reserved bits set in budget mask {mask}"
  let maxChips ← if (mask &&& 1) != 0 then pure (some (← _root_.Ixon.getTagN 0).value.toNat) else pure none
  let maxColumns ← if (mask &&& 2) != 0 then pure (some (← _root_.Ixon.getTagN 0).value.toNat) else pure none
  let maxCallsPerChip ← if (mask &&& 4) != 0 then pure (some (← _root_.Ixon.getTagN 0).value.toNat) else pure none
  let maxMemoryPerChip ← if (mask &&& 8) != 0 then pure (some (← _root_.Ixon.getTagN 0).value.toNat) else pure none
  let maxTotalColumns ← if (mask &&& 16) != 0 then pure (some (← _root_.Ixon.getTagN 0).value.toNat) else pure none
  return { maxChips, maxColumns, maxCallsPerChip, maxMemoryPerChip, maxTotalColumns }

private def putAiurConfig (c : Aiur.Optimized.Config) : ExceptT String _root_.Ixon.PutM Unit := do
  _root_.Ixon.putTagN 0 0 (← natToU64Put "aiurConfig.maxDegree" c.maxDegree)
  let mut bits : UInt8 := 0
  if c.shareAuxiliaries then bits := bits ||| 1
  if c.eliminateSelectors then bits := bits ||| 2
  if c.propagateScopes then bits := bits ||| 4
  if c.simplifyConstraints then bits := bits ||| 8
  if c.propagateValues then bits := bits ||| 16
  if c.mergeLookups then bits := bits ||| 32
  if c.deduplicate then bits := bits ||| 64
  _root_.Ixon.putU8 bits

private def getAiurConfig : _root_.Ixon.GetM Aiur.Optimized.Config := do
  let maxDegree := (← _root_.Ixon.getTagN 0).value.toNat
  let bits ← _root_.Ixon.getU8
  if bits >= 128 then
    throw s!"ixon-schedule: reserved bit set in aiurConfig flags {bits}"
  return {
    maxDegree
    shareAuxiliaries := (bits &&& 1) != 0
    eliminateSelectors := (bits &&& 2) != 0
    propagateScopes := (bits &&& 4) != 0
    simplifyConstraints := (bits &&& 8) != 0
    propagateValues := (bits &&& 16) != 0
    mergeLookups := (bits &&& 32) != 0
    deduplicate := (bits &&& 64) != 0
  }

/-! ## §7 payload codec (`CircuitSchedule × List Src.Proposal`) -/

private def putPayloadM (sched : CircuitSchedule) (guesses : List Src.Proposal) :
    ExceptT String _root_.Ixon.PutM Unit := do
  _root_.Ixon.putU8 schemaVersion
  let rcBits : UInt8 := match sched.rangeCheck with
    | .auto => 0
    | .smallTable => 1
    | .pairTable => 2
  let mut flags : UInt8 := rcBits
  if sched.autoInline then flags := flags ||| 4
  if sched.filterJpCaptures then flags := flags ||| 8
  if sched.demandLink then flags := flags ||| 16
  _root_.Ixon.putU8 flags
  _root_.Ixon.putTagN 0 0 (← natToU64Put "inlineMaxNodes" sched.inlineMaxNodes)
  putAiurConfig sched.aiurConfig
  putBudget sched.budget

  -- byAddress: strictly ascending by Address bytes
  let sortedByAddr := sched.byAddress.toArray.qsort fun a b => a.1.cmpBytes b.1 == .lt
  _root_.Ixon.putTagN 0 0 sortedByAddr.size.toUInt64
  let mut prevAddr : Option IxCC.Ixon.Address := none
  for (addr, fs) in sortedByAddr do
    if let some prev := prevAddr then
      if prev.cmpBytes addr != .lt then
        throw s!"ixon-schedule: duplicate byAddress key {addr}"
    prevAddr := some addr
    _root_.Ixon.putBytes addr.hash
    putFnSchedule fs

  -- byFun: strictly ascending by FunId
  let sortedByFun := sched.byFun.toArray.qsort fun a b => a.1 < b.1
  _root_.Ixon.putTagN 0 0 sortedByFun.size.toUInt64
  let mut prevFun : Option Nat := none
  for (fid, fs) in sortedByFun do
    if let some prev := prevFun then
      unless prev < fid do
        throw s!"ixon-schedule: duplicate byFun key {fid}"
    prevFun := some fid
    _root_.Ixon.putTagN 0 0 (← natToU64Put "byFun.funId" fid)
    putFnSchedule fs

  -- groups: strictly ascending by group name
  let sortedGroups := sched.groups.toArray.qsort fun a b => a.1 < b.1
  _root_.Ixon.putTagN 0 0 sortedGroups.size.toUInt64
  let mut prevGroup : Option String := none
  for (gname, chips) in sortedGroups do
    if gname.isEmpty then
      throw "ixon-schedule: group name must be non-empty"
    if let some prev := prevGroup then
      unless prev < gname do
        throw s!"ixon-schedule: duplicate group name '{gname}'"
    prevGroup := some gname
    putBinStr gname
    _root_.Ixon.putTagN 0 0 chips.length.toUInt64
    for chip in chips do
      putBinStr chip

  -- guesses: strictly ascending by subject address
  let sortedGuesses := guesses.toArray.qsort fun a b => a.subject.cmpBytes b.subject == .lt
  _root_.Ixon.putTagN 0 0 sortedGuesses.size.toUInt64
  let mut prevSubj : Option IxCC.Ixon.Address := none
  for p in sortedGuesses do
    if p.kind != .guess then
      throw s!"ixon-schedule: non-guess proposal {repr p.kind} cannot be encoded in §7 guesses"
    let some checker := p.checker?
      | throw s!"ixon-schedule: guess proposal for {p.subject} missing checker?"
    let some thmAddr := p.theorem?
      | throw s!"ixon-schedule: guess proposal for {p.subject} missing theorem?"
    if let some prev := prevSubj then
      if prev.cmpBytes p.subject != .lt then
        throw s!"ixon-schedule: duplicate guess subject {p.subject}"
    prevSubj := some p.subject
    if let some nm := p.name? then
      if nm.isEmpty then
        throw "ixon-schedule: guess diagnostic name must be non-empty when present"
    let mut gflags : UInt8 := 0
    if p.comp?.isSome then gflags := gflags ||| 1
    if p.name?.isSome then gflags := gflags ||| 2
    _root_.Ixon.putU8 gflags
    _root_.Ixon.putBytes p.subject.hash
    _root_.Ixon.putBytes checker.hash
    _root_.Ixon.putBytes thmAddr.hash
    if let some ca := p.comp? then
      _root_.Ixon.putBytes ca.hash
    if let some nm := p.name? then
      putBinStr nm

private def getPayloadM : _root_.Ixon.GetM (CircuitSchedule × List Src.Proposal) := do
  let version ← _root_.Ixon.getU8
  if version != schemaVersion then
    throw s!"ixon-schedule: unsupported version {version} (expected {schemaVersion})"
  let flags ← _root_.Ixon.getU8
  if flags >= 32 then
    throw s!"ixon-schedule: reserved bits set in header flags {flags}"
  let rangeCheck ← match flags &&& 3 with
    | 0 => pure RangeCheckMode.auto
    | 1 => pure .smallTable
    | 2 => pure .pairTable
    | x => throw s!"ixon-schedule: invalid rangeCheck tag {x}"
  let autoInline := (flags &&& 4) != 0
  let filterJpCaptures := (flags &&& 8) != 0
  let demandLink := (flags &&& 16) != 0
  let inlineMaxNodes := (← _root_.Ixon.getTagN 0).value.toNat
  let aiurConfig ← getAiurConfig
  let budget ← getBudget

  -- byAddress
  let numByAddr := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numByAddr 65
  let mut byAddress : Array (IxCC.Ixon.Address × FnSchedule) :=
    Array.emptyWithCapacity numByAddr.toNat
  for _ in [0:numByAddr.toNat] do
    let addr ← getIxCCAddress "byAddress"
    if let some (prev, _) := byAddress.back? then
      if prev.cmpBytes addr != .lt then
        throw "ixon-schedule: byAddress keys not strictly ascending"
    let fs ← getFnSchedule
    byAddress := byAddress.push (addr, fs)

  -- byFun
  let numByFun := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numByFun 2
  let mut byFun : Array (Fir.FunId × FnSchedule) :=
    Array.emptyWithCapacity numByFun.toNat
  for _ in [0:numByFun.toNat] do
    let fid := (← _root_.Ixon.getTagN 0).value.toNat
    if let some (prev, _) := byFun.back? then
      unless prev < fid do
        throw "ixon-schedule: byFun keys not strictly ascending"
    let fs ← getFnSchedule
    byFun := byFun.push (fid, fs)

  -- groups
  let numGroups := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numGroups 2
  let mut groups : Array (String × List String) :=
    Array.emptyWithCapacity numGroups.toNat
  for _ in [0:numGroups.toNat] do
    let gname ← getBinStr "groups.name"
    if gname.isEmpty then
      throw "ixon-schedule: group name must be non-empty"
    if let some (prev, _) := groups.back? then
      unless prev < gname do
        throw "ixon-schedule: group names not strictly ascending"
    let numChips := (← _root_.Ixon.getTagN 0).value
    _root_.Ixon.checkCount numChips 1
    let mut chips : Array String := Array.emptyWithCapacity numChips.toNat
    for _ in [0:numChips.toNat] do
      chips := chips.push (← getBinStr "groups.chip")
    groups := groups.push (gname, chips.toList)

  -- guesses
  let numGuesses := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numGuesses 193
  let mut guesses : Array Src.Proposal := Array.emptyWithCapacity numGuesses.toNat
  for _ in [0:numGuesses.toNat] do
    let gflags ← _root_.Ixon.getU8
    if gflags >= 4 then
      throw s!"ixon-schedule: reserved bits set in guess flags {gflags}"
    let subject ← getIxCCAddress "guess.subject"
    if let some prev := guesses.back? then
      if prev.subject.cmpBytes subject != .lt then
        throw "ixon-schedule: guess subjects not strictly ascending"
    let checker ← getIxCCAddress "guess.checker"
    let thmAddr ← getIxCCAddress "guess.theorem"
    let comp? ← if (gflags &&& 1) != 0 then some <$> getIxCCAddress "guess.comp" else pure none
    let name? ← if (gflags &&& 2) != 0 then do
        let s ← getBinStr "guess.name"
        if s.isEmpty then throw "ixon-schedule: guess diagnostic name must be non-empty"
        pure (some s)
      else pure none
    guesses := guesses.push {
      kind := .guess
      subject
      checker? := some checker
      theorem? := some thmAddr
      comp?
      name?
    }

  let sched : CircuitSchedule := {
    rangeCheck, autoInline, inlineMaxNodes, filterJpCaptures, demandLink,
    byAddress := byAddress.toList,
    byFun := byFun.toList,
    groups := groups.toList,
    aiurConfig, budget
  }
  return (sched, guesses.toList)

/-- Encode `(sched, guesses)` as a standalone §7 payload (without outer tag/length). -/
def encodePayload (sched : CircuitSchedule) (guesses : List Src.Proposal := []) :
    Except String ByteArray :=
  match ((putPayloadM sched guesses).run).run ByteArray.empty with
  | (.ok _, bytes) => .ok bytes
  | (.error e, _) => .error e

/-- Decode a standalone §7 payload into `(CircuitSchedule, List Src.Proposal)`. -/
def decodePayload (bytes : ByteArray) : Except String (CircuitSchedule × List Src.Proposal) :=
  _root_.Ixon.runGetExact getPayloadM bytes

/-- Encode `(sched, guesses)` as a framed §7 section (`0xE8 0x10 <len> <payload>`). -/
def encodeSection (sched : CircuitSchedule) (guesses : List Src.Proposal := []) :
    Except String ByteArray := do
  let payload ← encodePayload sched guesses
  return _root_.Ixon.runPut do
    _root_.Ixon.putTagN 4 sectionFlag sectionVariant
    _root_.Ixon.putTagN 0 0 payload.size.toUInt64
    _root_.Ixon.putBytes payload

private def peekHasSection : _root_.Ixon.GetM Bool := do
  let st ← get
  return st.idx + 2 ≤ st.bytes.size &&
    st.bytes[st.idx]! == 0xE8 && st.bytes[st.idx + 1]! == 0x10

private def getSectionM : _root_.Ixon.GetM (CircuitSchedule × List Src.Proposal) := do
  let tag ← _root_.Ixon.getTagN 4
  if tag.flag != sectionFlag || tag.value != sectionVariant then
    throw s!"ixon-schedule: expected §7 tag (0xE, {sectionVariant}), got (0x{tag.flag}, {tag.value})"
  let payloadLen := (← _root_.Ixon.getTagN 0).value
  let st ← get
  if payloadLen.toNat > st.bytes.size - st.idx then
    throw s!"ixon-schedule: §7 length {payloadLen} exceeds remaining {st.bytes.size - st.idx} bytes"
  let payloadBytes ← _root_.Ixon.getBytes payloadLen.toNat
  match decodePayload payloadBytes with
  | .ok res => return res
  | .error e => throw e

/-- Decode one framed §7 section (`0xE8 0x10 <len> <payload>`). -/
def decodeSection (bytes : ByteArray) : Except String (CircuitSchedule × List Src.Proposal) :=
  _root_.Ixon.runGetExact getSectionM bytes

/-! ## Skipping §4 (`names`), §5 (`named`), §6 (`comms`) inside `V3.Env.metadata` -/

private def skipMetadataPrefixAndGetSection :
    _root_.Ixon.GetM (Option (CircuitSchedule × List Src.Proposal)) := do
  -- §4: names (numNames × (64-byte addr, tag, [parent 64-byte, len, bytes]))
  let numNames := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numNames 65
  for _ in [0:numNames.toNat] do
    skipBytes 64
    let tag ← _root_.Ixon.getU8
    match tag with
    | 0 => pure ()
    | 1 | 2 =>
      skipBytes 64
      let len := (← _root_.Ixon.getTagN 0).value
      _root_.Ixon.checkCount len 1
      skipBytes len.toNat
    | t => throw s!"ixon-schedule: §4 invalid name component tag {t}"

  -- §5: named (numNamed × (nameIdx, constRank, hint, metaLen, metaBytes))
  let numNamed := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numNamed 4
  for _ in [0:numNamed.toNat] do
    let _ ← _root_.Ixon.getTagN 0
    let _ ← _root_.Ixon.getTagN 0
    let _ ← _root_.Ixon.getTagN 0
    let metaLen := (← _root_.Ixon.getTagN 0).value
    _root_.Ixon.checkCount metaLen 1
    skipBytes metaLen.toNat

  -- §6: comms (numComms × 192 fixed bytes: addr(64) + secret(64) + payload(64))
  let numComms := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numComms 192
  skipBytes (numComms.toNat * 192)

  -- Optional §7: circuit metadata (`0xE8 0x10`), followed immediately by EOF
  let st ← get
  if st.idx == st.bytes.size then
    return none
  if ← peekHasSection then
    let res ← getSectionM
    let stEnd ← get
    if stEnd.idx != stEnd.bytes.size then
      throw s!"ixon-schedule: {stEnd.bytes.size - stEnd.idx} trailing bytes after §7 circuit metadata"
    return some res
  else
    throw s!"ixon-schedule: {st.bytes.size - st.idx} trailing bytes after §6 comms"

/-- Decode optional §7 circuit metadata directly from `IxCC.Ixon.V3.Env.metadata`.
    Returns `.ok none` for empty metadata or legacy `.ixe` files without §7. -/
def decodeMetadata (metadata : ByteArray) :
    Except String (Option (CircuitSchedule × List Src.Proposal)) :=
  if metadata.isEmpty then
    .ok none
  else
    _root_.Ixon.runGetExact skipMetadataPrefixAndGetSection metadata

/-- Decode optional §7 circuit metadata directly from an already-decoded `V3.Env`. -/
def fromEnv (env : Ixon.V3.Env) :
    Except String (Option (CircuitSchedule × List Src.Proposal)) :=
  decodeMetadata env.metadata

private def skipObjectTableFast : _root_.Ixon.GetM Unit := do
  let count := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount count 65
  for _ in [0:count.toNat] do
    skipBytes 64
    let len := (← _root_.Ixon.getTagN 0).value
    _root_.Ixon.checkCount len 1
    skipBytes len.toNat

private def getFromIxeBytesFastM :
    _root_.Ixon.GetM (Option (CircuitSchedule × List Src.Proposal)) := do
  let tag ← _root_.Ixon.getTagN 4
  unless tag.flag == 0xE && (tag.value == Ixon.V3.envVersion || tag.value == Ixon.V3.boundEnvVersion) do
    throw s!"ixon-schedule: unsupported .ixe envelope version {tag.value} (expected 4 or 5)"
  -- Header: merkle root (64B), optional main, assumptions, optional v5 binding
  skipBytes 64
  match ← _root_.Ixon.getU8 with
  | 0 => pure ()
  | 1 => skipBytes 64
  | b => throw s!"ixon-schedule: invalid optional main tag {b}"
  let numAssump := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numAssump 64
  skipBytes (numAssump.toNat * 64)
  if tag.value == Ixon.V3.boundEnvVersion then
    skipBytes 64
    let bindingLen := (← _root_.Ixon.getTagN 0).value
    _root_.Ixon.checkCount bindingLen 1
    skipBytes bindingLen.toNat
  -- §1 blobs, §2 consts (skipped without hashing or AST decoding), §3 hints
  skipObjectTableFast
  skipObjectTableFast
  let numHints := (← _root_.Ixon.getTagN 0).value
  _root_.Ixon.checkCount numHints 2
  for _ in [0:numHints.toNat] do
    let _ ← _root_.Ixon.getTagN 0
    let _ ← _root_.Ixon.getTagN 0
  let st ← get
  if st.idx == st.bytes.size then
    return none
  skipMetadataPrefixAndGetSection

/-- Fast O(#entries) extraction of optional §7 circuit metadata directly from
    raw `.ixe` bytes, skipping Header + §1–§3 without hashing or decoding
    constants. Ideal for `ixcc-aiur` CLI startup before full ingress runs. -/
def fromIxeBytesFast (bytes : ByteArray) :
    Except String (Option (CircuitSchedule × List Src.Proposal)) :=
  _root_.Ixon.runGetExact getFromIxeBytesFastM bytes

/-! ## Equality helpers and elaboration-time `#guard` verification suite -/

/-- Structural equality on `Src.Proposal` for round-trip testing. -/
def beqProposal (a b : Src.Proposal) : Bool :=
  a.kind == b.kind &&
  a.subject == b.subject &&
  a.theorem? == b.theorem? &&
  a.target? == b.target? &&
  a.arity? == b.arity? &&
  a.checker? == b.checker? &&
  a.comp? == b.comp? &&
  a.name? == b.name?

private def beqProposals : List Src.Proposal → List Src.Proposal → Bool
  | [], [] => true
  | x :: xs, y :: ys => beqProposal x y && beqProposals xs ys
  | _, _ => false

private def roundTripsBoth (s : CircuitSchedule) (gs : List Src.Proposal) : Bool :=
  match encodeSection s gs >>= decodeSection with
  | .ok (s', gs') => ScheduleJson.beqSchedule s' s && beqProposals gs' gs
  | .error _ => false

private def matchesScheduleJson (s : CircuitSchedule) : Bool :=
  match encodePayload s [] >>= decodePayload, ScheduleJson.fromJson (ScheduleJson.toJson s) with
  | .ok (sBin, gs), .ok sJson =>
    gs.isEmpty && ScheduleJson.beqSchedule sBin sJson
  | _, _ => false

#guard roundTripsBoth CircuitSchedule.default []
#guard matchesScheduleJson CircuitSchedule.default
#guard roundTripsBoth ScheduleJson.sampleSchedule []
#guard matchesScheduleJson ScheduleJson.sampleSchedule
#guard roundTripsBoth ScheduleJson.sampleExtendedSchedule []
#guard matchesScheduleJson ScheduleJson.sampleExtendedSchedule

private def sampleFuelAndGuessesSched : CircuitSchedule :=
  { rangeCheck := .pairTable
    autoInline := false
    inlineMaxNodes := 64
    filterJpCaptures := true
    demandLink := true
    byAddress :=
      [ (Address.replicate 0x01,
          { inline := .always
            group := some "g"
            unroll := some 4
            lanes := some 2
            isStatic := true
            repr := some (.limbs 4 64)
            intrinsic := some "op"
            splitFastpath := true
            fuelParam := some "n"
            noFuel := false })
      , (Address.replicate 0x02,
          { inline := .never
            repr := some (.flatArray 8)
            noFuel := true }) ]
    byFun := [(0, { inline := .never })]
    groups := [("g", ["c0"])]
    aiurConfig :=
      { maxDegree := 4
        shareAuxiliaries := true
        eliminateSelectors := false
        propagateScopes := true
        simplifyConstraints := true
        propagateValues := false
        mergeLookups := true
        deduplicate := true }
    budget :=
      { maxChips := some 16
        maxCallsPerChip := some 64
        maxTotalColumns := some 200 } }

private def sampleGoldenGuesses : List Src.Proposal :=
  [ { kind := .guess
      subject := Address.replicate 0x10
      checker? := some (Address.replicate 0x20)
      theorem? := some (Address.replicate 0x30)
      comp? := some (Address.replicate 0x40)
      name? := some "f" } ]

private def sampleTwoGuesses : List Src.Proposal :=
  sampleGoldenGuesses ++
  [ { kind := .guess
      subject := Address.replicate 0x50
      checker? := some (Address.replicate 0x60)
      theorem? := some (Address.replicate 0x70)
      comp? := none
      name? := none } ]

#guard roundTripsBoth sampleFuelAndGuessesSched sampleGoldenGuesses
#guard roundTripsBoth sampleFuelAndGuessesSched sampleTwoGuesses
#guard matchesScheduleJson sampleFuelAndGuessesSched

/-- Cross-language golden §7 section bytes (431 bytes), bit-identical to
    `Ix/Ixon/CircuitMeta.lean` (`Tests/Ix/CircuitMeta.lean`) and Rust
    `crates/ixon/src/circuit_meta.rs`. -/
def expectedGoldenSectionBytes : ByteArray :=
  let rep (b : UInt8) : ByteArray := ⟨(List.replicate 64 b).toArray⟩
  ByteArray.mk #[
    -- Outer §7 header: TagN(4, 0xE, 24) + TagN0(427) = [0x81, 0x2B]
    0xE8, 0x10, 0x81, 0x2B,
    -- Header + aiurConfig + budget
    0x01, 0x1A, 0x40, 0x04, 0x6D, 0x15, 0x10, 0x40, 0x80, 0x48,
    -- byAddress count = 2
    0x02
  ] ++
  rep 0x01 ++
  ByteArray.mk #[
    0x83, 0x7D, 0x01, 0x67, 0x04, 0x02, 0x03, 0x04, 0x40, 0x02, 0x6F, 0x70, 0x01, 0x6E
  ] ++
  rep 0x02 ++
  ByteArray.mk #[
    0x83, 0xC2, 0x04, 0x08,
    -- byFun: count=1, (0, never)
    0x01, 0x00, 0x02,
    -- groups: count=1, ("g", ["c0"])
    0x01, 0x01, 0x67, 0x01, 0x02, 0x63, 0x30,
    -- guesses: count=1, flags=0x03 (hasComp | hasName)
    0x01, 0x03
  ] ++
  rep 0x10 ++ rep 0x20 ++ rep 0x30 ++ rep 0x40 ++
  ByteArray.mk #[0x01, 0x66]

#guard expectedGoldenSectionBytes.size == 431
#guard match encodeSection sampleFuelAndGuessesSched sampleGoldenGuesses with
  | .ok bytes => bytes == expectedGoldenSectionBytes
  | .error _ => false

-- Parity between decoded §7 guesses and `Src.Hints.ofK1Json`
private def sampleGuessJsonMatches : Bool :=
  let k1 := Lean.Json.mkObj [
    ("format", .str "ixcc/k1-equations/1"),
    ("roots", .arr #[]),
    ("equations", .arr #[]),
    ("guesses", .arr #[
      Lean.Json.mkObj [
        ("subject", .str "f"),
        ("subject_address", .str (Address.replicate 0x10).toHex),
        ("checker_address", .str (Address.replicate 0x20).toHex),
        ("theorem_address", .str (Address.replicate 0x30).toHex),
        ("completeness_address", .str (Address.replicate 0x40).toHex)
      ]
    ])
  ]
  match decodeSection expectedGoldenSectionBytes, Src.Hints.ofK1Json k1 with
  | .ok (_, gsBin), .ok hJson => beqProposals gsBin hJson.proposals.toList
  | _, _ => false

#guard sampleGuessJsonMatches

-- Metadata prefix (§4 + §5 + §6) tests
private def sampleLegacyMetadata : ByteArray :=
  let rep (b : UInt8) : ByteArray := ⟨(List.replicate 64 b).toArray⟩
  -- §4: 2 names: anon (tag 0) and Str "foo" (tag 1)
  ByteArray.mk #[0x02] ++
  rep 0x00 ++ ByteArray.mk #[0x00] ++
  rep 0xAA ++ ByteArray.mk #[0x01] ++ rep 0x00 ++ ByteArray.mk #[0x03, 0x66, 0x6F, 0x6F] ++
  -- §5: 1 named entry with 2-byte opaque metadata blob
  ByteArray.mk #[0x01, 0x01, 0x00, 0x00, 0x02, 0xDE, 0xAD] ++
  -- §6: 1 comm (192 bytes)
  ByteArray.mk #[0x01] ++ rep 0x11 ++ rep 0x22 ++ rep 0x33

#guard (decodeMetadata ByteArray.empty).isOk
#guard match decodeMetadata ByteArray.empty with | .ok none => true | _ => false
#guard match decodeMetadata sampleLegacyMetadata with | .ok none => true | _ => false
#guard match decodeMetadata (sampleLegacyMetadata ++ expectedGoldenSectionBytes) with
  | .ok (some (s, gs)) =>
    ScheduleJson.beqSchedule s sampleFuelAndGuessesSched && beqProposals gs sampleGoldenGuesses
  | _ => false
#guard (decodeMetadata (sampleLegacyMetadata ++ ByteArray.mk #[0xAB])).isOk == false
#guard (decodeMetadata (sampleLegacyMetadata ++ expectedGoldenSectionBytes ++ ByteArray.mk #[0x00])).isOk == false

-- Fast full-.ixe skip tests (both v4 0xE4 and v5 0xE5 with role binding)
private def synthIxe (v5 : Bool) (metaBytes : ByteArray) : ByteArray :=
  let rep (b : UInt8) : ByteArray := ⟨(List.replicate 64 b).toArray⟩
  let hdr :=
    ByteArray.mk #[if v5 then 0xE5 else 0xE4] ++
    rep 0x00 ++ -- root
    ByteArray.mk #[0x00, 0x00] ++ -- main = none, 0 assumptions
    (if v5 then rep 0xBB ++ ByteArray.mk #[0x02, 0x01, 0x02] else ByteArray.empty)
  -- §1: 1 blob (2 bytes), §2: 1 const (3 bytes), §3: 1 hint (delta=1, hint=0)
  let body :=
    ByteArray.mk #[0x01] ++ rep 0x01 ++ ByteArray.mk #[0x02, 0xCA, 0xFE] ++
    ByteArray.mk #[0x01] ++ rep 0x02 ++ ByteArray.mk #[0x03, 0xD0, 0x01, 0x00] ++
    ByteArray.mk #[0x01, 0x01, 0x00]
  hdr ++ body ++ metaBytes

#guard match fromIxeBytesFast (synthIxe false sampleLegacyMetadata) with | .ok none => true | _ => false
#guard match fromIxeBytesFast (synthIxe true (sampleLegacyMetadata ++ expectedGoldenSectionBytes)) with
  | .ok (some (s, gs)) =>
    ScheduleJson.beqSchedule s sampleFuelAndGuessesSched && beqProposals gs sampleGoldenGuesses
  | _ => false
-- Anonymous `.ixe` (empty §4/§5/§6 = [0, 0, 0]) + §7 still carries full address-keyed schedule & guesses
#guard match fromIxeBytesFast (synthIxe true (ByteArray.mk #[0x00, 0x00, 0x00] ++ expectedGoldenSectionBytes)) with
  | .ok (some (s, gs)) =>
    ScheduleJson.beqSchedule s sampleFuelAndGuessesSched && beqProposals gs sampleGoldenGuesses
  | _ => false

-- Negative fail-closed rejection guards
private def patchByte (ba : ByteArray) (idx : Nat) (val : UInt8) : ByteArray :=
  ⟨ba.data.set! idx val⟩

#guard (decodeSection (patchByte expectedGoldenSectionBytes 4 2)).isOk == false -- bad version
#guard (decodeSection (patchByte expectedGoldenSectionBytes 5 0x20)).isOk == false -- reserved header flag
#guard (decodeSection (patchByte expectedGoldenSectionBytes 5 0x03)).isOk == false -- rangeCheck = 3
#guard (decodeSection (patchByte expectedGoldenSectionBytes 8 0x80)).isOk == false -- reserved aiurConfig bit
#guard (decodeSection (patchByte expectedGoldenSectionBytes 9 0x20)).isOk == false -- reserved budget mask
#guard (decodeSection (expectedGoldenSectionBytes.extract 0 (expectedGoldenSectionBytes.size - 1))).isOk == false -- truncated
#guard (encodeSection { byAddress := [(Address.replicate 0x01, { fuelParam := some "n", noFuel := true })] } []).isOk == false
#guard (encodeSection { byAddress := [(Address.replicate 0x01, { unroll := some 0 })] } []).isOk == false
#guard (encodeSection { byAddress := [(Address.replicate 0x01, { lanes := some 0 })] } []).isOk == false
#guard (encodeSection { byAddress := [(Address.replicate 0x01, { group := some "" })] } []).isOk == false
#guard (encodeSection { byAddress := [(Address.replicate 0x01, { intrinsic := some "" })] } []).isOk == false
#guard (encodeSection { byAddress := [(Address.replicate 0x01, { repr := some (.limbs 0 64) })] } []).isOk == false
#guard (encodeSection { byAddress := [(Address.replicate 0x01, { repr := some (.flatArray 0) })] } []).isOk == false

end IxCC.AiurBackend.IxonSchedule
