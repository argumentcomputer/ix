/-
  Ixon §7 Circuit Metadata: pure binary codec for operational `Ix.Circuit`
  scheduling directives and Tier-2 `guess` specifications.

  Carried strictly in the unhashed trailer after §6 (`comms`) of an `.ixe`
  environment (`TagN(4, 0xE, 24)` = `[0xE8, 0x10]`), never entering any
  constant's bytes, constant content address, or the environment's constant
  Merkle root. Omitted completely when absent so legacy `.ixe` files remain
  byte-for-byte identical.

  Mirrors Rust `crates/ixon/src/circuit_meta.rs` and `IxCCAiur.IxonSchedule`
  bit-for-bit.
-/
module

public import Ix.Address
public import IxCK.Ixon.Codec

set_option autoImplicit false

public section

namespace Ixon

/-- TagN (`f = 4`) flag for the §7 circuit-metadata section (`0xE`). -/
def CIRCUIT_META_FLAG : UInt8 := 0xE

/-- TagN (`f = 4`) variant value for §7 circuit metadata (`24`, wire bytes `0xE8 0x10`). -/
def CIRCUIT_META_VARIANT : UInt64 := 24

/-- Inner payload schema version for §7 circuit metadata. -/
def CIRCUIT_META_VERSION : UInt8 := 1

/-- Per-function inlining directive, matching `IxCC.AiurBackend.Schedule.InlinePolicy`. -/
inductive CircuitInlinePolicy where
  | auto
  | always
  | never
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Range-check table strategy, matching `IxCC.AiurBackend.Schedule.RangeCheckMode`. -/
inductive CircuitRangeCheckMode where
  | auto
  | smallTable
  | pairTable
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Advisory circuit value representation tag, matching `Schedule.CircuitRepr`. -/
inductive CircuitRepr where
  | field
  | u32
  | u64
  | limbs (count bits : UInt64)
  | flatArray (len : UInt64)
  | wordStream
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Per-function circuit scheduling directives, matching `Schedule.FnSchedule`. -/
structure CircuitFnSchedule where
  inline : CircuitInlinePolicy := .auto
  group : Option String := none
  unroll : Option UInt64 := none
  lanes : Option UInt64 := none
  isStatic : Bool := false
  repr : Option CircuitRepr := none
  intrinsic : Option String := none
  splitFastpath : Bool := false
  fuelParam : Option String := none
  noFuel : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Fail-closed circuit compilation budget ceilings, matching `Schedule.Budget`. -/
structure CircuitBudget where
  maxChips : Option UInt64 := none
  maxColumns : Option UInt64 := none
  maxCallsPerChip : Option UInt64 := none
  maxMemoryPerChip : Option UInt64 := none
  maxTotalColumns : Option UInt64 := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Formal Aiur optimizer configuration, matching `Aiur.Optimized.Config`. -/
structure CircuitAiurConfig where
  maxDegree : UInt64 := 3
  shareAuxiliaries : Bool := true
  eliminateSelectors : Bool := true
  propagateScopes : Bool := true
  simplifyConstraints : Bool := true
  propagateValues : Bool := true
  mergeLookups : Bool := true
  deduplicate : Bool := true
  deriving BEq, DecidableEq, Repr, Inhabited

/-- One address-keyed Tier-2 non-deterministic `guess f c θ [θc]` specification. -/
structure CircuitGuessMeta where
  subject : Address
  checker : Address
  theoremAddr : Address
  compAddr : Option Address := none
  /-- Optional diagnostic subject name (omitted in `--anon` output). -/
  name : Option String := none
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Unhashed Ixon §7 circuit metadata payload: operational `CircuitSchedule`
    plus Tier-2 `guess` specifications, keyed strictly by 32-byte `Address`. -/
structure CircuitMeta where
  rangeCheck : CircuitRangeCheckMode := .auto
  autoInline : Bool := true
  inlineMaxNodes : UInt64 := 48
  filterJpCaptures : Bool := true
  demandLink : Bool := true
  byAddress : Array (Address × CircuitFnSchedule) := #[]
  byFun : Array (UInt64 × CircuitFnSchedule) := #[]
  groups : Array (String × Array String) := #[]
  aiurConfig : CircuitAiurConfig := {}
  budget : CircuitBudget := {}
  guesses : Array CircuitGuessMeta := #[]
  deriving BEq, DecidableEq, Repr, Inhabited

namespace CircuitMeta

private def putBinStr (s : String) : PutM Unit := do
  let bytes := s.toUTF8
  putTagN 0 0 bytes.size.toUInt64
  putBytes bytes

private def getBinStr (ctx : String) : GetM String := do
  let len := (← getTagN 0).value
  let st ← get
  if len.toNat > st.bytes.size - st.idx then
    throw s!"circuit_meta: {ctx} string length {len} exceeds remaining {st.bytes.size - st.idx} bytes"
  let bytes ← getBytes len.toNat
  match String.fromUTF8? bytes with
  | some s => return s
  | none => throw s!"circuit_meta: invalid UTF-8 in {ctx}"

private def putAddressChecked (ctx : String) (a : Address) : ExceptT String PutM Unit := do
  if a.hash.size != 32 then
    throw s!"circuit_meta: {ctx} address must be 32 bytes, got {a.hash.size}"
  putBytes a.hash

private def putCircuitRepr : CircuitRepr → ExceptT String PutM Unit
  | .field => putU8 0
  | .u32 => putU8 1
  | .u64 => putU8 2
  | .limbs count bits => do
    if count == 0 || bits == 0 then
      throw s!"circuit_meta: limbs count ({count}) and bits ({bits}) must be >= 1"
    putU8 3
    putTagN 0 0 count
    putTagN 0 0 bits
  | .flatArray len => do
    if len == 0 then
      throw "circuit_meta: flatArray len must be >= 1"
    putU8 4
    putTagN 0 0 len
  | .wordStream => putU8 5

private def getCircuitRepr : GetM CircuitRepr := do
  match ← getU8 with
  | 0 => return .field
  | 1 => return .u32
  | 2 => return .u64
  | 3 =>
    let count := (← getTagN 0).value
    let bits := (← getTagN 0).value
    if count == 0 || bits == 0 then
      throw s!"circuit_meta: limbs count ({count}) and bits ({bits}) must be >= 1"
    return .limbs count bits
  | 4 =>
    let len := (← getTagN 0).value
    if len == 0 then
      throw "circuit_meta: flatArray len must be >= 1"
    return .flatArray len
  | 5 => return .wordStream
  | t => throw s!"circuit_meta: invalid CircuitRepr tag {t}"

private def putFnSchedule (fs : CircuitFnSchedule) : ExceptT String PutM Unit := do
  if let some g := fs.group then
    if g.isEmpty then throw "circuit_meta: FnSchedule.group must be non-empty"
  if let some u := fs.unroll then
    if u == 0 then throw "circuit_meta: FnSchedule.unroll must be >= 1"
  if let some l := fs.lanes then
    if l == 0 then throw "circuit_meta: FnSchedule.lanes must be >= 1"
  if let some intr := fs.intrinsic then
    if intr.isEmpty then throw "circuit_meta: FnSchedule.intrinsic must be non-empty"
  if let some fp := fs.fuelParam then
    if fp.isEmpty then throw "circuit_meta: FnSchedule.fuelParam must be non-empty"
  if fs.fuelParam.isSome && fs.noFuel then
    throw "circuit_meta: FnSchedule cannot set both fuelParam and noFuel"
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
  putTagN 0 0 mask
  if let some g := fs.group then putBinStr g
  if let some u := fs.unroll then putTagN 0 0 u
  if let some l := fs.lanes then putTagN 0 0 l
  if let some r := fs.repr then putCircuitRepr r
  if let some intr := fs.intrinsic then putBinStr intr
  if let some fp := fs.fuelParam then putBinStr fp

private def getFnSchedule : GetM CircuitFnSchedule := do
  let mask := (← getTagN 0).value
  if mask >= 0x800 then
    throw s!"circuit_meta: reserved bits set in FnSchedule mask {mask}"
  let inline ← match mask &&& 3 with
    | 0 => pure CircuitInlinePolicy.auto
    | 1 => pure .always
    | 2 => pure .never
    | x => throw s!"circuit_meta: invalid inline policy tag {x}"
  let group ← if (mask &&& 0x004) != 0 then do
      let s ← getBinStr "FnSchedule.group"
      if s.isEmpty then throw "circuit_meta: FnSchedule.group must be non-empty"
      pure (some s)
    else pure none
  let unroll ← if (mask &&& 0x008) != 0 then do
      let u := (← getTagN 0).value
      if u == 0 then throw "circuit_meta: FnSchedule.unroll must be >= 1"
      pure (some u)
    else pure none
  let lanes ← if (mask &&& 0x010) != 0 then do
      let l := (← getTagN 0).value
      if l == 0 then throw "circuit_meta: FnSchedule.lanes must be >= 1"
      pure (some l)
    else pure none
  let isStatic := (mask &&& 0x020) != 0
  let repr ← if (mask &&& 0x040) != 0 then
      some <$> getCircuitRepr
    else pure none
  let intrinsic ← if (mask &&& 0x080) != 0 then do
      let s ← getBinStr "FnSchedule.intrinsic"
      if s.isEmpty then throw "circuit_meta: FnSchedule.intrinsic must be non-empty"
      pure (some s)
    else pure none
  let splitFastpath := (mask &&& 0x100) != 0
  let fuelParam ← if (mask &&& 0x200) != 0 then do
      let s ← getBinStr "FnSchedule.fuelParam"
      if s.isEmpty then throw "circuit_meta: FnSchedule.fuelParam must be non-empty"
      pure (some s)
    else pure none
  let noFuel := (mask &&& 0x400) != 0
  if fuelParam.isSome && noFuel then
    throw "circuit_meta: FnSchedule cannot set both fuelParam and noFuel"
  return { inline, group, unroll, lanes, isStatic, repr, intrinsic, splitFastpath, fuelParam, noFuel }

private def putBudget (b : CircuitBudget) : PutM Unit := do
  let mut mask : UInt8 := 0
  if b.maxChips.isSome then mask := mask ||| 1
  if b.maxColumns.isSome then mask := mask ||| 2
  if b.maxCallsPerChip.isSome then mask := mask ||| 4
  if b.maxMemoryPerChip.isSome then mask := mask ||| 8
  if b.maxTotalColumns.isSome then mask := mask ||| 16
  putU8 mask
  if let some n := b.maxChips then putTagN 0 0 n
  if let some n := b.maxColumns then putTagN 0 0 n
  if let some n := b.maxCallsPerChip then putTagN 0 0 n
  if let some n := b.maxMemoryPerChip then putTagN 0 0 n
  if let some n := b.maxTotalColumns then putTagN 0 0 n

private def getBudget : GetM CircuitBudget := do
  let mask ← getU8
  if mask >= 32 then
    throw s!"circuit_meta: reserved bits set in budget mask {mask}"
  let maxChips ← if (mask &&& 1) != 0 then pure (some (← getTagN 0).value) else pure none
  let maxColumns ← if (mask &&& 2) != 0 then pure (some (← getTagN 0).value) else pure none
  let maxCallsPerChip ← if (mask &&& 4) != 0 then pure (some (← getTagN 0).value) else pure none
  let maxMemoryPerChip ← if (mask &&& 8) != 0 then pure (some (← getTagN 0).value) else pure none
  let maxTotalColumns ← if (mask &&& 16) != 0 then pure (some (← getTagN 0).value) else pure none
  return { maxChips, maxColumns, maxCallsPerChip, maxMemoryPerChip, maxTotalColumns }

private def putAiurConfig (c : CircuitAiurConfig) : PutM Unit := do
  putTagN 0 0 c.maxDegree
  let mut bits : UInt8 := 0
  if c.shareAuxiliaries then bits := bits ||| 1
  if c.eliminateSelectors then bits := bits ||| 2
  if c.propagateScopes then bits := bits ||| 4
  if c.simplifyConstraints then bits := bits ||| 8
  if c.propagateValues then bits := bits ||| 16
  if c.mergeLookups then bits := bits ||| 32
  if c.deduplicate then bits := bits ||| 64
  putU8 bits

private def getAiurConfig : GetM CircuitAiurConfig := do
  let maxDegree := (← getTagN 0).value
  let bits ← getU8
  if bits >= 128 then
    throw s!"circuit_meta: reserved bit set in aiurConfig flags {bits}"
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

/-- Serialize a `CircuitMeta` payload in canonical order (strictly ascending
    keys for `byAddress`, `byFun`, `groups`, and `guesses`). -/
def putPayload (cm : CircuitMeta) : ExceptT String PutM Unit := do
  putU8 CIRCUIT_META_VERSION
  let rcBits : UInt8 := match cm.rangeCheck with
    | .auto => 0
    | .smallTable => 1
    | .pairTable => 2
  let mut flags : UInt8 := rcBits
  if cm.autoInline then flags := flags ||| 4
  if cm.filterJpCaptures then flags := flags ||| 8
  if cm.demandLink then flags := flags ||| 16
  putU8 flags
  putTagN 0 0 cm.inlineMaxNodes
  putAiurConfig cm.aiurConfig
  putBudget cm.budget

  -- byAddress: sorted strictly ascending by address bytes
  let sortedByAddr := cm.byAddress.qsort fun a b => a.1.cmpBytes b.1 == .lt
  putTagN 0 0 sortedByAddr.size.toUInt64
  let mut prevAddr : Option Address := none
  for (addr, fs) in sortedByAddr do
    if let some prev := prevAddr then
      if prev.cmpBytes addr != .lt then
        throw s!"circuit_meta: duplicate byAddress key {addr}"
    prevAddr := some addr
    putAddressChecked "byAddress" addr
    putFnSchedule fs

  -- byFun: sorted strictly ascending by funId
  let sortedByFun := cm.byFun.qsort fun a b => a.1 < b.1
  putTagN 0 0 sortedByFun.size.toUInt64
  let mut prevFun : Option UInt64 := none
  for (fid, fs) in sortedByFun do
    if let some prev := prevFun then
      unless prev < fid do
        throw s!"circuit_meta: duplicate byFun key {fid}"
    prevFun := some fid
    putTagN 0 0 fid
    putFnSchedule fs

  -- groups: sorted strictly ascending by group name
  let sortedGroups := cm.groups.qsort fun a b => a.1 < b.1
  putTagN 0 0 sortedGroups.size.toUInt64
  let mut prevGroup : Option String := none
  for (gname, chips) in sortedGroups do
    if gname.isEmpty then
      throw "circuit_meta: group name must be non-empty"
    if let some prev := prevGroup then
      unless prev < gname do
        throw s!"circuit_meta: duplicate group name '{gname}'"
    prevGroup := some gname
    putBinStr gname
    putTagN 0 0 chips.size.toUInt64
    for chip in chips do
      putBinStr chip

  -- guesses: sorted strictly ascending by subject address bytes
  let sortedGuesses := cm.guesses.qsort fun a b => a.subject.cmpBytes b.subject == .lt
  putTagN 0 0 sortedGuesses.size.toUInt64
  let mut prevSubj : Option Address := none
  for g in sortedGuesses do
    if let some prev := prevSubj then
      if prev.cmpBytes g.subject != .lt then
        throw s!"circuit_meta: duplicate guess subject {g.subject}"
    prevSubj := some g.subject
    if let some nm := g.name then
      if nm.isEmpty then
        throw "circuit_meta: guess diagnostic name must be non-empty when present"
    let mut gflags : UInt8 := 0
    if g.compAddr.isSome then gflags := gflags ||| 1
    if g.name.isSome then gflags := gflags ||| 2
    putU8 gflags
    putAddressChecked "guess.subject" g.subject
    putAddressChecked "guess.checker" g.checker
    putAddressChecked "guess.theorem" g.theoremAddr
    if let some ca := g.compAddr then
      putAddressChecked "guess.comp" ca
    if let some nm := g.name then
      putBinStr nm

/-- Deserialize a `CircuitMeta` payload (without the outer §7 tag/length header). -/
def getPayload : GetM CircuitMeta := do
  let version ← getU8
  if version != CIRCUIT_META_VERSION then
    throw s!"circuit_meta: unsupported version {version} (expected {CIRCUIT_META_VERSION})"
  let flags ← getU8
  if flags >= 32 then
    throw s!"circuit_meta: reserved bits set in header flags {flags}"
  let rangeCheck ← match flags &&& 3 with
    | 0 => pure CircuitRangeCheckMode.auto
    | 1 => pure .smallTable
    | 2 => pure .pairTable
    | x => throw s!"circuit_meta: invalid rangeCheck tag {x}"
  let autoInline := (flags &&& 4) != 0
  let filterJpCaptures := (flags &&& 8) != 0
  let demandLink := (flags &&& 16) != 0
  let inlineMaxNodes := (← getTagN 0).value
  let aiurConfig ← getAiurConfig
  let budget ← getBudget

  -- byAddress
  let numByAddr := (← getTagN 0).value
  checkCount numByAddr 33
  let mut byAddress : Array (Address × CircuitFnSchedule) := Array.emptyWithCapacity numByAddr.toNat
  for _ in [0:numByAddr.toNat] do
    let addr : Address ← Serialize.get
    if let some (prev, _) := byAddress.back? then
      if prev.cmpBytes addr != .lt then
        throw "circuit_meta: byAddress keys not strictly ascending"
    let fs ← getFnSchedule
    byAddress := byAddress.push (addr, fs)

  -- byFun
  let numByFun := (← getTagN 0).value
  checkCount numByFun 2
  let mut byFun : Array (UInt64 × CircuitFnSchedule) := Array.emptyWithCapacity numByFun.toNat
  for _ in [0:numByFun.toNat] do
    let fid := (← getTagN 0).value
    if let some (prev, _) := byFun.back? then
      unless prev < fid do
        throw "circuit_meta: byFun keys not strictly ascending"
    let fs ← getFnSchedule
    byFun := byFun.push (fid, fs)

  -- groups
  let numGroups := (← getTagN 0).value
  checkCount numGroups 2
  let mut groups : Array (String × Array String) := Array.emptyWithCapacity numGroups.toNat
  for _ in [0:numGroups.toNat] do
    let gname ← getBinStr "groups.name"
    if gname.isEmpty then
      throw "circuit_meta: group name must be non-empty"
    if let some (prev, _) := groups.back? then
      unless prev < gname do
        throw "circuit_meta: group names not strictly ascending"
    let numChips := (← getTagN 0).value
    checkCount numChips 1
    let mut chips : Array String := Array.emptyWithCapacity numChips.toNat
    for _ in [0:numChips.toNat] do
      chips := chips.push (← getBinStr "groups.chip")
    groups := groups.push (gname, chips)

  -- guesses
  let numGuesses := (← getTagN 0).value
  checkCount numGuesses 97
  let mut guesses : Array CircuitGuessMeta := Array.emptyWithCapacity numGuesses.toNat
  for _ in [0:numGuesses.toNat] do
    let gflags ← getU8
    if gflags >= 4 then
      throw s!"circuit_meta: reserved bits set in guess flags {gflags}"
    let subject : Address ← Serialize.get
    if let some prev := guesses.back? then
      if prev.subject.cmpBytes subject != .lt then
        throw "circuit_meta: guess subjects not strictly ascending"
    let checker : Address ← Serialize.get
    let theoremAddr : Address ← Serialize.get
    let compAddr ← if (gflags &&& 1) != 0 then some <$> (Serialize.get (α := Address)) else pure none
    let name ← if (gflags &&& 2) != 0 then do
        let s ← getBinStr "guess.name"
        if s.isEmpty then throw "circuit_meta: guess diagnostic name must be non-empty"
        pure (some s)
      else pure none
    guesses := guesses.push { subject, checker, theoremAddr, compAddr, name }

  return {
    rangeCheck, autoInline, inlineMaxNodes, filterJpCaptures, demandLink,
    byAddress, byFun, groups, aiurConfig, budget, guesses
  }

/-- Serialize a `CircuitMeta` payload to standalone bytes (without the §7 section header). -/
def serPayload (cm : CircuitMeta) : Except String ByteArray :=
  match ((putPayload cm).run).run ByteArray.empty with
  | (.ok _, bytes) => .ok bytes
  | (.error e, _) => .error e

/-- Deserialize a standalone `CircuitMeta` payload (exact buffer match). -/
def dePayload (bytes : ByteArray) : Except String CircuitMeta :=
  runGetExact getPayload bytes

/-- Write the §7 circuit-metadata section (`TagN(4, 0xE, 24)` + length + payload). -/
def putSection (cm : CircuitMeta) : ExceptT String PutM Unit := do
  let payload ← match serPayload cm with
    | .ok b => pure b
    | .error e => throw e
  putTagN 4 CIRCUIT_META_FLAG CIRCUIT_META_VARIANT
  putTagN 0 0 payload.size.toUInt64
  putBytes payload

/-- Serialize the framed §7 circuit-metadata section (`0xE8 0x10 <len> <payload>`). -/
def serSection (cm : CircuitMeta) : Except String ByteArray :=
  match ((putSection cm).run).run ByteArray.empty with
  | (.ok _, bytes) => .ok bytes
  | (.error e, _) => .error e

/-- Check whether the remaining cursor starts with the §7 section header (`0xE8 0x10`). -/
def peekHasSection : GetM Bool := do
  let st ← get
  return st.idx + 2 ≤ st.bytes.size &&
    st.bytes[st.idx]! == 0xE8 && st.bytes[st.idx + 1]! == 0x10

/-- Read one framed §7 circuit-metadata section (`0xE8 0x10 <len> <payload>`),
    enforcing exact payload framing. -/
def getSection : GetM CircuitMeta := do
  let tag ← getTagN 4
  if tag.flag != CIRCUIT_META_FLAG || tag.value != CIRCUIT_META_VARIANT then
    throw s!"circuit_meta: expected section tag (0xE, {CIRCUIT_META_VARIANT}), got (0x{tag.flag.toNat.toDigits 16}, {tag.value})"
  let payloadLen := (← getTagN 0).value
  let stBefore ← get
  if payloadLen.toNat > stBefore.bytes.size - stBefore.idx then
    throw s!"circuit_meta: section length {payloadLen} exceeds remaining {stBefore.bytes.size - stBefore.idx} bytes"
  let payloadBytes ← getBytes payloadLen.toNat
  match runGetExact getPayload payloadBytes with
  | .ok cm => return cm
  | .error e => throw s!"circuit_meta: {e}"

/-- Read the optional §7 circuit-metadata section after §6 (`comms`).
    Returns `none` when already at EOF, parses §7 when the cursor begins with
    `0xE8 0x10`, and returns `none` without consuming bytes otherwise so the
    caller's trailing-bytes check rejects arbitrary garbage uniformly. -/
def getOptSection : GetM (Option CircuitMeta) := do
  if ← peekHasSection then
    some <$> getSection
  else
    return none

end CircuitMeta

/-- Append a framed §7 circuit-metadata section to already-serialized `.ixe`
    bytes (whose §6 `comms` section is complete and has no §7 trailer).
    Byte-identical to `serEnvWithCircuitMeta env (some cm)`. -/
def appendCircuitMetaSection (ixeBytes : ByteArray) (cm : CircuitMeta) :
    Except String ByteArray := do
  let sec ← CircuitMeta.serSection cm
  return ixeBytes ++ sec

end Ixon

end
