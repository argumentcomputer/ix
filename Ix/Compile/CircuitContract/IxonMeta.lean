/-
  Native Ixon §7 binary circuit metadata exporter (`Ix.Compile.CircuitContract.IxonMeta`).

  Reads registered `Ix.Circuit` attributes and Tier-2 `guess` specs from
  `circuitAttrExtension` and joins them directly against `Lean.Name → Address`
  to produce an unhashed `Ixon.CircuitMeta` payload embedded inside `.ixe` §7
  (zero JSON, zero constant content-address mutation).

  * Closure-scoped: only declarations present in `nameToAddr` contribute.
  * Deterministic: entries are ordered by `(Address.cmpBytes, declName)`.
  * Fail-closed: rejects conflicting per-address directives, conflicting
    closure-wide range-check modes, conflicting guesses, missing guess
    companions, or out-of-range integer values.
  * Backwards-compatible: returns `none` when a closure carries no non-default
    circuit metadata so plain `.ixe` files emit zero §7 bytes.
-/
module

public import Ix.Ixon
public import Ix.Compile.CircuitContract.Basic
public import Ix.Compile.CircuitContract.Emit

set_option autoImplicit false

public section

namespace Ix.Compile.CircuitContract

private def toIxonInlinePolicy : CircuitInlinePolicy → Ixon.CircuitInlinePolicy
  | .auto => .auto
  | .always => .always
  | .never => .never

private def toIxonRangeCheckMode : CircuitRangeCheckMode → Ixon.CircuitRangeCheckMode
  | .auto => .auto
  | .smallTable => .smallTable
  | .pairTable => .pairTable

private def natToU64Checked (ctx : String) (n : Nat) : Except String UInt64 :=
  if n < UInt64.size then
    .ok n.toUInt64
  else
    .error s!"circuit_meta: {ctx} value {n} exceeds UInt64 range"

private def optNatToU64Checked (ctx : String) : Option Nat → Except String (Option UInt64)
  | none => .ok none
  | some n => some <$> natToU64Checked ctx n

private def toIxonReprChecked (ctx : String) : CircuitRepr → Except String Ixon.CircuitRepr
  | .field => .ok .field
  | .u32 => .ok .u32
  | .u64 => .ok .u64
  | .limbs k b => do
    if k == 0 || b == 0 then
      throw s!"circuit_meta: {ctx} limbs ({k}, {b}) must be >= 1"
    return .limbs (← natToU64Checked s!"{ctx}.limbs.count" k)
                  (← natToU64Checked s!"{ctx}.limbs.bits" b)
  | .flatArray n => do
    if n == 0 then
      throw s!"circuit_meta: {ctx} flatArray len must be >= 1"
    return .flatArray (← natToU64Checked s!"{ctx}.flatArray.len" n)
  | .wordStream => .ok .wordStream

private def toIxonFnScheduleChecked (ctx : String) (fs : EmittedFnSchedule) :
    Except String Ixon.CircuitFnSchedule := do
  let unroll ← match fs.unroll with
    | none => pure none
    | some u =>
      if u == 0 then throw s!"circuit_meta: {ctx}.unroll must be >= 1"
      some <$> natToU64Checked s!"{ctx}.unroll" u
  let lanes ← match fs.lanes with
    | none => pure none
    | some l =>
      if l == 0 then throw s!"circuit_meta: {ctx}.lanes must be >= 1"
      some <$> natToU64Checked s!"{ctx}.lanes" l
  let repr ← match fs.repr with
    | none => pure none
    | some r => some <$> toIxonReprChecked s!"{ctx}.repr" r
  if let some g := fs.group then
    if g.isEmpty then throw s!"circuit_meta: {ctx}.group must be non-empty"
  if let some intr := fs.intrinsic then
    if intr.isEmpty then throw s!"circuit_meta: {ctx}.intrinsic must be non-empty"
  if let some fp := fs.fuelParam then
    if fp.isEmpty then throw s!"circuit_meta: {ctx}.fuelParam must be non-empty"
  if fs.fuelParam.isSome && fs.noFuel then
    throw s!"circuit_meta: {ctx} cannot set both fuelParam and noFuel"
  return {
    inline := toIxonInlinePolicy fs.inline
    group := fs.group
    unroll
    lanes
    isStatic := fs.isStatic
    repr
    intrinsic := fs.intrinsic
    splitFastpath := fs.splitFastpath
    fuelParam := fs.fuelParam
    noFuel := fs.noFuel
  }

private def toIxonBudgetChecked (b : CircuitBudget) : Except String Ixon.CircuitBudget := do
  return {
    maxChips := ← optNatToU64Checked "budget.maxChips" b.maxChips
    maxColumns := ← optNatToU64Checked "budget.maxColumns" b.maxColumns
    maxCallsPerChip := ← optNatToU64Checked "budget.maxCallsPerChip" b.maxCallsPerChip
    maxMemoryPerChip := ← optNatToU64Checked "budget.maxMemoryPerChip" b.maxMemoryPerChip
    maxTotalColumns := ← optNatToU64Checked "budget.maxTotalColumns" b.maxTotalColumns
  }

private def toIxonAiurConfigChecked (c : AiurOptimizerOptions) :
    Except String Ixon.CircuitAiurConfig := do
  return {
    maxDegree := ← natToU64Checked "aiurConfig.maxDegree" c.maxDegree
    shareAuxiliaries := c.shareAuxiliaries
    eliminateSelectors := c.eliminateSelectors
    propagateScopes := c.propagateScopes
    simplifyConstraints := c.simplifyConstraints
    propagateValues := c.propagateValues
    mergeLookups := c.mergeLookups
    deduplicate := c.deduplicate
  }

private def fnScheduleOfAttrEntry (e : CircuitAttrEntry) : EmittedFnSchedule :=
  { inline := e.inline.getD .auto
    group := e.group
    unroll := e.unroll
    lanes := e.lanes
    isStatic := e.isStatic.getD false
    repr := e.repr
    intrinsic := e.intrinsic
    splitFastpath := e.splitFastpath.getD false
    fuelParam := e.fuelParam
    noFuel := e.noFuel.getD false }

private def mergeFnScheduleByAddr (addrHex : String) (a b : EmittedFnSchedule) :
    Except CircuitContractError EmittedFnSchedule := do
  let inline ←
    if a.inline == .auto then pure b.inline
    else if b.inline == .auto || a.inline == b.inline then pure a.inline
    else throw (.conflictingAddressSchedule addrHex s!"inline {repr a.inline} vs {repr b.inline}")
  let group ← match a.group, b.group with
    | none, v => pure v
    | v, none => pure v
    | some x, some y =>
      if x == y then pure (some x)
      else throw (.conflictingAddressSchedule addrHex s!"group \"{x}\" vs \"{y}\"")
  let unroll ← match a.unroll, b.unroll with
    | none, v => pure v
    | v, none => pure v
    | some x, some y =>
      if x == y then pure (some x)
      else throw (.conflictingAddressSchedule addrHex s!"unroll {x} vs {y}")
  let lanes ← match a.lanes, b.lanes with
    | none, v => pure v
    | v, none => pure v
    | some x, some y =>
      if x == y then pure (some x)
      else throw (.conflictingAddressSchedule addrHex s!"lanes {x} vs {y}")
  let isStatic := a.isStatic || b.isStatic
  let repr ← match a.repr, b.repr with
    | none, v => pure v
    | v, none => pure v
    | some x, some y =>
      if x == y then pure (some x)
      else throw (.conflictingAddressSchedule addrHex s!"repr {repr x} vs {repr y}")
  let intrinsic ← match a.intrinsic, b.intrinsic with
    | none, v => pure v
    | v, none => pure v
    | some x, some y =>
      if x == y then pure (some x)
      else throw (.conflictingAddressSchedule addrHex s!"intrinsic \"{x}\" vs \"{y}\"")
  let splitFastpath := a.splitFastpath || b.splitFastpath
  let fuelParam ← match a.fuelParam, b.fuelParam with
    | none, v => pure v
    | v, none => pure v
    | some x, some y =>
      if x == y then pure (some x)
      else throw (.conflictingAddressSchedule addrHex s!"fuelParam \"{x}\" vs \"{y}\"")
  let noFuel := a.noFuel || b.noFuel
  if fuelParam.isSome && noFuel then
    throw (.conflictingAddressSchedule addrHex "conflicting fuelParam and noFuel")
  return { inline, group, unroll, lanes, isStatic, repr, intrinsic, splitFastpath, fuelParam, noFuel }

private def mergeClosureRangeCheck (acc next : CircuitRangeCheckMode) :
    Except CircuitContractError CircuitRangeCheckMode :=
  match acc, next with
  | .auto, m => pure m
  | m, .auto => pure m
  | .smallTable, .smallTable => pure .smallTable
  | .pairTable, .pairTable => pure .pairTable
  | a, b => throw (.conflictingClosureRangeCheck a b)

private def checkAddress32 (name : Lean.Name) (addr : Address) : Except String Unit := do
  if addr.hash.size != 32 then
    throw (toString (CircuitContractError.invalidAddress name (toString addr)))

private def lookupGuessAddr (nameToAddr : Std.HashMap Lean.Name Address)
    (subject target : Lean.Name) (role : String) : Except String Address := do
  let some addr := nameToAddr[target]?
    | throw (toString (CircuitContractError.missingGuessTarget subject target role))
  checkAddress32 target addr
  return addr

private def selectSortedByAddress (env : Lean.Environment)
    (nameToAddr : Std.HashMap Lean.Name Address) :
    Array (Address × Lean.Name × Array CircuitAttrEntry) × Array Lean.Name :=
  let reg := circuitAttrExtension.getState env
  let (selected, missing) := reg.fold (init := (#[], #[])) fun (acc, miss) name entries =>
    match nameToAddr[name]? with
    | some addr => (acc.push (addr, name, entries), miss)
    | none => (acc, miss.push name)
  let sortedSelected := selected.qsort fun a b =>
    match a.1.cmpBytes b.1 with
    | .lt => true
    | .gt => false
    | .eq => a.2.1.toString < b.2.1.toString
  let sortedMissing := missing.qsort fun a b => a.toString < b.toString
  (sortedSelected, sortedMissing)

/-- Declarations carrying `Ix.Circuit` annotations in `env` that are absent
    from the compiled closure's `nameToAddr` map (sorted deterministically). -/
def missingAnnotatedDecls (env : Lean.Environment)
    (nameToAddr : Std.HashMap Lean.Name Address) : Array Lean.Name :=
  (selectSortedByAddress env nameToAddr).2

private def formatMissingDecls (missing : Array Lean.Name) : String :=
  let preview := (missing.extract 0 (min missing.size 20)).toList.map toString
  let suffix := if missing.size > 20 then s!", ... (+{missing.size - 20} more)" else ""
  s!"{", ".intercalate preview}{suffix}"

private def isDefaultCircuitMeta (cm : Ixon.CircuitMeta) : Bool :=
  cm.rangeCheck == .auto &&
  cm.autoInline == true &&
  cm.inlineMaxNodes == 48 &&
  cm.filterJpCaptures == true &&
  cm.demandLink == true &&
  cm.byAddress.isEmpty &&
  cm.byFun.isEmpty &&
  cm.groups.isEmpty &&
  cm.aiurConfig == ({} : Ixon.CircuitAiurConfig) &&
  cm.budget == ({} : Ixon.CircuitBudget) &&
  cm.guesses.isEmpty

/-- Strict fail-closed export of closure-scoped `Ix.Circuit` attributes and
    Tier-2 `guess` specifications directly into an `Ixon.CircuitMeta` payload
    (always returning the payload even when all fields are default). When
    `strict := true`, fails closed if any annotated symbol in `env` is missing
    from `nameToAddr`. -/
def exportCircuitMetaAlwaysChecked
    (env : Lean.Environment)
    (nameToAddr : Std.HashMap Lean.Name Address)
    (opts : ScheduleExportOptions := {})
    (includeNames : Bool := true)
    (strict : Bool := false) :
    Except String Ixon.CircuitMeta := do
  let (selected, missing) := selectSortedByAddress env nameToAddr
  if strict && !missing.isEmpty then
    throw s!"circuit_meta: {missing.size} annotated symbol(s) missing from compiled closure: {formatMissingDecls missing}"
  let mut byAddrMap : Std.HashMap Address EmittedFnSchedule := {}
  let mut guessByAddr : Std.HashMap Address (Lean.Name × Ixon.CircuitGuessMeta) := {}
  let mut rangeCheck : CircuitRangeCheckMode := opts.defaultRangeCheck
  let mut budget : CircuitBudget := opts.baseBudget

  for (addr, name, patches) in selected do
    checkAddress32 name addr
    let addrHex := toString addr
    let merged ← (mergeAttrEntries name patches).mapError toString
    if merged.hasFnDirective then
      let fs := fnScheduleOfAttrEntry merged
      let combined ← match byAddrMap[addr]? with
        | some prev => (mergeFnScheduleByAddr addrHex prev fs).mapError toString
        | none => pure fs
      byAddrMap := byAddrMap.insert addr combined
    if let some b := merged.budget then
      budget := mergeBudget budget b
    if let some rc := merged.rangeCheck then
      rangeCheck ← (mergeClosureRangeCheck rangeCheck rc).mapError toString
    if let some spec := merged.checked then
      let checker ← lookupGuessAddr nameToAddr name spec.checkDecl "checker"
      let theoremAddr ← lookupGuessAddr nameToAddr name spec.uniqueThm "soundness theorem"
      let compAddr ← match spec.compThm with
        | none => pure none
        | some comp => some <$> lookupGuessAddr nameToAddr name comp "completeness theorem"
      let cur : Ixon.CircuitGuessMeta := {
        subject := addr
        checker
        theoremAddr
        compAddr
        name := if includeNames then some name.toString else none
      }
      match guessByAddr[addr]? with
      | none => guessByAddr := guessByAddr.insert addr (name, cur)
      | some (prevName, prev) =>
        if prev.checker != cur.checker ||
           prev.theoremAddr != cur.theoremAddr ||
           prev.compAddr != cur.compAddr then
          throw (toString (CircuitContractError.conflictingAddressGuess addrHex
            s!"'{prevName}' vs '{name}' disagree on checker/theorem/completeness addresses"))

  let sortedByAddrRaw := byAddrMap.toArray.qsort fun a b => a.1.cmpBytes b.1 == .lt
  let mut byAddress : Array (Address × Ixon.CircuitFnSchedule) :=
    Array.emptyWithCapacity sortedByAddrRaw.size
  for (addr, fs) in sortedByAddrRaw do
    let ixFs ← toIxonFnScheduleChecked (toString addr) fs
    byAddress := byAddress.push (addr, ixFs)

  let sortedGroupsRaw := (opts.groups.map fun (g, chips) => (g, chips.toArray)).toArray.qsort
    fun a b => a.1 < b.1
  let mut prevGroup : Option String := none
  for (gname, _) in sortedGroupsRaw do
    if gname.isEmpty then
      throw "circuit_meta: group name must be non-empty"
    if let some prev := prevGroup then
      unless prev < gname do
        throw s!"circuit_meta: duplicate group name '{gname}'"
    prevGroup := some gname

  let guesses := (guessByAddr.toArray.map (·.2.2)).qsort fun a b =>
    a.subject.cmpBytes b.subject == .lt

  let inlineMaxNodes ← natToU64Checked "inlineMaxNodes" opts.inlineMaxNodes
  let aiurConfig ← toIxonAiurConfigChecked opts.aiurConfig
  let ixonBudget ← toIxonBudgetChecked budget
  return {
    rangeCheck := toIxonRangeCheckMode rangeCheck
    autoInline := opts.autoInline
    inlineMaxNodes
    filterJpCaptures := opts.filterJpCaptures
    demandLink := opts.demandLink
    byAddress
    byFun := #[]
    groups := sortedGroupsRaw
    aiurConfig
    budget := ixonBudget
    guesses
  }

/-- Strict fail-closed export of closure-scoped `Ix.Circuit` attributes and
    Tier-2 `guess` specifications directly into an optional `Ixon.CircuitMeta`.
    Returns `.ok none` when no non-default circuit metadata applies to the
    closure, keeping legacy `.ixe` outputs byte-for-byte unchanged. When
    `strict := true`, rejects any annotated symbol missing from `nameToAddr`. -/
def exportCircuitMetaChecked
    (env : Lean.Environment)
    (nameToAddr : Std.HashMap Lean.Name Address)
    (opts : ScheduleExportOptions := {})
    (includeNames : Bool := true)
    (strict : Bool := false) :
    Except String (Option Ixon.CircuitMeta) := do
  let cm ← exportCircuitMetaAlwaysChecked env nameToAddr opts includeNames strict
  if isDefaultCircuitMeta cm then
    return none
  else
    return some cm

/-- `IO` wrapper around `exportCircuitMetaChecked` that warns to stderr when
    annotated schedule symbols are absent from `nameToAddr` (or fails closed
    when `strict := true`). -/
def exportCircuitMetaCheckedIO
    (env : Lean.Environment)
    (nameToAddr : Std.HashMap Lean.Name Address)
    (opts : ScheduleExportOptions := {})
    (includeNames : Bool := true)
    (strict : Bool := false) :
    IO (Option Ixon.CircuitMeta) := do
  let missing := missingAnnotatedDecls env nameToAddr
  if !missing.isEmpty && !strict then
    IO.eprintln s!"[circuit-meta] warning: {missing.size} annotated symbol(s) missing from compiled closure: {formatMissingDecls missing}"
  IO.ofExcept (exportCircuitMetaChecked env nameToAddr opts includeNames strict)

end Ix.Compile.CircuitContract

end
