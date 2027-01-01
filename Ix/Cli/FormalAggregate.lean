module
public import Ix.Cli.FormalAiur
public import Ix.TagRegistry
public import Ix.Address.LegacyBlake3
public import Ix.Cli.PureStarkVerifier
public import Ix.Cli.WhirD2
public import Ix.Cli.Compression
public import Ix.Cli.StarkShrinker
public import Ix.Cli.AiurCompression
public import Ix.Cli.ClaimPolicy
public import Ix.Aggr.Verification
public import Ix.Aggr.Coverage
public import Ix.Cert.V7.Envelope

/-! The formal recursive verifier's identity, its trusted acceptance check
(`verify`, `accept`), and the commands that prove on the aggregate
controller. The controller builds every witness, binding discharge
included; the circuits check each fold relation and child proof again, and
`accept` recomputes the expected root statement from the environment before
a root is printed. `Tests/FormalAdvice.lean` keeps a Lean advice builder as
the reference the controller's encoder is checked against. -/
public section
namespace Ix.Cli.FormalAggregate
open Lean Aggr FormalAiur

def artifact (p : Cli.Parsed) (registry : FormalProver.Registry) : IO Selected :=
  aggregationArtifact p registry

structure Identity where
  key : ByteArray
  index : Nat

def identity (system : FormalProver.System) (recursive : Bool) : IO Identity := do
  let (key, index, channel) ← system.identity recursive
  unless channel == Aiur.functionChannel.n do throw (IO.userError "unexpected formal call namespace")
  return { key, index }

/-- How the two certified systems' claims are addressed: their verifying
keys, entry indices and the identity blob aggregates commit to. -/
structure Keys where
  ixvm : Identity
  aggr : Identity
  allowed : ByteArray

/-- The certified IxVM and aggregation programs a command selected: their
package files, their systems and their keys. -/
structure Context extends Keys where
  ixvmArtifact : String
  aggrArtifact : String
  ixvmSystem : FormalProver.System
  aggrSystem : FormalProver.System
  compiledIxvm : Bool := false
  uncertified : Bool := false
  fixedIxvmVk : Bool := false
  rowCap? : Option Nat := none
  vcfg : BatchVerifier.Config := {}

def aggrIdentity (p : Cli.Parsed) (registry : FormalProver.Registry) :
    IO (Selected × FormalProver.System × Identity) := do
  let selected ← artifact p registry
  let aggrSystem ← selected.system
  let aggr ← identity aggrSystem true
  return (selected, aggrSystem, aggr)

/-- Aggregation-only verification context: the aggregation key and entry index and the
identity blob, read without compiling or loading IxVM (the pinned IxVM verifying-key digest and
entry index come from `FormalKeys`). On the default path it also holds the loaded aggregation
STARK system, on which the Rust cross-check and the program source of the Lean key check run.
On the pure-Lean production path (`--aggr-vk`) no `.ixa` is loaded and `aggrSystem?` is
`none`. -/
structure VerifyContext where
  aggr : Identity
  allowed : ByteArray
  aggrSystem? : Option FormalProver.System := none
  compiledIxvm : Bool := false
  uncertified : Bool := false
  fixedIxvmVk : Bool := false
  devKeysOuter : Bool := false
  vcfg : BatchVerifier.Config := {}

def VerifyContext.ofContext (ctx : Context) : VerifyContext :=
  { aggr := ctx.aggr, allowed := ctx.allowed, aggrSystem? := some ctx.aggrSystem,
    compiledIxvm := ctx.compiledIxvm, uncertified := ctx.uncertified,
    fixedIxvmVk := ctx.fixedIxvmVk, vcfg := ctx.vcfg }

/-- The `ClaimPolicy.Route` for `ctx` and whether the proof is compressed / shrunk. -/
def VerifyContext.route (ctx : VerifyContext) (packed : Bool) (zk : Bool := false)
    (devKeysOuter : Bool := ctx.devKeysOuter) : ClaimPolicy.Route :=
  if ctx.compiledIxvm then
    if packed then
      .compiledCompressed (uncertified := ctx.uncertified) (zk := zk)
        (fixedIxvmVk := ctx.fixedIxvmVk) (devKeysOuter := devKeysOuter)
    else
      .compiledAggregated (uncertified := ctx.uncertified) (fixedIxvmVk := ctx.fixedIxvmVk)
  else
    if packed then
      .compressed (devKeysOuter := devKeysOuter) (fixedIxvmVk := ctx.fixedIxvmVk)
    else
      .aggregate (fixedIxvmVk := ctx.fixedIxvmVk)

def VerifyContext.statementBytesForRaw (ctx : VerifyContext) (outClaimBytes : ByteArray) :
    ByteArray :=
  let pub := Aggr.pubInput ctx.allowed outClaimBytes
  MultiStark.serializeClaims #[Aiur.buildClaim ctx.aggr.index pub #[]]

def VerifyContext.statementBytes (ctx : VerifyContext) (claim : Ix.Claim) : ByteArray :=
  ctx.statementBytesForRaw (Ix.Claim.ser claim)

private structure AdmittedCompiledIxvm where
  selected : Selected
  system : FormalProver.System
  identity : Identity
  pin : FormalAiur.CompiledIxvmPin
  explicitPkg? : Option String
  explicitVk? : Option String
  expectedEntry? : Option Nat
  allowDevKeys : Bool
  uncertified : Bool

/-- Fail-closed host guard for compiled-IxVM aggregation: `MultiStark::ix_aggr` only
enforces `MAX_BATCH_ROWS = 2^39` on `kind = 0` child proofs, so an artifact
must carry an authenticated pin (`pin.pinAuthenticated = true`, verified via
`--ixvm-compiled-pin-digest`) and satisfy `checkStaticHfuelParametric` (with
conservatively scaled `rom_depth`) AND `groupedCallDepth + 1 ≤ 2^56` at `2^39`
(`pin.staticHfuelAt2_39Ok`) regardless of its pinned `row_cap`. Fails closed
unless `--allow-uncertified-ixvm` (or `--dev-keys` for an unauthenticated pin)
is explicitly passed (in which case marks `aggrUncertified := true`). -/
def checkAggregatorRowCapHfuel (pin : CompiledIxvmPin) (allowUncertified : Bool)
    (allowDevKeys : Bool := false) : IO Bool := do
  let mut uncertified := false
  if !pin.pinAuthenticated then
    unless allowUncertified || allowDevKeys do
      throw (IO.userError s!"compiled IxVM aggregation refused: pin file {pin.pinPath} \
        is unauthenticated (unsigned .ixa.pin.json metadata cannot certify MultiStark::ix_aggr's \
        2^39 child row limit; pass --ixvm-compiled-pin-digest <64-hex>, or \
        --allow-uncertified-ixvm / --dev-keys to explicitly opt in as uncertified)")
    IO.eprintln s!"[aiur] WARNING: compiled IxVM pin {pin.pinPath} has no \
      --ixvm-compiled-pin-digest (--allow-uncertified-ixvm / --dev-keys); MultiStark::ix_aggr's \
      2^39 child row/hfuel bound is unauthenticated; no compiled-IxVM soundness theorem covers it"
    uncertified := true
  if !pin.staticHfuelAt2_39Ok then
    unless allowUncertified do
      throw (IO.userError s!"compiled IxVM aggregation refused: pin row_cap={pin.rowCap?} \
        (aggregator limit 2^39 = {compiledIxvmMaxRowCap}) and its fuel_erase_min={pin.fuelEraseMin} \
        fails the static hfuel bound at MultiStark::ix_aggr's 2^39 child row limit (pass \
        --allow-uncertified-ixvm to explicitly opt in as uncertified)")
    IO.eprintln s!"[aiur] WARNING: compiled IxVM pin row_cap={pin.rowCap?} fails static \
      hfuel bound at MultiStark::ix_aggr's 2^39 child row limit (--allow-uncertified-ixvm); \
      no compiled-IxVM soundness theorem covers it"
    uncertified := true
  return uncertified

/-- Fail-closed row-cap / static-hfuel host guard on an optional `CompiledIxvmPin` for
compiled-IxVM aggregation:
when `pin? = some pin`, delegates to `checkAggregatorRowCapHfuel pin allowUncertified allowDevKeys`;
when `pin? = none`, fails closed unless `allowUncertified = true` (in which case it warns and returns
`aggrUncertified := true`), because `tools/formal-aiur.keys` carries no `row_cap` / `fuel_erase_min`
metadata to certify `MultiStark::ix_aggr`'s `2^39` child row budget. -/
def checkAggregatorRowCapHfuelOpt (pin? : Option CompiledIxvmPin) (allowUncertified : Bool)
    (allowDevKeys : Bool := false) : IO Bool := do
  match pin? with
  | some pin => checkAggregatorRowCapHfuel pin allowUncertified allowDevKeys
  | none =>
    unless allowUncertified do
      throw (IO.userError "compiled IxVM aggregation refused: missing --ixvm-compiled-pin \
        metadata (cannot verify row_cap / fuel_erase_min against MultiStark::ix_aggr's 2^39 \
        child row limit from VK digest alone; pass --ixvm-compiled-pin <FILE.pin.json>, or \
        --allow-uncertified-ixvm to explicitly opt in as uncertified)")
    IO.eprintln "[aiur] WARNING: compiled IxVM aggregation without --ixvm-compiled-pin metadata \
      (--allow-uncertified-ixvm); MultiStark::ix_aggr's 2^39 child row/hfuel bound is not \
      verified; no compiled-IxVM soundness theorem covers it"
    return true

/-- Fail-closed certified-provenance admission and identity verification of a compiled IxVM
(`IxVM-C`) artifact for aggregation (`context` and `verifyContext`), using 3-tier
`FormalAiur.resolveCompiledIxvmArtifact` (explicit flag/env -> cache ->
`IxCCAiur` subprocess auto-build). Requires an authoritative trust anchor (`ixvm-c` in
`tools/formal-aiur.keys`, `--ixvm-compiled-digest`, or `--ixvm-compiled-vk-digest` +
`--ixvm-compiled-entry`) unless `--dev-keys` is paired with an explicit custom artifact;
respects `--allow-uncertified-ixvm`, checks static hfuel compatibility with
`MultiStark::ix_aggr`'s `2^39` ceiling, and marks `uncertified = true` whenever the pin
is uncertified or lacks an authoritative trust anchor. -/
private def admitCompiledIxvmSystem (p : Cli.Parsed)
    (missingModifierMsg : String) (allowAutoBuild : Bool := true) :
    IO (FormalProver.Registry × AdmittedCompiledIxvm) := do
  FormalAiur.rejectIxvmACompiledConflict p
  let hasArtifactSource ← FormalAiur.hasExplicitIxvmArtifactSource p
  if FormalAiur.hasCompiledIxvmModifierFlags p && !hasArtifactSource then
    throw (IO.userError missingModifierMsg)
  let committedPin? ← FormalKeys.pinned? FormalKeys.compiledIxvmProgram
  let explicitPkg? ← FormalAiur.resolveExplicitCompiledPkgDigest p
  let explicitVk? ← FormalAiur.resolveExplicitCompiledVkDigest p
  let explicitEntry? := (p.flag? "ixvm-compiled-entry").map (·.as! Nat)
  let allowDevKeys ← FormalAiur.devKeysForIxvm p
  let allowUncertified := p.hasFlag "allow-uncertified-ixvm"
  let hasAuthoritativePin :=
    committedPin?.isSome || explicitPkg?.isSome || (explicitVk?.isSome && explicitEntry?.isSome)
  unless hasAuthoritativePin || allowDevKeys do
    if explicitVk?.isSome && explicitEntry?.isNone then
      throw (IO.userError "compiled IxVM aggregation refused: --ixvm-compiled-vk-digest was \
        supplied without a committed `ixvm-c` pin, --ixvm-compiled-digest, or explicit \
        --ixvm-compiled-entry (the verifying key does not bind the function-table entry index; \
        pass --ixvm-compiled-entry <N> or --ixvm-compiled-digest <64-hex>, or --dev-keys for \
        unpinned development verification)")
    throw (IO.userError "compiled IxVM aggregation refused: tools/formal-aiur.keys has no \
      committed `ixvm-c` pin and no explicit --ixvm-compiled-digest or --ixvm-compiled-vk-digest \
      was supplied (unsigned .ixa.pin.json metadata alone is not a trust anchor; pass an explicit \
      digest pin or --dev-keys for unpinned development verification)")
  let (ixvmPath, pin) ← FormalAiur.resolveCompiledIxvmArtifact p (allowAutoBuild := allowAutoBuild)
  let aggrUncertified ← checkAggregatorRowCapHfuel pin allowUncertified allowDevKeys
  FormalAiur.checkCompiledVkConsistency explicitVk? pin.vkBlake3?
  let expectedEntry? ← FormalAiur.resolveCompiledEntryIndex p pin.entryIndex?
  let registry ← FormalProver.Registry.new
  let ixvmProgram ← registry.loadWithRowCap ixvmPath pin.rowCap?
  let ixvmSelected : Selected := {
    registry
    program := ixvmProgram
    path := ixvmPath
    compiledPin? := some pin
  }
  let livePkgAddr ← FormalAiur.checkLoadedProgramIdentity ixvmSelected pin
  checkExecutor .ixvm ixvmSelected
  let ixvmSystem ← ixvmSelected.system
  let (ixvmKey, ixvmIndex, ixvmChannel) ← ixvmSystem.identity false
  FormalAiur.checkCompiledIxvmIdentity pin explicitPkg? explicitVk? explicitEntry? allowDevKeys
    ixvmKey ixvmIndex ixvmChannel livePkgAddr
  let uncertified := allowUncertified || allowDevKeys ||
    !(pin.certifiedOk && pin.pinAuthenticated && hasAuthoritativePin) || aggrUncertified
  return (registry, {
    selected := ixvmSelected
    system := ixvmSystem
    identity := { key := ixvmKey, index := ixvmIndex }
    pin
    explicitPkg?
    explicitVk?
    expectedEntry?
    allowDevKeys
    uncertified
  })

/-- The aggregation verification context of `ix verify` and `ix compress`:
- when `FormalAiur.compiledIxvmSelected p` (the default `IxVM-C` backend):
  - with `--aggr-vk` and no custom compiled-IxVM overrides: authenticates the embedded
    `tools/ixvm-c.pin.json` against the committed `ixvm-c` pin and builds `allowed` via
    `FormalKeys.pinnedAllowedForCommittedCompiledIxvmAggr` with zero FFI and no `.ixa`;
  - with `--aggr-vk` + `--ixvm-vk`: runs the pure-Lean zero-FFI compiled-IxVM path
    (`FormalKeys.pinnedAllowedForCompiledIxvmAggr`);
  - with zero custom compiled-IxVM overrides (no `--ixvm-vk`, `--ixvm-compiled*`, or
    `--aiur-artifact`): authenticates embedded `tools/ixvm-c.pin.json` against committed
    `ixvm-c` and binds `allowed` without loading the `IxVM-C` `.ixa`
    (`FormalKeys.pinnedAllowedForCommittedCompiledIxvmAggr`);
  - otherwise loads the compiled IxVM `.ixa` or `--ixvm-vk` with full certified pin validation;
- when `--ixvm-a` is set:
  - with `--aggr-vk`, the pure-Lean production path (`FormalKeys.pinnedAllowedForIxvmAAggr`);
  - with `--fixed-ixvm-vk`, the table-backed fixed `kind = 0` IxVM-A aggregation artifact;
  - otherwise the aggregation system only with `FormalKeys.pinnedAllowedForIxvmAAggr`. -/
private def verifyContextCore (p : Cli.Parsed) (vcfg : BatchVerifier.Config := {}) :
    IO VerifyContext := do
  FormalAiur.rejectIxvmACompiledConflict p
  let fixed ← FormalAiur.fixedIxvmVkEnabled p
  if FormalAiur.compiledIxvmSelected p then
    let allowUncertified := p.hasFlag "allow-uncertified-ixvm"
    let allowDevKeys ← FormalAiur.devKeysForIxvm p
    let hasExplicitIxvm ← FormalAiur.hasExplicitCustomIxvm p
    let hasCustomCompiledFlags := FormalAiur.hasCompiledIxvmModifierFlags p || hasExplicitIxvm
    if FormalAiur.productionSelected p .aggregation then
      if p.hasFlag "ixvm-compiled" then
        throw (IO.userError "--aggr-vk loads no .ixa and cannot be combined with --ixvm-compiled \
          (pass --ixvm-vk <VK> with --ixvm-compiled-pin and/or --ixvm-compiled-vk-digest instead)")
      if FormalAiur.productionSelected p .ixvm then
        if (Ix.Cli.Options.parseAggrMode p).toOption == some (some .fixed) then
          throw (IO.userError "--aggr-vk cannot be combined with --aggr-mode fixed: custom \
            fixed-IxVM-VK aggregation keys are not pinned in tools/formal-aiur.keys")
        let (ixvmKey, ixvmIndex, ixvmChannel, certified, pin?) ← FormalAiur.loadCompiledIxvmVkWithPin p
        unless ixvmChannel == Aiur.functionChannel.n do
          throw (IO.userError s!"unexpected formal call namespace: expected \
            {Aiur.functionChannel.n}, got {ixvmChannel}")
        let aggrUncertified ← checkAggregatorRowCapHfuelOpt pin? allowUncertified allowDevKeys
        let (aggrKey, aggrIndex, aggrChannel) ← FormalAiur.loadPinnedVk p .aggregation
        unless aggrChannel == Aiur.functionChannel.n do
          throw (IO.userError s!"unexpected formal call namespace: expected \
            {Aiur.functionChannel.n}, got {aggrChannel}")
        let explicitVk? ← FormalAiur.resolveExplicitCompiledVkDigest p
        let cliEntry? := (p.flag? "ixvm-compiled-entry").map (·.as! Nat)
        let allowed ← FormalKeys.pinnedAllowedForCompiledIxvmAggr ixvmKey ixvmIndex aggrKey aggrIndex
          (explicitVkDigest? := explicitVk?) (explicitEntry? := cliEntry?)
          (allowDevKeys := allowDevKeys) (allowUnpinnedEntry := allowUncertified)
        return { aggr := { key := aggrKey, index := aggrIndex }, allowed, aggrSystem? := none,
                 compiledIxvm := true, uncertified := !certified || aggrUncertified }
      if hasCustomCompiledFlags then
        throw (IO.userError "pure-Lean compiled IxVM aggregate verification (--aggr-vk) requires \
          --ixvm-vk <IXVM.vk> alongside compiled IxVM pin flags")
      -- Zero-flag default IxVM-C with `--aggr-vk`: authenticate embedded `tools/ixvm-c.pin.json`
      -- against committed `ixvm-c` pin without loading IxVM `.ixa` or needing `--ixvm-vk`.
      let some cp ← FormalKeys.pinned? FormalKeys.compiledIxvmProgram
        | throw (IO.userError "pure-Lean compiled IxVM aggregate verification (--aggr-vk) requires \
            a committed `ixvm-c` pin in tools/formal-aiur.keys, or --ixvm-vk <IXVM.vk> alongside \
            compiled IxVM pin flags (or --backend ixvm-a for Aiur-authored IxVM-A)")
      let embPin? ← FormalAiur.loadEmbeddedCompiledIxvmPin cp allowUncertified
      let aggrUncertified ← checkAggregatorRowCapHfuelOpt embPin? allowUncertified allowDevKeys
      let certifiedPin := match embPin? with
        | some ep => ep.certifiedOk && ep.pinAuthenticated
        | none => false
      if fixed then
        if (← FormalKeys.pinned? FormalKeys.compiledAggrProgram).isNone then
          throw (IO.userError s!"--aggr-vk cannot be combined with --aggr-mode fixed: \
            tools/formal-aiur.keys has no committed `{FormalKeys.compiledAggrProgram}` pin")
        let (aggrKey, aggrIndex, aggrChannel) ← FormalAiur.loadPinnedFixedCompiledAggrVk p
        unless aggrChannel == Aiur.functionChannel.n do
          throw (IO.userError s!"unexpected formal call namespace: expected \
            {Aiur.functionChannel.n}, got {aggrChannel}")
        let allowed ← FormalKeys.pinnedAllowedForCommittedCompiledFixedIxvmAggrVk aggrKey aggrIndex
        return { aggr := { key := aggrKey, index := aggrIndex }, allowed, aggrSystem? := none,
                 compiledIxvm := true,
                 uncertified := !certifiedPin || allowUncertified || allowDevKeys || aggrUncertified,
                 fixedIxvmVk := true }
      let (aggrKey, aggrIndex, aggrChannel) ← FormalAiur.loadPinnedVk p .aggregation
      unless aggrChannel == Aiur.functionChannel.n do
        throw (IO.userError s!"unexpected formal call namespace: expected \
          {Aiur.functionChannel.n}, got {aggrChannel}")
      let allowed ← FormalKeys.pinnedAllowedForCommittedCompiledIxvmAggr aggrKey aggrIndex
      return { aggr := { key := aggrKey, index := aggrIndex }, allowed, aggrSystem? := none,
               compiledIxvm := true,
               uncertified := !certifiedPin || allowUncertified || allowDevKeys || aggrUncertified }
    if FormalAiur.productionSelected p .ixvm then
      let (ixvmKey, ixvmIndex, ixvmChannel, certified, pin?) ← FormalAiur.loadCompiledIxvmVkWithPin p
      unless ixvmChannel == Aiur.functionChannel.n do
        throw (IO.userError s!"unexpected formal call namespace: expected \
          {Aiur.functionChannel.n}, got {ixvmChannel}")
      let aggrUncertified ← checkAggregatorRowCapHfuelOpt pin? allowUncertified allowDevKeys
      let explicitVk? ← FormalAiur.resolveExplicitCompiledVkDigest p
      let cliEntry? := (p.flag? "ixvm-compiled-entry").map (·.as! Nat)
      let registry ← FormalProver.Registry.new
      if fixed then
        FormalAiur.checkFixedIxvmKeyAdmissible ixvmKey vcfg
        let aggrSelected ← match ← FormalAiur.fixedIxvmExternalArtifactPath? p with
          | some aggrPath => do
            let s ← Selected.load registry aggrPath
            checkFixedAggrExecutor s
            pure s
          | none => FormalAiur.fixedIxvmAggregationArtifact p registry ixvmKey vcfg
        let aggrSystem ← aggrSelected.system
        let aggr ← identity aggrSystem true
        let baked ← aggrSelected.program.fixedIxvmKey
        let allowed ← FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr ixvmKey ixvmIndex
          aggr.key aggr.index baked (artifactDigest? := none)
          (explicitVkDigest? := explicitVk?) (explicitEntry? := cliEntry?)
          (pinVkDigest? := (pin?.bind (·.vkBlake3?)).map toString)
          (allowDevKeys := allowDevKeys) (allowUnpinnedEntry := allowUncertified)
          (pinEntry? := pin?.bind (·.entryIndex?))
          (pinPackageDigest? := pin?.map (fun pin => toString pin.packageBlake3))
        return { aggr, allowed, aggrSystem? := some aggrSystem,
                 compiledIxvm := true, uncertified := !certified || aggrUncertified,
                 fixedIxvmVk := true }
      let (_, aggrSystem, aggr) ← aggrIdentity p registry
      let allowed ← FormalKeys.pinnedAllowedForCompiledIxvmAggr ixvmKey ixvmIndex aggr.key aggr.index
        (explicitVkDigest? := explicitVk?) (explicitEntry? := cliEntry?)
        (pinVkDigest? := (pin?.bind (·.vkBlake3?)).map toString)
        (allowDevKeys := allowDevKeys) (allowUnpinnedEntry := allowUncertified)
        (pinEntry? := pin?.bind (·.entryIndex?))
        (pinPackageDigest? := pin?.map (fun pin => toString pin.packageBlake3))
      return { aggr, allowed, aggrSystem? := some aggrSystem,
               compiledIxvm := true, uncertified := !certified || aggrUncertified }
    -- Zero-flag default IxVM-C aggregate verification fast path: authenticate embedded
    -- `tools/ixvm-c.pin.json` against committed `ixvm-c` without loading/compiling IxVM `.ixa`.
    if !hasCustomCompiledFlags then
      if let some cp ← FormalKeys.pinned? FormalKeys.compiledIxvmProgram then
        if let some embPin ← FormalAiur.loadEmbeddedCompiledIxvmPin cp allowUncertified then
          let aggrUncertified ← checkAggregatorRowCapHfuel embPin allowUncertified allowDevKeys
          let uncertified := allowUncertified || allowDevKeys || !embPin.certifiedOk ||
            !embPin.pinAuthenticated || aggrUncertified
          if fixed then
            let fastAggrPath? ← match ← FormalAiur.fixedIxvmExternalArtifactPath? p with
              | some path => pure (some path)
              | none => FormalAiur.cachedPinnedFixedIxvmAggrPath? p
            if let some aggrPath := fastAggrPath? then
              let registry ← FormalProver.Registry.new
              let aggrSelected ← Selected.load registry aggrPath
              checkFixedAggrExecutor aggrSelected
              let aggrSystem ← aggrSelected.system
              let aggr ← identity aggrSystem true
              let baked ← aggrSelected.program.fixedIxvmKey
              let allowed ← FormalKeys.pinnedAllowedForCommittedCompiledFixedIxvmAggr
                aggr.key aggr.index baked
              return { aggr, allowed, aggrSystem? := some aggrSystem,
                       compiledIxvm := true, uncertified, fixedIxvmVk := true }
          else
            let registry ← FormalProver.Registry.new
            let (_, aggrSystem, aggr) ← aggrIdentity p registry
            let allowed ← FormalKeys.pinnedAllowedForCommittedCompiledIxvmAggr aggr.key aggr.index
            return { aggr, allowed, aggrSystem? := some aggrSystem,
                     compiledIxvm := true, uncertified }
    let (registry, c) ← admitCompiledIxvmSystem p
      "compiled IxVM aggregate verification requires --ixvm-compiled <ARTIFACT.ixa> \
       (or --ixvm-vk <VK> on the pure-Lean zero-FFI path)" (allowAutoBuild := false)
    if fixed then
      FormalAiur.checkFixedIxvmKeyAdmissible c.identity.key vcfg
      let aggrSelected ← match ← FormalAiur.fixedIxvmExternalArtifactPath? p with
        | some aggrPath => do
          let s ← Selected.load registry aggrPath
          checkFixedAggrExecutor s
          pure s
        | none => FormalAiur.fixedIxvmAggregationArtifact p registry c.identity.key vcfg
      let aggrSystem ← aggrSelected.system
      let aggr ← identity aggrSystem true
      let baked ← aggrSelected.program.fixedIxvmKey
      let allowed ← FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr c.identity.key c.identity.index
        aggr.key aggr.index baked (artifactDigest? := some c.pin.packageBlake3)
        (explicitVkDigest? := c.explicitVk?) (explicitEntry? := c.expectedEntry?)
        (explicitPkgDigest? := c.explicitPkg?) (pinVkDigest? := c.pin.vkBlake3?.map toString)
        (allowDevKeys := c.allowDevKeys) (pinEntry? := c.pin.entryIndex?)
      return { aggr, allowed, aggrSystem? := some aggrSystem,
               compiledIxvm := true, uncertified := c.uncertified, fixedIxvmVk := true }
    let (_, aggrSystem, aggr) ← aggrIdentity p registry
    let allowed ← FormalKeys.pinnedAllowedCompiledIxvm c.pin.packageBlake3
      c.identity.key c.identity.index aggr.key aggr.index
      (explicitVkDigest? := c.explicitVk?) (explicitEntry? := c.expectedEntry?)
      (explicitPkgDigest? := c.explicitPkg?) (pinVkDigest? := c.pin.vkBlake3?.map toString)
      (allowDevKeys := c.allowDevKeys) (pinEntry? := c.pin.entryIndex?)
    return { aggr, allowed, aggrSystem? := some aggrSystem,
             compiledIxvm := true, uncertified := c.uncertified }
  if FormalAiur.productionSelected p .aggregation then
    if fixed then
      if (← FormalKeys.pinned? FormalKeys.ixvmAFixedAggrProgram).isNone then
        throw (IO.userError s!"--aggr-vk cannot be combined with --aggr-mode fixed: \
          tools/formal-aiur.keys has no committed `{FormalKeys.ixvmAFixedAggrProgram}` pin")
      let (key, index, channel) ← FormalAiur.loadPinnedFixedIxvmAAggrVk p
      unless channel == Aiur.functionChannel.n do
        throw (IO.userError s!"unexpected formal call namespace: expected \
          {Aiur.functionChannel.n}, got {channel}")
      let allowed ← FormalKeys.pinnedAllowedForCommittedFixedIxvmAAggrVk key index
      return { aggr := { key, index }, allowed, fixedIxvmVk := true }
    let (key, index, channel) ← FormalAiur.loadPinnedVk p .aggregation
    unless channel == Aiur.functionChannel.n do
      throw (IO.userError s!"unexpected formal call namespace: expected \
        {Aiur.functionChannel.n}, got {channel}")
    let allowed ← FormalKeys.pinnedAllowedForIxvmAAggr key index
    return { aggr := { key, index }, allowed }
  let registry ← FormalProver.Registry.new
  if fixed then
    let fastAggrPath? ← match ← FormalAiur.fixedIxvmExternalArtifactPath? p with
      | some path => pure (some path)
      | none => FormalAiur.cachedPinnedIxvmAFixedAggrPath? p
    if let some aggrPath := fastAggrPath? then
      let aggrSelected ← Selected.load registry aggrPath
      checkFixedAggrExecutor aggrSelected
      let aggrSystem ← aggrSelected.system
      let aggr ← identity aggrSystem true
      let baked ← aggrSelected.program.fixedIxvmKey
      let allowed ← FormalKeys.pinnedAllowedForFixedIxvmAggr aggr.key aggr.index baked
      return { aggr, allowed, aggrSystem? := some aggrSystem, fixedIxvmVk := true }
    let ixvmSelected ← FormalAiur.artifact p registry
    let ixvmSystem ← ixvmSelected.system
    let ixvm ← identity ixvmSystem false
    FormalKeys.check FormalKeys.ixvmAProgram ixvm.key
    FormalKeys.checkEntry FormalKeys.ixvmAProgram ixvm.index
    let aggrSelected ← FormalAiur.fixedIxvmAggregationArtifact p registry ixvm.key vcfg
    let aggrSystem ← aggrSelected.system
    let aggr ← identity aggrSystem true
    let baked ← aggrSelected.program.fixedIxvmKey
    let allowed ← FormalKeys.pinnedAllowedFixedIxvm ixvm.key ixvm.index aggr.key aggr.index baked
    return { aggr, allowed, aggrSystem? := some aggrSystem, fixedIxvmVk := true }
  let (_, aggrSystem, aggr) ← aggrIdentity p registry
  let allowed ← FormalKeys.pinnedAllowedForIxvmAAggr aggr.key aggr.index
  return { aggr, allowed, aggrSystem? := some aggrSystem }

def verifyContext (p : Cli.Parsed) (vcfg : BatchVerifier.Config := {}) : IO VerifyContext := do
  FormalAiur.rejectVerifyEnvVars p
  let vc ← verifyContextCore p vcfg
  return { vc with devKeysOuter := p.hasFlag "dev-keys", vcfg }

/-- The certified IxVM and aggregation systems of the command, whose keys
must be the pinned ones (`FormalKeys.pinnedAllowedCompiledIxvm` for default
compiled `IxVM-C`, or `FormalKeys.pinnedAllowedIxvmA` under
`--ixvm-a`); the identity blob is built from the pins. In
`--fixed-ixvm-vk` mode, IxVM is checked against its pin and the aggregation
artifact's baked-in `FixedIxvmKey` digest must equal that IxVM key digest
(`FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr` or
`FormalKeys.pinnedAllowedFixedIxvm`). -/
def context (p : Cli.Parsed) (vcfg : BatchVerifier.Config := {}) : IO Context := do
  FormalAiur.rejectIxvmACompiledConflict p
  let fixed ← FormalAiur.fixedIxvmVkEnabled p
  if FormalAiur.compiledIxvmSelected p then
    let (registry, c) ← admitCompiledIxvmSystem p
      "compiled IxVM aggregation requires --ixvm-compiled <ARTIFACT.ixa>"
    if fixed then
      let aggrSelected ← FormalAiur.fixedIxvmAggregationArtifact p registry c.identity.key vcfg
      let aggrSystem ← aggrSelected.system
      let aggr ← identity aggrSystem true
      let baked ← aggrSelected.program.fixedIxvmKey
      let allowed ← FormalKeys.pinnedAllowedForCompiledFixedIxvmAggr c.identity.key c.identity.index
        aggr.key aggr.index baked (artifactDigest? := some c.pin.packageBlake3)
        (explicitVkDigest? := c.explicitVk?) (explicitEntry? := c.expectedEntry?)
        (explicitPkgDigest? := c.explicitPkg?) (pinVkDigest? := c.pin.vkBlake3?.map toString)
        (allowDevKeys := c.allowDevKeys) (pinEntry? := c.pin.entryIndex?)
      return { ixvmArtifact := c.selected.path, aggrArtifact := aggrSelected.path,
               ixvmSystem := c.system, aggrSystem, ixvm := c.identity, aggr, allowed,
               compiledIxvm := true, uncertified := c.uncertified, fixedIxvmVk := true,
               rowCap? := c.pin.rowCap? }
    let (aggrSelected, aggrSystem, aggr) ← aggrIdentity p registry
    let allowed ← FormalKeys.pinnedAllowedCompiledIxvm c.pin.packageBlake3
      c.identity.key c.identity.index aggr.key aggr.index
      (explicitVkDigest? := c.explicitVk?) (explicitEntry? := c.expectedEntry?)
      (explicitPkgDigest? := c.explicitPkg?) (pinVkDigest? := c.pin.vkBlake3?.map toString)
      (allowDevKeys := c.allowDevKeys) (pinEntry? := c.pin.entryIndex?)
    return { ixvmArtifact := c.selected.path, aggrArtifact := aggrSelected.path,
             ixvmSystem := c.system, aggrSystem, ixvm := c.identity, aggr, allowed,
             compiledIxvm := true, uncertified := c.uncertified, rowCap? := c.pin.rowCap? }
  let registry ← FormalProver.Registry.new
  if fixed then
    let ixvmSelected ← FormalAiur.artifact p registry
    let ixvmSystem ← ixvmSelected.system
    let ixvm ← identity ixvmSystem false
    FormalKeys.check FormalKeys.ixvmAProgram ixvm.key
    FormalKeys.checkEntry FormalKeys.ixvmAProgram ixvm.index
    let aggrSelected ← FormalAiur.fixedIxvmAggregationArtifact p registry ixvm.key vcfg
    let aggrSystem ← aggrSelected.system
    let aggr ← identity aggrSystem true
    let baked ← aggrSelected.program.fixedIxvmKey
    let allowed ← FormalKeys.pinnedAllowedFixedIxvm ixvm.key ixvm.index aggr.key aggr.index baked
    return { ixvmArtifact := ixvmSelected.path, aggrArtifact := aggrSelected.path, ixvmSystem,
             aggrSystem, ixvm, aggr, allowed, fixedIxvmVk := true }
  let selected ← selectAll p registry #[.ixvm, .aggregation]
  let (some ixvmSelected, some aggrSelected) := (selected[0]?, selected[1]?)
    | throw (IO.userError "missing selected programs")
  let ixvmSystem ← ixvmSelected.system
  let aggrSystem ← aggrSelected.system
  let aggr ← identity aggrSystem true
  let ixvm ← identity ixvmSystem false
  let allowed ← FormalKeys.pinnedAllowedIxvmA ixvm.key ixvm.index aggr.key aggr.index
  return { ixvmArtifact := ixvmSelected.path, aggrArtifact := aggrSelected.path, ixvmSystem,
           aggrSystem, ixvm, aggr, allowed }

def outerClaim (ctx : Keys) (kind : ChildKind) (claim : Ix.Claim) : Array Aiur.G :=
  match kind with
  | .ixvm => Aiur.buildClaim ctx.ixvm.index (MultiStark.digestGs (Ix.Claim.ser claim)) #[]
  | .aggr => Aggr.aggregateOuterClaim ctx.allowed ctx.aggr.index claim

/-- 4-byte family prefix shared by all Aiur L3 compressed proof payloads (`IXL3*`). -/
def l3ProofFamilyPrefix : ByteArray := "IXL3".toUTF8

/-- Reserved/retired 8-byte envelope tag formerly used for BN254 Aiur L3 PLONK
proofs (`IXL3BN1\0`). Retired and removed in Ix 0.6.0; rejected fail-closed. -/
def retiredL3Bn254ProofTag : ByteArray := "IXL3BN1\x00".toUTF8

/-- Whether `proof` carries the retired BN254 Aiur L3 envelope (`IXL3BN1\0`). -/
def isRetiredL3Bn254Proof (proof : ByteArray) : Bool :=
  proof.extract 0 retiredL3Bn254ProofTag.size == retiredL3Bn254ProofTag

/-- 8-byte envelope tag for BLS12-381 Aiur L3 PLONK proofs (`IXL3BL1\0`). -/
def l3Bls12381ProofTag : ByteArray := "IXL3BL1\x00".toUTF8

/-- Whether `proof` carries a supported BLS12-381 Aiur L3 compressed proof
envelope (`IXL3BL1\0`; retired `IXL3BN1\0` returns `false`). -/
def isL3Proof (proof : ByteArray) : Bool :=
  proof.extract 0 l3Bls12381ProofTag.size == l3Bls12381ProofTag

/-- Verify a BLS12-381 Aiur L3 proof envelope (`IXL3BL1\0`) against serialized
claim bytes and an independently BLAKE3-pinned `ix-l3-verifier-v1` bundle file.
Returns `"<curve>\t<setup>"`. -/
@[extern "rs_l3_verify_bundle"]
opaque verifyL3Bundle (proof claim : @& ByteArray)
  (bundlePath bundlePin : @& String) (allowDevelopment : Bool) : IO String

/-- Whether `proof` carries a retired Protocol `v6` (`Fp^3` + BLAKE3) wire envelope
(`IXSTARK6\0`, `IXAIUR2\0`, `IXAGGR2\0`, or `F8 00 00 06`). Retired in Ix 0.6.0 and
rejected fail-closed on every active verification and compression path. -/
def isRetiredV6Proof (proof : ByteArray) : Bool :=
  Ix.TagRegistry.isRetiredV6ProofTag proof

/-- Canonical fail-closed error message for retired Protocol `v6` wire envelopes. -/
def retiredV6ErrorMessage (label : String) : String :=
  s!"{label}: Protocol v6 (Fp^3 BLAKE3: IXSTARK6/IXAIUR2/IXAGGR2/F8) was retired in Ix 0.6.0; \
    re-prove with Pure Protocol v7 (Fp^5 + BLAKE2b-512, mla=4, lfp=8, F9 00 / F9 02) + CertiWHIR"

/-- Fail-closed gate rejecting retired Protocol `v6` envelopes (`IXSTARK6\0`, `IXAIUR2\0`,
`IXAGGR2\0`, `F8 00 00 06`). -/
def rejectRetiredV6Proof (label : String) (proof : ByteArray) : IO Unit := do
  if isRetiredV6Proof proof then
    throw (IO.userError (retiredV6ErrorMessage label))

/-- Whether `proof` begins with the canonical 4-byte transparent Pure Protocol `v7`
framing header `[0xF9, 0x00, 0x00, 0x06]` (`CertiFRI v7-128`, `IxVersion = [0, 6]`). -/
def isV7EnvelopeHeader (proof : ByteArray) : Bool :=
  proof.size ≥ 4 &&
    proof[0]! == 0xF9 &&
    proof[1]! == 0x00 &&
    proof[2]! == Ix.IxVersion.current.major &&
    proof[3]! == Ix.IxVersion.current.minor

/-- Whether `proof` begins with the canonical 4-byte hiding Pure Protocol `v7-zk`
framing header `[0xF9, 0x02, 0x00, 0x06]` (`CertiFRI v7-128-zk`, `IxVersion = [0, 6]`). -/
def isV7ZkEnvelopeHeader (proof : ByteArray) : Bool :=
  proof.size ≥ 4 &&
    proof[0]! == 0xF9 &&
    proof[1]! == 0x02 &&
    proof[2]! == Ix.IxVersion.current.major &&
    proof[3]! == Ix.IxVersion.current.minor

/-- Whether `proof` carries a Pure Protocol `v7` raw proof header (`IXV7VM0\0`, `IXV7LF0\0`,
`IXV7AG0\0`, or canonical 141-byte `F9 00 00 06` / `F9 02 00 06` envelope). -/
def rawProof (kind : ChildKind) (proof : ByteArray) : IO ByteArray := do
  rejectRetiredV6Proof "proof" proof
  if kind == .ixvm then
    if let some raw := FormalAiur.stripRawIxvmV7Magic? proof then
      return raw
  else
    let magic := "IXV7AG0\x00".toUTF8
    if proof.extract 0 magic.size == magic then
      return proof.extract magic.size proof.size
  if isV7EnvelopeHeader proof || isV7ZkEnvelopeHeader proof then
    unless proof.size ≥ Ix.Cert.V7.v7HeaderLen do
      throw (IO.userError s!"truncated Pure Protocol v7 envelope ({proof.size} < {Ix.Cert.V7.v7HeaderLen} bytes)")
    return proof
  throw (IO.userError "proof belongs to a different backend or recursion kind (expected Pure Protocol v7 F9 00 / F9 02 / IXV7VM0 / IXV7LF0 / IXV7AG0)")

/-- The coverage-checked manifest at `path` over `env`, pruned of empty
shards, with each remaining shard's constant count. -/
def manifestOf (env : Ixon.Env) (path : String)
    (inert? : Option (Std.HashSet Address) := none) :
    IO (Ix.Shard.IxesManifestView × Array Nat) := do
  let view ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile path))
  unless ← Ix.Shard.shardsCover env view.shards do throw (IO.userError "invalid manifest coverage")
  match inert? with
  | some inert => IO.ofExcept (view.pruneEmpty env inert)
  | none => IO.ofExcept (view.pruneEmpty env)

/-- The root statement a compressed proof of `claim` must expose: the public
claim of the backend's `MultiStark::ix_aggr` entrypoint, serialized as one
batch claim. -/
def statementBytes (ctx : Keys) (claim : Ix.Claim) : ByteArray :=
  MultiStark.serializeClaims #[outerClaim ctx .aggr claim]

/-- Public-claim word length of Pure Protocol `v7` `MultiStark::ix_aggr_v7`:
`1` (function channel) + `1` (entry index) + `16` (`allowed` 512-bit `B2M16` digest) +
`16` (`out_claim` 512-bit `B2M16` digest) = `34`. -/
def aggrV7ClaimLength : Nat := 34

private def extractAggrEmbeddedAllowedWordsWith (body : ByteArray)
    (capDigestBytes expectedClaimLen digestWords : Nat) : Option (Array Nat) := Id.run do
  let readU64 (pos : Nat) : Option (Nat × Nat) :=
    if pos + 8 ≤ body.size then
      let v := (List.range 8).foldr
        (fun i acc => acc * 256 + (body.get! (pos + i)).toNat) 0
      some (v, pos + 8)
    else none
  let some (shardCount, pos0) := readU64 0 | return none
  if shardCount == 0 || shardCount > body.size then return none
  let mut pos := pos0
  for _ in [0:shardCount] do
    let some (activeLen, p1) := readU64 pos | return none
    if activeLen > body.size || p1 + activeLen > body.size then return none
    pos := p1 + activeLen
    let some (capLen, p2) := readU64 pos | return none
    if capLen > body.size / capDigestBytes || p2 + capLen * capDigestBytes > body.size then
      return none
    pos := p2 + capLen * capDigestBytes
    let some (degLen, p3) := readU64 pos | return none
    if degLen > body.size || p3 + degLen > body.size then return none
    pos := p3 + degLen
    let some (claimCount, p4) := readU64 pos | return none
    if claimCount > body.size then return none
    pos := p4
    for _ in [0:claimCount] do
      let some (wLen, p5) := readU64 pos | return none
      if wLen > body.size / 8 || p5 + wLen * 8 > body.size then return none
      if wLen == expectedClaimLen then
        let some (w0, _) := readU64 p5 | return none
        if w0 == Aiur.functionChannel.n then
          let mut words : Array Nat := Array.mkEmpty digestWords
          for i in [0:digestWords] do
            let some (wi, _) := readU64 (p5 + (2 + i) * 8) | return none
            words := words.push wi
          return some words
      pos := p5 + wLen * 8
  return none

/-- Extract the packed Goldilocks words of the embedded `allowed` identity digest from an
aggregation `BatchPreamble`: checks Pure Protocol `v7` 34-word `MultiStark::ix_aggr_v7` claims
(`words[2..18]`, 16 words, 64-byte caps; stripping `Ix.Cert.V7.v7HeaderLen` on `F9 00`/`F9 02`
envelopes) first, with fallback to legacy 18-word claims (`words[2..10]`, 8 words, 32-byte caps).
Returns `none` on malformed/truncated preambles or if no matching function-channel claim is
present. Used for fail-closed cross-backend diagnostics (`IxVM-C` vs `--ixvm-a`). -/
def extractAggrEmbeddedAllowedWords (rawProof : ByteArray) : Option (Array Nat) :=
  let v7Body :=
    if (isV7EnvelopeHeader rawProof || isV7ZkEnvelopeHeader rawProof) &&
        rawProof.size ≥ Ix.Cert.V7.v7HeaderLen then
      rawProof.extract Ix.Cert.V7.v7HeaderLen rawProof.size
    else
      rawProof
  match extractAggrEmbeddedAllowedWordsWith v7Body 64 aggrV7ClaimLength 16 with
  | some ws => some ws
  | none => extractAggrEmbeddedAllowedWordsWith rawProof 32 18 8

/-- Verify an aggregation proof `raw` (without its `IXAGGR2` prefix) of the root statement over
the claim bytes `outClaimBytes` (`Ix.Claim.ser` of the root claim, or a `--dynamic-claim`'s
bytes). Before running the STARK verifier, checks for cross-backend mismatches between
default compiled `IxVM-C` and isolated `--ixvm-a` aggregate proofs. On the default
path (a loaded aggregation system) `Ix.Cli.BatchVerifier.check` decides: the Lean verifier on
the aggregation key, the root statement and the batch proof, cross-checked by the prover
library's verifier and by the pure-Lean production verifier
(`Ix.Cli.PureStarkVerifier.verifyAggrRawProof`), or the prover library's verifier alone; then
the Lean key check runs on the aggregation key. On the pure-Lean production path (`--aggr-vk`,
no system) `BatchVerifier.checkProduction` decides with `Ix.Cli.PureStarkVerifier.verifyAggrRawProof`
and the Lean verifier. -/
def verifyAggrRaw (ctx : VerifyContext) (label : String) (outClaimBytes raw : ByteArray) :
    IO Unit := do
  if ctx.compiledIxvm then
    let checkIxvmAMismatch (blob? : Option ByteArray) : IO Unit := do
      if let some ixvmAAllowed := blob? then
        if ixvmAAllowed != ctx.allowed then
          let ixvmAWords := (MultiStark.digestGs ixvmAAllowed).map (·.val.toNat)
          if extractAggrEmbeddedAllowedWords raw == some ixvmAWords then
            throw (IO.userError s!"{label}: aggregate proof commits to the IxVM-A \
              identity blob (pinned `ixvm-a` key), not the default compiled IxVM (IxVM-C) \
              identity blob; pass --backend ixvm-a to verify proofs against the isolated \
              Aiur-authored IxVM-A backend")
    checkIxvmAMismatch (← FormalKeys.pinnedIxvmAAllowedBlob?)
    checkIxvmAMismatch (← FormalKeys.pinnedIxvmAFixedAllowedBlob?)
    if ctx.fixedIxvmVk then
      if let some dynAllowed ← FormalKeys.pinnedCompiledAllowedBlob? then
        if dynAllowed != ctx.allowed then
          let dynWords := (MultiStark.digestGs dynAllowed).map (·.val.toNat)
          if extractAggrEmbeddedAllowedWords raw == some dynWords then
            throw (IO.userError s!"{label}: aggregate proof commits to dynamic IxVM-C \
              aggregation (`{FormalKeys.aggrV7Program}` key), not fixed IxVM-C aggregation \
              (`{FormalKeys.compiledAggrProgram}`); pass --aggr-mode dynamic to verify proofs against dynamic aggregation")
    else
      if let some fixedAllowed ← FormalKeys.pinnedCompiledFixedAllowedBlob? then
        if fixedAllowed != ctx.allowed then
          let fixedWords := (MultiStark.digestGs fixedAllowed).map (·.val.toNat)
          if extractAggrEmbeddedAllowedWords raw == some fixedWords then
            throw (IO.userError s!"{label}: aggregate proof commits to fixed IxVM-C \
              aggregation (`{FormalKeys.compiledAggrProgram}` key), not dynamic IxVM-C aggregation; \
              pass --aggr-mode fixed (or omit --aggr-mode dynamic) to verify proofs against \
              fixed IxVM-C aggregation")
  else
    let checkCompiledMismatch (blob? : Option ByteArray) : IO Unit := do
      if let some compAllowed := blob? then
        if compAllowed != ctx.allowed then
          let compWords := (MultiStark.digestGs compAllowed).map (·.val.toNat)
          if extractAggrEmbeddedAllowedWords raw == some compWords then
            throw (IO.userError s!"{label}: aggregate proof commits to the default compiled \
              IxVM (IxVM-C) identity blob (pinned `ixvm-c` key), not the IxVM-A \
              identity blob; omit --backend ixvm-a to verify compiled IxVM-C proofs")
    checkCompiledMismatch (← FormalKeys.pinnedCompiledAllowedBlob?)
    checkCompiledMismatch (← FormalKeys.pinnedCompiledFixedAllowedBlob?)
    if ctx.fixedIxvmVk then
      if let some dynAllowed ← FormalKeys.pinnedIxvmAAllowedBlob? then
        if dynAllowed != ctx.allowed then
          let dynWords := (MultiStark.digestGs dynAllowed).map (·.val.toNat)
          if extractAggrEmbeddedAllowedWords raw == some dynWords then
            throw (IO.userError s!"{label}: aggregate proof commits to dynamic IxVM-A \
              aggregation (`{FormalKeys.aggrV7Program}` key), not fixed IxVM-A aggregation \
              (`{FormalKeys.ixvmAFixedAggrProgram}`); pass --aggr-mode dynamic to verify proofs against dynamic aggregation")
    else
      if let some fixedAllowed ← FormalKeys.pinnedIxvmAFixedAllowedBlob? then
        if fixedAllowed != ctx.allowed then
          let fixedWords := (MultiStark.digestGs fixedAllowed).map (·.val.toNat)
          if extractAggrEmbeddedAllowedWords raw == some fixedWords then
            throw (IO.userError s!"{label}: aggregate proof commits to fixed IxVM-A \
              aggregation (`{FormalKeys.ixvmAFixedAggrProgram}` key), not dynamic IxVM-A aggregation; \
              pass --aggr-mode fixed (or omit --aggr-mode dynamic) to verify proofs against \
              fixed IxVM-A aggregation")
  let aggrProg :=
    if ctx.fixedIxvmVk then
      if ctx.compiledIxvm then FormalKeys.compiledAggrProgram else FormalKeys.ixvmAFixedAggrProgram
    else FormalKeys.aggrV7Program
  let claimsBytes := PureStarkVerifier.aggrClaimsBytes ctx.allowed ctx.aggr.index outClaimBytes
  if ctx.vcfg.qrom64 then
    throw (IO.userError s!"{label}: --{BatchVerifier.qrom64Flag} is not supported for recursive \
      aggregation proofs (inner hop trace log-degree caps are not certified in-circuit yet)")
  if isV7EnvelopeHeader raw then
    let pin ← FormalKeys.checkAggregationV7Vk ctx.aggr.key aggrProg
    BatchVerifier.checkFixedKeyOnly "the aggregation key" aggrV7ClaimLength
      ctx.aggr.key ctx.vcfg
    let hdr ← PureStarkVerifier.verifyProtocolV7Envelope ctx.aggr.key claimsBytes raw
      ctx.vcfg.hooks.pureV7Stark?
    let hdrVkHex := toString (Address.mk hdr.shrinkerVkDigest64.toBytes)
    unless hdrVkHex == pin.vkDigest64 do
      throw (IO.userError s!"{label}: Protocol v7 envelope vk_digest_64 {hdrVkHex} does not match pinned {pin.vkDigest64}")
    return ()
  if isV7ZkEnvelopeHeader raw then
    if ctx.vcfg.hooks.pureV7Stark?.isNone then
      throw (IO.userError s!"{label}: Pure Protocol v7-zk (F9 02) verifier backend is not wired in this build")
    let (zkVkBytes, trustedFromSystem) ←
      if ctx.aggr.key.size ≥ 2 && ctx.aggr.key[0]! == 9 && ctx.aggr.key[1]! == 0 then
        pure (ctx.aggr.key, false)
      else match ctx.aggrSystem? with
        | some sys => pure (← sys.zkKey, true)
        | none =>
          throw (IO.userError s!"{label}: Protocol v7-zk (F9 02) verification requires a layout-9 \
            --aggr-vk or a loaded Pure v7 aggregation system")
    let pin ← FormalKeys.checkAggregationV7ZkVk zkVkBytes aggrProg
      (trustedFromSystem := trustedFromSystem)
    BatchVerifier.checkFixedKeyOnly "the aggregation key" aggrV7ClaimLength
      zkVkBytes ctx.vcfg
    let hdr ← PureStarkVerifier.verifyProtocolV7ZkEnvelope zkVkBytes claimsBytes raw
      ctx.vcfg.hooks.pureV7Stark?
    let hdrVkHex := toString (Address.mk hdr.shrinkerVkDigest64.toBytes)
    unless hdrVkHex == pin.zkVkDigest64 do
      throw (IO.userError s!"{label}: Protocol v7-zk envelope vk_digest_64 {hdrVkHex} does not match pinned {pin.zkVkDigest64}")
    return ()
  -- Raw stripped `IXV7AG0\0` Pure Protocol `v7` `V7BatchProof` (NEVER fall through to retired `v6`).
  let _ ← FormalKeys.checkAggregationV7Vk ctx.aggr.key aggrProg
  let pub := Aggr.pubInput ctx.allowed outClaimBytes
  match ctx.aggrSystem? with
  | some system =>
    if ctx.vcfg.mode == .rust then
      let _ ← system.verify "MultiStark::ix_aggr_v7" (pub.map (·.val)) raw
      IO.println BatchVerifier.rustOnlyNotice
    else
      BatchVerifier.checkFixedKeyOnly "the aggregation key" aggrV7ClaimLength
        ctx.aggr.key ctx.vcfg
      PureStarkVerifier.verifyProtocolV7Raw ctx.aggr.key claimsBytes raw ctx.vcfg.hooks.pureV7Stark?
      let _ ← system.verify "MultiStark::ix_aggr_v7" (pub.map (·.val)) raw
  | none =>
    BatchVerifier.checkFixedKeyOnly "the aggregation key" aggrV7ClaimLength
      ctx.aggr.key ctx.vcfg
    PureStarkVerifier.verifyProtocolV7Raw ctx.aggr.key claimsBytes raw ctx.vcfg.hooks.pureV7Stark?

/-- Typed aggregate wrappers carry an environment or catalog root.
The raw dynamic-claim path has its own admission rules. -/
def checkAggrClaimKind : Ix.Claim → Except String Unit
  | .checkEnv .. | .catalog _ => .ok ()
  | _ => .error "aggregate must carry CheckEnv or Catalog"

/-- This guard checks only the outer claim kind. Environment binding and
catalog membership are checked separately. -/
theorem checkAggrClaimKind_iff (c : Ix.Claim) :
    checkAggrClaimKind c = .ok () ↔
      (∃ ctx root asm, c = .checkEnv ctx root asm) ∨ (∃ members, c = .catalog members) := by
  cases c <;> simp [checkAggrClaimKind]

/-- Verify an aggregation proof of `wrapper.claim` (`verifyAggrRaw` on the root statement
`VerifyContext.statementBytes`). -/
def verifyAggrWrapper (ctx : VerifyContext) (wrapper : Ixon.Proof) : IO Unit := do
  IO.ofExcept (checkAggrClaimKind wrapper.claim)
  let raw ← rawProof .aggr wrapper.proof
  verifyAggrRaw ctx s!"aggregation proof of claim {Address.blake3 (Ix.Claim.ser wrapper.claim)}"
    (Ix.Claim.ser wrapper.claim) raw

def verifyWrapper (ctx : Context) (kind : ChildKind) (wrapper : Ixon.Proof) : IO Unit := do
  if kind == .ixvm then
    if ctx.compiledIxvm then
      FormalAiur.checkCompiledProofRowCap ctx.ixvm.key wrapper ctx.rowCap?
    return ← FormalAiur.verifyWrapper ctx.ixvmSystem wrapper ctx.vcfg
  verifyAggrWrapper (VerifyContext.ofContext ctx) wrapper

def manifest (p : Cli.Parsed) (override : Option String := none) : IO (Ixon.Env × Ix.Shard.IxesManifestView × Array Nat) := do
  let some envPath := (p.flag? "ixe").map (·.as! String) | throw (IO.userError "aggregate requires --ixe")
  let some path := override.orElse (fun _ => (p.flag? "ixes").map (·.as! String)) | throw (IO.userError "aggregate requires --ixes")
  let env ← IO.ofExcept (Ixon.deEnvVerifiedForVerify (← IO.FS.readBinFile envPath))
  let env ← IO.ofExcept (IxVM.ClaimHarness.withDefaultRoleBindingVerify env)
  let (view, counts) ← manifestOf env path
  return (env, view, counts)

/-- The wrapper of a proof the controller returned: decoded from `bytes`
when the controller did not write it to the store (`--no-write`), read from
the store otherwise. Either copy is untrusted until `accept` or `acceptSlot`
checks it; the digest check only ties the bytes to the printed address. -/
def resultWrapper (address : Address) (bytes : ByteArray := .empty) : IO Ixon.Proof := do
  let bytes ← if bytes.size == 0 then StoreIO.toIO (Store.read address) else pure bytes
  let actual := Address.blake3 bytes
  unless actual == address do
    throw (IO.userError s!"proof bytes at {address} hash to {actual}")
  IO.ofExcept (Ixon.Proof.de bytes)

/-- The part of `accept` that depends only on the environment and a
manifest: the manifest as parsed, the root statement it folds to and the
audited count of constants it covers. -/
structure Expected where
  source : Ix.Shard.IxesManifestView
  root : Aggr.CheckEnvTrees
  count : Nat

def expected (p : Cli.Parsed) (env : Ixon.Env) (manifestPath : String) : IO Expected := do
  let inert := IxVM.ClaimHarness.inertUsers env
  let (view, _) ← manifestOf env manifestPath (some inert)
  let source ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile manifestPath))
  let above := ((p.flag? "structural-above").map (·.as! Nat)).getD defaultStructuralAbove
  let root ← IO.ofExcept (Reference.expectedFromManifest env view above (inert? := some inert))
  let claimable := IxVM.ClaimHarness.claimableConstsWithInert env inert
  let count ← IO.ofExcept (auditAggregateConstantsWith env root claimable)
  return { source, root, count }

/-- The acceptance check of `ix verify --aggregate`, applied to a root that
the untrusted controller produced: the root statement `manifestPath` folds to
is recomputed from the environment, every constant is audited, and the
proof must verify against exactly that claim under the certified artifacts.
`env`, when given, is `--ixe` as `manifest` decodes it. `early` is
`expected` of that environment computed from another manifest, typically
while the controller ran; it stands in for the recomputation only when that
manifest has the same shards and aggregation tree as `manifestPath`, which are
all the statement depends on. -/
def accept (p : Cli.Parsed) (ctx : Context) (manifestPath : String) (wrapper : Ixon.Proof)
    (env : Option Ixon.Env := none) (early : Option (Except IO.Error Expected) := none) :
    IO Nat := do
  let start ← IO.monoMsNow
  let reusable ← match early with
    | some (.ok e) => do
      let parsed ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile manifestPath))
      pure <| if parsed.shards == e.source.shards
          && parsed.aggregationTree == e.source.aggregationTree
        then some e else none
    | _ => pure none
  let e ← match reusable, env with
    | some e, _ => pure e
    | none, some env => expected p env manifestPath
    | none, none => do expected p (← manifest p manifestPath).1 manifestPath
  unless wrapper.claim == e.root.claim do
    throw (IO.userError "the controller's root does not prove the manifest's statement")
  verifyWrapper ctx .aggr wrapper
  let ms := (← IO.monoMsNow) - start
  IO.eprintln s!"[aiur aggregate] acceptance {ms / 1000}.{ms % 1000 / 100}s, statement \
    {if reusable.isSome then "computed while proving" else "recomputed"}"
  return e.count

/-- The acceptance check of `ix aggregate --subtree`/`--reprove-slot`, applied
to the proof the untrusted controller produced for plan slot `slot`: the
slot's statement is recomputed from the environment, and the proof must
verify against exactly that claim under the certified artifacts. A slot below
the root may keep assumptions, so its coverage is not audited. With
`assumeBinding` the slot's claims assume their role binding, as the
controller proves them under `--binding-proof`; only a full root discharges
that assumption, so the accepted claim then still carries it. -/
def acceptSlot (p : Cli.Parsed) (ctx : Context) (manifestPath : String) (slot : Nat)
    (assumeBinding : Bool) (wrapper : Ixon.Proof) : IO Unit := do
  let (env, view, _) ← manifest p manifestPath
  let above := ((p.flag? "structural-above").map (·.as! Nat)).getD defaultStructuralAbove
  let slots ← IO.ofExcept (Reference.expectedSlotsFromManifest env view above assumeBinding)
  let some statement := slots[slot]? | throw (IO.userError s!"the plan has no slot {slot}")
  unless wrapper.claim == statement.claim do
    throw (IO.userError s!"the controller's proof of slot {slot} does not prove its statement")
  verifyWrapper ctx .aggr wrapper

/-- `--binding-proof`: a proof of the `binding` claim of `env`'s role binding
(`ix prove-binding`), from a file or the store. It must state exactly that
claim and verify. With `persist` it is then written to the store, and its
address is what the controller takes; without (`--no-write`, `--plan-only`)
nothing is written, and the controller takes the serialized wrapper instead.
Returns the wrapper's address and bytes. With it the claims assume their
binding and the controller's root discharges that assumption once, before
any wrap, so the root states the claim `accept` expects. `--assume-binding`
alone would leave the root conditional, so it requires `--binding-proof`. -/
private def bindingProof (p : Cli.Parsed) (ctx : Context) (env : Ixon.Env) (persist : Bool) :
    IO (Option (Address × ByteArray)) := do
  let path? := (p.flag? "binding-proof").map (·.as! String)
  if path?.isNone && p.hasFlag "assume-binding" then
    throw (IO.userError "--assume-binding: the aggregate root discharges the binding, so pass the proof of its binding claim with --binding-proof (`ix prove binding`)")
  let some path := path? | return none
  let wrapper ← FormalAiur.readProofFileOrStore path
  let envCtx ← IO.ofExcept (Ix.ClaimContext.ofEnv env false)
  let expected := Ix.Claim.binding envCtx.spec envCtx.binding
  unless wrapper.claim == expected do
    throw (IO.userError s!"binding proof {path} states {wrapper.claim}, expected {expected}")
  if ctx.compiledIxvm then
    FormalAiur.checkCompiledProofRowCap ctx.ixvm.key wrapper ctx.rowCap?
  FormalAiur.verifyWrapper ctx.ixvmSystem wrapper ctx.vcfg
  let bytes := Ixon.Proof.ser wrapper
  unless persist do return some (Address.admissionHash bytes, bytes)
  let _ ← StoreIO.toIO (Store.write (Ix.Claim.ser wrapper.claim))
  let address ← StoreIO.toIO (Store.write bytes)
  return some (address, bytes)

/-- Minimum manifest shard count before multi-shard `ix prove --aggregate` on
IxVM-A automatically amortizes role-binding validation into one `Binding` proof
plus a root discharge join (shapes 13–14). Smaller IxVM-A partitions (`< 8`
shards, e.g. `Init` at 2–4 shards) avoid the extra root `ix_aggr` discharge step
unless `--binding-proof` is passed explicitly: IxVM-A validates each role group
lazily and keeps native reduction, so in-claim validation stays cheap there. -/
def autoBindingMinShards : Nat := 8

/-- The same threshold on the compiled IxVM-C route: every multi-shard
partition. A claim with an assumption tree that validates its binding in-claim
(validator 3) runs without native `Int`/`BitVec`/`String` reduction, and from
its first assumed `Nat`-operation role on without native `Nat` reduction either
(`ClaimVerify.validatorAllowsNativePrims`, `ClaimVerify.planInterleavedLoop`),
so its cost grows with the literals it reduces. A single-shard manifest has no
such claim. -/
def autoBindingMinShardsCompiled : Nat := 2

/-- Whether multi-shard `ix prove --aggregate`/`--lanes`/`--compress` should
automatically prove (or reuse) a single `Binding` proof so leaf shards assume
their role binding and the aggregate root discharges it once (shapes 13–14).
`compiledIxvm` selects the IxVM-C threshold (`autoBindingMinShardsCompiled`). -/
def shouldAutoAmortizeBinding (shardCount : Nat)
    (explicitBindingProof noAssumeBinding : Bool) (compiledIxvm : Bool := false) : Bool :=
  shardCount ≥ (if compiledIxvm then autoBindingMinShardsCompiled else autoBindingMinShards) &&
    !explicitBindingProof && !noAssumeBinding

private def lanesShardIndexDir : IO System.FilePath := do
  match ← IO.getEnv "AIUR_LANES_CACHE_DIR" with
  | some dir =>
    if !dir.isEmpty then ShardProofIndex.indexDir (some (System.FilePath.mk dir))
    else FormalAiur.shardIndex
  | none => FormalAiur.shardIndex

/-- Reuse a verified cached proof of `env`'s `Binding` claim from the shard-proof
index (unless `--fresh` or `--no-index`), or prove it once directly on
`ctx.ixvmSystem`, persist it to `~/.ix/store/`, and index it. Falls back to
`none` if `env`'s role binding lacks witness support (e.g. a synthetic table
without evidence theorems). -/
private def autoBindingProof (p : Cli.Parsed) (ctx : Context) (env : Ixon.Env)
    (options : HostOptions) (shardCount : Nat) : IO (Option (Address × ByteArray)) := do
  let some roleBinding := env.roleBinding | return none
  let envCtx ← match Ix.ClaimContext.ofEnv env false with
    | .ok c => pure c
    | .error _ => return none
  let claim := Ix.Claim.binding envCtx.spec envCtx.binding
  let claimBytes := Ix.Claim.ser claim
  let claimDigest := Address.blake3 claimBytes
  let vkDigest := Address.blake3 (claimBytes ++ ctx.ixvm.key)
  let useIndex := !(p.hasFlag "no-index")
  let fresh := p.hasFlag "fresh"
  if useIndex && !fresh then
    let idxDir ← lanesShardIndexDir
    for key in #[vkDigest, claimDigest] do
      if let some addr ← ShardProofIndex.readAddress idxDir key then
        try
          let wrapper ← FormalAiur.readProofAt addr
          unless wrapper.claim == claim do
            throw (IO.userError "cached claim mismatch")
          if ctx.compiledIxvm then
            FormalAiur.checkCompiledProofRowCap ctx.ixvm.key wrapper ctx.rowCap?
          FormalAiur.verifyWrapper ctx.ixvmSystem wrapper ctx.vcfg
          let bytes := Ixon.Proof.ser wrapper
          IO.eprintln s!"[aiur aggregate] binding proof {addr} reused from shard-proof index \
            ({shardCount} shards will assume binding; pass --no-assume-binding to disable)"
          return some (addr, bytes)
        catch e =>
          IO.eprintln s!"[aiur aggregate] ignored cached binding proof {addr}: {e}"
  let bindingEnv ← match IxVM.ClaimHarness.withRoleTable env roleBinding.bytes with
    | .ok e => pure e
    | .error e =>
      IO.eprintln s!"[aiur aggregate] skipping auto binding amortization (role table support: {e})"
      return none
  let witness ← match IxVM.ClaimHarness.buildClaimWitness bindingEnv claim {} with
    | .ok w => pure w
    | .error e =>
      IO.eprintln s!"[aiur aggregate] skipping auto binding amortization (binding witness: {e})"
      return none
  let request ← FormalAiur.bufferRequest witness.input witness.inputIOBuffer
  IO.eprintln s!"[aiur aggregate] proving binding claim once for {shardCount} shards \
    (discharged at root via shapes 13-14; pass --no-assume-binding to disable)"
  IO.FS.withTempDir fun dir => do
    let proofPath := dir / "binding.proof"
    let outcome ← ctx.ixvmSystem.prove request proofPath.toString options.job options.threads false
    let fit := (outcome.plan.map (·.fits)).getD false
    unless outcome.status == 0 && fit do
      throw (IO.userError s!"auto binding proof failed (status {outcome.status}, fits {fit})")
    let rawProof ← IO.FS.readBinFile proofPath
    let wrapper : Ixon.Proof := { claim, proof := rawProof }
    if ctx.compiledIxvm then
      FormalAiur.checkCompiledProofRowCap ctx.ixvm.key wrapper ctx.rowCap?
    FormalAiur.verifyWrapper ctx.ixvmSystem wrapper ctx.vcfg
    let bytes := Ixon.Proof.ser wrapper
    let _ ← StoreIO.toIO (Store.write claimBytes)
    let addr ← StoreIO.toIO (Store.write bytes)
    if useIndex then
      let idxDir ← lanesShardIndexDir
      ShardProofIndex.writeAddress idxDir vkDigest addr
      if !ctx.compiledIxvm then
        ShardProofIndex.writeAddress idxDir claimDigest addr
    Compression.releaseGpuMemory
    IO.eprintln s!"[aiur aggregate] binding proof {addr} verified and cached"
    return some (addr, bytes)

/-- No binding proof and none proved automatically: every claim validates the
role binding itself (validator 3). On IxVM-C a multi-shard partition then has
claims with an assumption tree, which run without native `Int`/`BitVec`/`String`
reduction and, from their first assumed `Nat`-operation role on, without native
`Nat` reduction (`ClaimVerify.validatorAllowsNativePrims`,
`ClaimVerify.planInterleavedLoop`): their cost grows with the literals
they reduce, and on real environments they exceed the record ceiling. Refuse
before any claim runs, naming `ix prove-binding`; with `--no-assume-binding`
the user asked for it, so only warn. IxVM-A validates role groups lazily with
native reduction and is unaffected. -/
private def noBindingProof (p : Cli.Parsed) (ctx : Context) (ixe : String) (shardCount : Nat) :
    IO (Option (Address × ByteArray)) := do
  if ctx.compiledIxvm && shardCount > 1 then
    if p.hasFlag "no-assume-binding" then
      IO.eprintln s!"[aiur aggregate] warning: --no-assume-binding on IxVM-C: each of the \
        {shardCount} claims validates the role binding itself, without native Nat reduction \
        once it assumes a Nat-operation role; such claims can exceed the record ceiling"
    else
      throw (IO.userError s!"IxVM-C: {shardCount} shards and no binding proof, so every claim \
        would validate the role binding itself, without native Nat reduction once it assumes a \
        Nat-operation role. Prove the binding once with `ix prove binding {ixe} --out \
        binding.proof` and pass `--binding-proof binding.proof`, or pass --no-assume-binding \
        to validate it in every claim anyway")
  return none

/-- `--lanes`/`--aggregate`: the aggregate controller legacy proves with,
and its fold: claims join directly and only the root is wrapped. The root it
returns is accepted only after `accept`, then printed and passed to
`onRoot`. -/
def runController (p : Cli.Parsed)
    (onRoot : Address → VerifyContext → IO Unit := fun _ _ => pure ()) :
    IO UInt32 := do
  for flag in #["subtree", "reprove-slot", "plan-only", "wrap-root"] do
    if p.hasFlag flag then throw (IO.userError s!"--{flag} applies to `ix aggregate`, not to proving")
  if p.hasFlag "no-assume-binding" && p.hasFlag "binding-proof" then
    throw (IO.userError "--no-assume-binding cannot be combined with --binding-proof")
  let some ixe := (p.positionalArg? "ixe").map (·.as! String)
      |>.orElse fun _ => (p.flag? "ixe").map (·.as! String)
    | throw (IO.userError "missing <ixe> environment path")
  let some ixes := (p.flag? "ixes").map (·.as! String) | throw (IO.userError "missing --ixes")
  let manifestView ← IO.ofExcept (Ix.Shard.parseIxesManifest (← IO.FS.readBinFile ixes))
  let (env, handle) ← Ix.Check.loadBoundIxe ixe
  let ctx ← context p (vcfg := { mode := .rust })
  let explicitBinding ← bindingProof p ctx env true
  let options ← hostOptions p
  -- One lane per GPU unless --lanes or --jobs says otherwise; on a host
  -- without GPUs, --jobs CPU lanes.
  let first := ((← IO.getEnv "MULTI_STARK_CUDA_DEVICE").bind String.toNat?).getD 0
  let gpus := (← resources).gpus - first
  let gpu := p.hasFlag "lanes" || (gpus > 0 && !p.hasFlag "jobs")
  let lanes ← match (p.flag? "lanes").map (·.as! Nat) with
    | some n => pure n
    | none => if gpu then pure gpus else jobCount p
  if lanes == 0 then throw (IO.userError "--lanes must be positive")
  let options := if gpu && options.device.isNone then { options with device := some first }
    else options
  -- --max-ram is the process-wide budget across all lanes; omitted, the
  -- controller uses MemTotal less the 20% host reservation.
  let maxRam := ((p.flag? "max-ram").map (·.as! Nat)).map (· * 1024^3) |>.getD 0
  let above := ((p.flag? "structural-above").map (·.as! Nat)).getD defaultStructuralAbove
  let early ← IO.asTask (prio := .dedicated) (expected p env ixes.toString)
  -- The runtime finalizes its task manager before reporting `main`'s error,
  -- and `early` may then wait on tasks that never start, so every failure
  -- below waits for `early` before raising its error.
  try
    let binding ← match explicitBinding with
      | some b => pure (some b)
      | none =>
        if shouldAutoAmortizeBinding manifestView.shards.size false
            (p.hasFlag "no-assume-binding") ctx.compiledIxvm then
          autoBindingProof p ctx env options manifestView.shards.size
        else
          noBindingProof p ctx ixe manifestView.shards.size
    IO.FS.withTempDir fun scratch => do
      let out := ((p.flag? "out-ixes").map (·.as! String)).getD (scratch / "proven.ixes").toString
      let storeDir := (← Store.customStoreDir?).map (·.toString)
      let config : FormalProver.LaneConfig := {
        manifest := ixes.toString, lanes, device := options.device, maxRamBytes := maxRam
        execJobs := ((p.flag? "exec-jobs").map (·.as! Nat)).getD 0
        structuralAbove := above, outManifest := some out, select := none
        bindingProof := binding.map (·.1.hash), options := options.job, storeDir
        useCache := !(p.hasFlag "no-cache"), useIndex := !(p.hasFlag "no-index")
        fresh := p.hasFlag "fresh"
        claimsOnly := false, assumeBinding := false }
      let result ← FormalProver.proveLanes ctx.ixvmSystem ctx.aggrSystem handle config
      let .root bytes _ := result
        | throw (IO.userError "the controller returned claims instead of a root")
      let address : Address := ⟨bytes⟩
      let root := toString address
      let count ← accept p ctx out (← resultWrapper address) env (some (← IO.wait early))
      IO.println s!"[aiur aggregate] Lean+Rust verified coverage of {count} constants, no undischarged assumptions"
      if let some flag := p.flag? "report" then
        IO.FS.writeFile (flag.as! String) (Json.mkObj [("schema", toJson "ix-formal-pipeline/1"),
          ("root", toJson root), ("jobs", toJson lanes), ("proved_leaves", toJson true),
          ("constants", toJson count),
          ("verified", toJson true)]).pretty
      let vctx : VerifyContext :=
        { VerifyContext.ofContext ctx with
          aggrSystem? := none, devKeysOuter := p.hasFlag "dev-keys" }
      IO.println root
      onRoot address vctx
      return 0
  catch e => do
    let _ ← IO.wait early
    throw e

/-- `ix aggregate`: fold the supplied claim proofs into the root, or with
`--subtree` into one subtree, on the aggregate controller, with the fold
`ix prove` uses (claims join directly, the root wrapped on request). A full
root is printed only after `accept`, a subtree or replayed slot only after
`acceptSlot`. Under `--no-write` the controller persists nothing and hands
back the proof's wrapper bytes, which are accepted in the same way. With
`--binding-proof` every claim assumes its binding; a full root discharges it,
while a subtree or replayed slot is accepted, and printed, still assuming
it. -/
def run (p : Cli.Parsed) : IO UInt32 := do
  let some ixe := (p.flag? "ixe").map (·.as! String) | throw (IO.userError "aggregate requires --ixe")
  let some ixes := (p.flag? "ixes").map (·.as! String) | throw (IO.userError "aggregate requires --ixes")
  let (env, handle) ← Ix.Check.loadBoundIxe ixe
  let ctx ← context p (vcfg := { mode := .rust })
  let readOnly := p.hasFlag "no-write" || p.hasFlag "plan-only"
  let binding ← bindingProof p ctx env !readOnly
  let options ← hostOptions p
  let lanes := max 1 (← jobCount p)
  let above := ((p.flag? "structural-above").map (·.as! Nat)).getD defaultStructuralAbove
  let subtree := (p.flag? "subtree").map (·.as! Nat)
  let reproveSlot := (p.flag? "reprove-slot").map (·.as! Nat)
  let proofs ← (p.variableArgsAs! String).mapM fun hex => do
    let some address := Address.fromString hex
      | throw (IO.userError s!"expected a 64-character hex address, got {hex}")
    pure address.hash
  let storeDir := (← Store.customStoreDir?).map (·.toString)
  let config : FormalProver.AggregateConfig := {
    manifest := ixes, proofs, lanes, device := options.device
    execAhead := ((p.flag? "exec-ahead").map (·.as! Nat)).getD 1
    structuralAbove := above, reproveSlot, subtree
    bindingProof := if readOnly then none else binding.map (·.1.hash)
    options := options.job, storeDir, planOnly := p.hasFlag "plan-only"
    useCache := !(p.hasFlag "no-cache"), writeOutputs := !(p.hasFlag "no-write")
    wrapRoot := p.hasFlag "wrap-root", assumeBinding := false }
  let bindingBytes := if readOnly then binding.map (·.2) else none
  let some (addressBytes, bytes) ← FormalProver.aggregate ctx.ixvmSystem ctx.aggrSystem handle
      config bindingBytes
    | return 0
  let result : Address := ⟨addressBytes⟩
  let address := toString result
  let wrapper ← resultWrapper result bytes
  match subtree.orElse (fun _ => reproveSlot) with
  | some slot =>
    acceptSlot p ctx ixes slot binding.isSome wrapper
    if binding.isSome then
      IO.eprintln s!"[aiur aggregate] slot {slot} still assumes its role binding: only a full \
        root discharges it, so {address} is not a discharged root"
  | none =>
    let count ← accept p ctx ixes wrapper env
    IO.println s!"[aiur aggregate] Lean+Rust verified coverage of {count} constants, no undischarged assumptions"
  IO.println address
  return 0

def runPipeline (p : Cli.Parsed)
    (onRoot : Address → VerifyContext → IO Unit := fun _ _ => pure ()) : IO UInt32 := do
  let hasIxe := p.hasPositionalArg "ixe" || p.hasFlag "ixe"
  unless hasIxe && p.hasFlag "ixes" do
    throw (IO.userError "--lanes/--aggregate/--compress requires <ixe> and --ixes")
  for flag in #["shard", "shards", "exec-only"] do
    if p.hasFlag flag then throw (IO.userError s!"--lanes/--aggregate cannot be combined with --{flag}")
  if p.hasFlag "lanes" && p.hasFlag "jobs" then
    throw (IO.userError "choose --lanes for GPU provers or --jobs for CPU provers")
  runController p onRoot

/-- Read an outer verifier input (`--outer-vk` or `--outer-meta`): a 64-hex content
address loads and authenticates from the store; otherwise reads a local file path. -/
private def readOuterInputBytes (input : String) : IO (ByteArray × Option Address) := do
  if let some addr := Address.fromString input then
    let bytes ← StoreIO.toIO (Store.read addr)
    let actual := Address.blake3 bytes
    if actual != addr then
      throw (IO.userError s!"store object {addr} hashes to {actual}")
    return (bytes, some addr)
  return (← IO.FS.readBinFile input, none)

private def goldilocksOrder : Nat := 18446744069414584321

private def u64LeBytes (n : Nat) : ByteArray :=
  ⟨(List.range 8).toArray.map fun i => UInt8.ofNat (n >>> (8 * i))⟩

private def digestWordsLe32 (d : ByteArray) : List Nat :=
  (List.range 8).map fun i =>
    (List.range 4).foldr (fun j acc => acc * 256 + (d.get! (4 * i + j)).toNat) 0

/-- Deterministic 2-hop wide statement chaining from Hop 0 (`innerVk`, `stmt`) through a
trusted wide Hop-1 `CompressWrap` pin (`hop1Vk`, `entryChan`, `entryFn`) into Hop 2's
effective `(hop1Vk, hop1ClaimsDigest)` pair (exact byte-for-byte mirror of Rust
`Hop1Pin::hop2_statement` and Lean `OuterCompact.chainHopStatementsChecked`). -/
def chainWideHop1Statement (hop1Vk : ByteArray) (entryChan entryFn : Nat)
    (innerVk stmt : ByteArray) : Except String (ByteArray × ByteArray) := do
  unless hop1Vk.size == 32 do
    throw s!"wide Hop-1 VK digest must be 32 bytes (got {hop1Vk.size})"
  unless innerVk.size == 32 do
    throw s!"inner VK digest must be 32 bytes (got {innerVk.size})"
  unless stmt.size == 32 do
    throw s!"inner statement digest must be 32 bytes (got {stmt.size})"
  unless entryChan < goldilocksOrder && entryFn < goldilocksOrder do
    throw s!"wide Hop-1 header words ({entryChan}, {entryFn}) reach Goldilocks modulus"
  let preimage := "ix/compress-wrap/v1\x00".toUTF8 ++ innerVk ++ stmt
  let stmtDigest := (AddressV05.blake3 preimage).hash
  let args := List.replicate 8 0 ++ digestWordsLe32 stmtDigest
  let words := [entryChan, entryFn] ++ args
  let claimBytes := words.foldl (fun acc w => acc ++ u64LeBytes w)
    (u64LeBytes 1 ++ u64LeBytes words.length)
  let hop1ClaimsDigest := (AddressV05.blake3 claimBytes).hash
  return (hop1Vk, hop1ClaimsDigest)

/-- Parse the derived wide Hop-1 pin line (`  Hop-1 Pin : <64-hex> chan=<u64> fn=<u64>`)
emitted by `AiurShrinkVerifyReport::banner` for 2-hop wide `--dev-keys` outer proofs.
Fails closed if the line is missing, duplicated, malformed, or carries non-canonical
Goldilocks words. -/
def parseWideHop1PinFromBanner (banner : String) : Except String (ByteArray × Nat × Nat) := do
  let pfx := "  Hop-1 Pin : "
  let matches_ := (banner.splitOn "\n").filter (·.startsWith pfx)
  match matches_ with
  | [line] =>
    let rest := (line.drop pfx.length).trimAscii.toString
    match rest.splitOn " " with
    | [vkHex, chanField, fnField] =>
      let some vkAddr := AddressV05.fromString vkHex
        | throw s!"malformed Hop-1 VK digest in outer verifier report: '{vkHex}'"
      unless chanField == "chan=1" && fnField.startsWith "fn=" do
        throw s!"malformed Hop-1 pin fields in outer verifier report: '{rest}'"
      let chanStr := (chanField.drop 5).toString
      let fnStr := (fnField.drop 3).toString
      let some entryChan := chanStr.toNat?
        | throw s!"malformed Hop-1 entry_call_channel '{chanStr}'"
      let some entryFn := fnStr.toNat?
        | throw s!"malformed Hop-1 entry_fn_index '{fnStr}'"
      unless entryChan < goldilocksOrder && entryFn < goldilocksOrder do
        throw s!"Hop-1 pin header words ({entryChan}, {entryFn}) reach Goldilocks modulus"
      return (vkAddr.hash, entryChan, entryFn)
    | _ =>
      throw s!"malformed Hop-1 Pin line in outer verifier report: '{line}'"
  | [] =>
    throw "missing Hop-1 Pin metadata in 2-hop wide outer verifier report"
  | _ =>
    throw "duplicate Hop-1 Pin metadata in 2-hop wide outer verifier report"

/-- Parse the derived wide outer entry line (`  Outer Ent : chan=1 fn=<u64>`)
emitted by `AiurShrinkVerifyReport::banner` for wide (`compiled-trace-v1` / `lean-wide-v1`)
development proofs only. The banner is diagnostic metadata from Rust, so this comparison
cannot authenticate an entry number. Release proofs use the entry in Lean's recursion spec. -/
def parseWideOuterEntryFromBanner (banner : String) : Except String Nat := do
  let pfx := "  Outer Ent : "
  let matches_ := (banner.splitOn "\n").filter (·.startsWith pfx)
  match matches_ with
  | [line] =>
    let rest := (line.drop pfx.length).trimAscii.toString
    match rest.splitOn " " with
    | [chanField, fnField] =>
      unless chanField == "chan=1" && fnField.startsWith "fn=" do
        throw s!"malformed Outer Ent fields in outer verifier report: '{rest}'"
      let fnStr := (fnField.drop 3).toString
      let some entryFn := fnStr.toNat?
        | throw s!"malformed Outer Ent entry_fn_index '{fnStr}'"
      unless entryFn < goldilocksOrder do
        throw s!"Outer Ent entry_fn_index {entryFn} reaches Goldilocks modulus"
      return entryFn
    | _ =>
      throw s!"malformed Outer Ent line in outer verifier report: '{line}'"
  | [] =>
    throw "missing Outer Ent metadata in wide outer verifier report"
  | _ =>
    throw "duplicate Outer Ent metadata in wide outer verifier report"

/-- Authenticate an outer verifier input (`--outer-vk` or `--outer-meta`) against its optional
`--<flag>-digest` CLI pin or self-authenticating 64-hex store address. Without `--dev-keys`, a
local file path without an explicit digest pin is refused. Returns the 32-byte pinned digest
(or empty `ByteArray` only when `devKeys = true` with an unpinned local file). -/
def checkOuterInputPin (proofLabel inputFlag digestFlag : String) (bytes : ByteArray)
    (storeAddr? : Option Address) (digestHex? : Option String) (devKeys : Bool) :
    Except String ByteArray := do
  match digestHex? with
  | some hex =>
    let some want := AddressV05.fromString hex
      | throw s!"--{digestFlag}: expected 64 lowercase hex digits, got '{hex}'"
    let got := AddressV05.blake3 bytes
    unless got == want do
      throw s!"--{inputFlag} bytes hash to {got}, not --{digestFlag} {want}"
    pure want.hash
  | none =>
    match storeAddr? with
    | some storeAddr => pure storeAddr.hash
    | none =>
      if devKeys then pure ByteArray.empty
      else
        throw s!"{proofLabel}: lean-tiling2-v1 verification without --dev-keys requires \
          --{digestFlag} <64-hex> (or a 64-hex store address for --{inputFlag})"

/-- Cross-check the Rust-returned `OuterInputs` against the envelope header and CLI-supplied
outer VK before passing them to `BatchVerifier.checkOuter`. Prevents an FFI/envelope mismatch
from flipping `zk`, substituting the pinned `--outer-vk` bytes on `lean-tiling2-v1`, or
omitting `fixed` bytes on wide lowerings to silently downgrade from full `outerKeyChecks` to
`outerKeyChecksPinnedVk`. -/
def validateOuterInputs (label : String) (lowering : StarkShrinker.AiurLowering)
    (envelopeIsZk : Option Bool) (pinnedOuterVk? : Option ByteArray)
    (outer : StarkShrinker.OuterInputs)
    (envelopeProfile? : Option String := none) : Except String Unit := do
  unless some outer.zk == envelopeIsZk do
    throw s!"{label}: outer verifier returned zk={outer.zk}, which disagrees with envelope \
      header mode ({repr envelopeIsZk})"
  let some expectedProfile := envelopeProfile?
    | throw s!"{label}: malformed envelope profile"
  unless outer.profile == expectedProfile do
    throw s!"{label}: outer verifier returned profile '{outer.profile}', which disagrees with \
        envelope header profile '{expectedProfile}'"
  if outer.proof.isEmpty then
    throw s!"{label}: outer verifier returned empty outer proof bytes"
  match lowering with
  | .leanTiling2V1 =>
    let some expectedOuterVk := pinnedOuterVk?
      | throw s!"{label}: missing --outer-vk bytes for lean-tiling2-v1 verification"
    unless outer.key == expectedOuterVk do
      throw s!"{label}: outer verifier returned a verifying key that disagrees with the \
        pinned --outer-vk bytes"
    unless outer.fixed.isEmpty do
      throw s!"{label}: lean-tiling2-v1 pinned-VK verification expected empty fixed-trace \
        bytes, got {outer.fixed.size} bytes"
  | .compiledTraceV1 | .leanWideV1 =>
    if outer.fixed.isEmpty then
      throw s!"{label}: wide outer verifier returned empty fixed-trace bytes (refusing to \
        downgrade from full fixed-trace key check)"

/-- Legacy Rust-FFI edge marshaling from a typed `OuterTiling2Meta.Tiling2OuterMeta`
to the JSON string currently expected by `rs_stark_shrinker_verify_aiur_tiling2_pinned_inputs`.
Used strictly at the untrusted outer Rust-FFI boundary until Rust speaks `IxON` `E9 12` natively;
never used as a source of truth in Lean. -/
private def tiling2MetaToFfiEdgeJson (m : Ix.Cert.MultiStark.OuterTiling2Meta.Tiling2OuterMeta) : String :=
  let encSpec (s : Ix.Cert.MultiStark.OuterTiling2Meta.ClaimSpec) : Json :=
    Json.mkObj [
      ("shard_width", toJson s.shardWidth),
      ("request_template", toJson s.requestTemplate)
    ]
  let encHop (hp : Ix.Cert.MultiStark.OuterTiling2Meta.HopPin) : Json :=
    Json.mkObj [
      ("vk_digest", toJson (Ix.Cert.MultiStark.OuterTiling2Meta.bytesToHex hp.vkDigest)),
      ("entry_call_channel", toJson hp.entryCallChannel),
      ("entry_fn_index", toJson hp.entryFnIndex),
      ("tiling2_claim_shape", match hp.tiling2Spec? with | none => Json.null | some s => encSpec s)
    ]
  (Json.mkObj [
    ("entrypoint", toJson m.entrypoint.toName),
    ("shard_width", toJson m.spec.shardWidth),
    ("request_template", toJson m.spec.requestTemplate),
    ("hop_pins", Json.arr (m.hopPins.map encHop))
  ]).compress

/-- Fail-closed dispatch hook for `F9 02 [0x00, 0x06]` (`CertiFRI v7-128-zk`) envelopes when
the Pure-Lean `v7-zk` backend (`vcfg.hooks.pureV7Stark?`) is not wired (e.g. default `vcfg := {}`
or legacy retired `IXSTARK6` paths). -/
def rejectUnwiredV7ZkEnvelope (label : String) (proof : ByteArray) : IO Unit := do
  unless isV7ZkEnvelopeHeader proof do return
  match Ix.Cert.V7.V7Header.decode proof with
  | .error err =>
    throw (IO.userError s!"{label}: recognized F9 02 [0x00, 0x06] (CertiFRI v7-128-zk) \
      envelope header, but 141-byte V7Header decoding failed ({repr err}); \
      note: IxMP.Prover.V7Zk is not yet wired into `ix verify` (R30 remains .zkInProgress)")
  | .ok hdr =>
    throw (IO.userError s!"{label}: recognized valid F9 02 [0x00, 0x06] (CertiFRI v7-128-zk, \
      ext={repr hdr.extDegree}, lb={hdr.params.logBlowup}, q={hdr.params.numQueries}) envelope, \
      but end-to-end `v7-128-zk` proof verification is not yet wired in root `ix` (root `Ix` does \
      not `require` `IxCC`/`IxMP`, and Rust `crates/aiur/src/trace/stark/zk.rs` is not replaced \
      yet; ledger row R30 remains .zkInProgress — refusing fail-closed)")

/-- Independently verify a raw Endpoint 1 `IXSTARK6\0` v3 shrunk STARK envelope against raw
claim bytes `outClaimBytes` (`Ix.Claim.ser` of a `CheckEnv`/`Catalog` claim, or raw
`--dynamic-claim` bytes) and `vctx?`, running both the Rust outer verifier and (in default
Lean mode) CertiFRI's strict Lean outer verifier, key checker, and claim binding check
(including 2-hop wide `--dev-keys` Hop-1 chaining and `1..=8`-hop `lean-tiling2-v1` chains).
Recognizes `F9 02 [0x00, 0x06]` (`CertiFRI v7-128-zk`) headers and fails closed cleanly. -/
def verifyShrunkRawProofWith (p : Cli.Parsed) (label : String)
    (proofBytes outClaimBytes : ByteArray) (statement : String)
    (vctx? : Option VerifyContext := none) : IO UInt32 := do
  rejectUnwiredV7ZkEnvelope s!"v7-128-zk proof {label}" proofBytes
  rejectRetiredV6Proof s!"shrunk STARK proof {label}" proofBytes
  match StarkShrinker.envelopeVersion proofBytes with
    | some 3 => pure ()
    | some 2 =>
      throw (IO.userError s!"shrunk STARK proof {label} is an IXSTARK6 v2 (Plonkish) envelope, \
        which is no longer supported; shrink the aggregate root again with `ix compress --mode stark` \
        or `--mode stark-zk`")
    | some 1 =>
      throw (IO.userError s!"shrunk STARK proof {label} is an IXSTARK6 v1 (standalone shrinker) \
        envelope, which is no longer supported; shrink the aggregate root again")
    | some v =>
      throw (IO.userError s!"unsupported IXSTARK6 envelope version {v} in shrunk STARK proof {label} (expected 3)")
    | none =>
      throw (IO.userError s!"truncated or malformed IXSTARK6 envelope header in shrunk STARK proof {label}")
  let some hopsByte := StarkShrinker.aiurEnvelopeHops proofBytes
    | throw (IO.userError s!"shrunk STARK proof {label}: truncated IXSTARK6 v3 header (missing hop count)")
  let hops := hopsByte.toNat
  if hops == 0 || hops > StarkShrinker.maxAiurHops then
    throw (IO.userError s!"shrunk STARK proof {label}: unsupported IXSTARK6 v3 hop count {hops} \
      (expected 1..={StarkShrinker.maxAiurHops})")
  let some lowering := StarkShrinker.aiurEnvelopeLowering proofBytes
    | throw (IO.userError s!"shrunk STARK proof {label}: unknown or truncated IXSTARK6 v3 lowering tag")
  FormalAiur.rejectVerifyEnvVars p
  let vctx ← match vctx? with
    | some c => pure c
    | none => verifyContext p
  let stmtBytes := vctx.statementBytesForRaw outClaimBytes
  let devKeys := p.hasFlag "dev-keys"
  let expectedInnerVk := (AddressV05.blake3 vctx.aggr.key).hash
  let expectedClaim := (AddressV05.blake3 stmtBytes).hash
  let (raw, tiling2Meta?, outerVkBytes?, usedBundledTiling2) ← match lowering with
    | .leanTiling2V1 => do
      let outerVkInput? := (p.flag? "outer-vk").map (·.as! String)
      let outerMetaInput? := (p.flag? "outer-meta").map (·.as! String)
      let (outerVkBytes, expectedOuterVkDigest, metaBytes, expectedOuterMetaDigest, usedBundled) ←
        match outerVkInput?, outerMetaInput? with
        | some outerVkInput, some outerMetaInput => do
          let (outerVkBytes, storeVkAddr?) ← readOuterInputBytes outerVkInput
          let (metaBytes, storeMetaAddr?) ← readOuterInputBytes outerMetaInput
          let expectedOuterVkDigest ← IO.ofExcept <|
            checkOuterInputPin s!"shrunk STARK proof {label}" "outer-vk" "outer-vk-digest"
              outerVkBytes storeVkAddr? ((p.flag? "outer-vk-digest").map (·.as! String)) devKeys
          let expectedOuterMetaDigest ← IO.ofExcept <|
            checkOuterInputPin s!"shrunk STARK proof {label}" "outer-meta" "outer-meta-digest"
              metaBytes storeMetaAddr? ((p.flag? "outer-meta-digest").map (·.as! String))
              (devKeys && expectedOuterVkDigest.isEmpty)
          pure (outerVkBytes, expectedOuterVkDigest, metaBytes, expectedOuterMetaDigest, false)
        | some _, none =>
          throw (IO.userError s!"shrunk STARK proof {label} uses lean-tiling2-v1 lowering ({hops}-hop); \
            pass --outer-meta <META.ixon|META.json> alongside --outer-vk <VK>")
        | none, some _ =>
          throw (IO.userError s!"shrunk STARK proof {label} uses lean-tiling2-v1 lowering ({hops}-hop); \
            pass --outer-vk <VK> alongside --outer-meta <META.ixon|META.json>")
        | none, none => do
          if p.hasFlag "outer-vk-digest" || p.hasFlag "outer-meta-digest" then
            throw (IO.userError "--outer-vk-digest / --outer-meta-digest require --outer-vk and --outer-meta")
          if devKeys then
            throw (IO.userError s!"shrunk STARK proof {label} uses lean-tiling2-v1 lowering ({hops}-hop) \
              with --dev-keys; pass --outer-vk <VK> and --outer-meta <META.ixon|META.json> explicitly")
          let some isZk := StarkShrinker.aiurEnvelopeIsZk proofBytes
            | throw (IO.userError s!"shrunk STARK proof {label}: unknown or truncated IXSTARK6 v3 mode tag")
          let some profile := StarkShrinker.aiurEnvelopeProfile proofBytes
            | throw (IO.userError s!"shrunk STARK proof {label}: unadmitted or truncated IXSTARK6 v3 outer FRI profile")
          let bundled ← IO.ofExcept (StarkShrinker.bundledTiling2Pin hops isZk profile)
          -- Release verify never honors `IX_TILING2_OUTER_DIR` (also rejected by `rejectVerifyEnvVars`).
          let outerDir := (← repoRoot) / "tools" / "ep1-tiling2"
          let outerVkBytes ← IO.FS.readBinFile (outerDir / bundled.vkFile)
          let metaBytes ← IO.FS.readBinFile (outerDir / bundled.metaFile)
          -- Verify both disk files against the Lean compiled-in digests before FFI.
          let expectedOuterVkDigest ← IO.ofExcept <|
            checkOuterInputPin s!"shrunk STARK proof {label}" "outer-vk" "outer-vk-digest"
              outerVkBytes none (some (toString bundled.vkDigest)) false
          let expectedOuterMetaDigest ← IO.ofExcept <|
            checkOuterInputPin s!"shrunk STARK proof {label}" "outer-meta" "outer-meta-digest"
              metaBytes none (some (toString bundled.metaDigest)) false
          pure (outerVkBytes, expectedOuterVkDigest, metaBytes, expectedOuterMetaDigest, true)
      -- Bundled release verification uses typed compile-time `OuterTiling2Meta.committedOuterMeta`
      -- directly (zero runtime JSON parse in Lean). Custom dev `--outer-meta` prefers canonical
      -- `IxON` `E9 12 00 06` `ArtifactPin`, falling back to strict fail-closed JSON.
      let (tiling2Meta, metaJson) ←
        if usedBundled then
          let typed := Ix.Cert.MultiStark.OuterTiling2Meta.committedOuterMeta
          pure (StarkShrinker.toOuterTiling2ClaimCheck typed, tiling2MetaToFfiEdgeJson typed)
        else
          let (parsed, typedOpt) ← IO.ofExcept (StarkShrinker.parseTiling2PinnedMetaBytes metaBytes)
          let ffiJson ← match typedOpt with
            | some typed => pure (tiling2MetaToFfiEdgeJson typed)
            | none =>
              match String.fromUTF8? metaBytes with
              | some s => pure s
              | none => throw (IO.userError s!"shrunk STARK proof {label}: --outer-meta is not valid UTF-8")
          pure (parsed, ffiJson)
      if tiling2Meta.hopPins.length + 1 != hops then
        throw (IO.userError s!"shrunk STARK proof {label}: envelope specifies {hops} hop(s), but \
          --outer-meta supplies {tiling2Meta.hopPins.length} hop_pins (expected {hops - 1})")
      unless devKeys do StarkShrinker.noteIgnoredDevVariables
      let raw ← StarkShrinker.verifyAiurTiling2PinnedInputsRaw outerVkBytes expectedOuterVkDigest
        metaJson expectedOuterMetaDigest proofBytes expectedInnerVk expectedClaim
        StarkShrinker.pinText devKeys
      pure (raw, some tiling2Meta, some outerVkBytes, usedBundled)
    | .compiledTraceV1 | .leanWideV1 => do
      for flag in #["outer-vk", "outer-vk-digest", "outer-meta", "outer-meta-digest"] do
        if p.hasFlag flag then
          throw (IO.userError s!"--{flag} applies only to lean-tiling2-v1 IXSTARK6 v3 envelopes")
      if hops > 2 then
        throw (IO.userError s!"shrunk STARK proof {label}: wide lowering supports at most 2 hops \
          (got {hops}); use lean-tiling2-v1 for 3..={StarkShrinker.maxAiurHops}-hop chains")
      let verifierPath ← verifierArtifactPath p
      let raw ← if devKeys then
          -- The hop count comes from the header; the verifier key it implies is
          -- re-derived from the local packages, with the same package and
          -- lowering resolution as `ix compress --dev-keys`.
          let twoHop := hops == 2
          let (outerPath, hop1Path, hop1Layout) ←
            StarkShrinker.resolveAiurArtifacts verifierPath twoHop
          let root? ← try some <$> repoRoot catch _ => pure none
          let (wideBin, wideCache) ← StarkShrinker.resolveWideExport root?
          StarkShrinker.verifyAiurInputsRaw outerPath ByteArray.empty hop1Path hop1Layout
            proofBytes expectedInnerVk expectedClaim wideBin wideCache
            StarkShrinker.pinText true
        else
          -- The pinned configuration over the pinned recursive verifier
          -- artifact; the key it derives must equal its `shrinker` pin.
          StarkShrinker.noteIgnoredDevVariables
          StarkShrinker.verifyAiurInputsRaw verifierPath (← StarkShrinker.pinnedVerifierDigest) "" ""
            proofBytes expectedInnerVk expectedClaim "" ""
            StarkShrinker.pinText false
      pure (raw, none, none, false)
  let some (banner, outer) := StarkShrinker.OuterInputs.parse raw
    | throw (IO.userError s!"shrunk STARK proof {label}: malformed outer verifier inputs")
  IO.ofExcept (validateOuterInputs s!"shrunk STARK proof {label}" lowering
    (StarkShrinker.aiurEnvelopeIsZk proofBytes) outerVkBytes? outer
    (StarkShrinker.aiurEnvelopeProfile proofBytes))
  IO.ofExcept (StarkShrinker.checkPayload proofBytes outer.proof)
  let (checkInnerVk, checkClaim) ←
    if hops == 2 && (lowering == .compiledTraceV1 || lowering == .leanWideV1) then do
      unless devKeys do
        throw (IO.userError s!"shrunk STARK proof {label}: 2-hop wide outer verification \
          requires --dev-keys")
      let (hop1Vk, hop1Chan, hop1Fn) ← IO.ofExcept (parseWideHop1PinFromBanner banner)
      IO.ofExcept (chainWideHop1Statement hop1Vk hop1Chan hop1Fn expectedInnerVk expectedClaim)
    else
      pure (expectedInnerVk, expectedClaim)
  let expectedWideEntry? ←
    if lowering == .compiledTraceV1 || lowering == .leanWideV1 then
      if devKeys then
        some <$> IO.ofExcept (parseWideOuterEntryFromBanner banner)
      else do
        let some derive := vctx.vcfg.hooks.deriveWideKey?
          | throw (IO.userError "the Lean wide key derivation is not provided")
        some <$> IO.ofExcept (StarkShrinker.pinnedWideEntry derive proofBytes outer.key)
    else
      pure none
  BatchVerifier.checkOuter s!"shrunk STARK proof {label}" outer.zk outer.profile outer.key
    outer.claims outer.proof outer.fixed checkInnerVk checkClaim tiling2Meta? expectedWideEntry?
    vctx.vcfg
  if !devKeys && !outer.zk && vctx.compiledIxvm && vctx.fixedIxvmVk && !vctx.uncertified then
    if lowering == .compiledTraceV1 && hops == 1 &&
        (outer.profile == "compact" || outer.profile == "balanced") then
      BatchVerifier.checkOuterEp1Claim s!"shrunk STARK proof {label}" false outer.profile
        outer.key outClaimBytes outer.proof vctx.vcfg
    else if usedBundledTiling2 && hops == 4 &&
        (outer.profile == "compact-lb5" || outer.profile == "balanced-lb5") then
      BatchVerifier.checkOuterEp1Claim s!"shrunk STARK proof {label}" true outer.profile
        outer.key outClaimBytes outer.proof vctx.vcfg
  if outer.zk then
    IO.eprintln BatchVerifier.zkInProgressNotice
  IO.println s!"ok: shrunk Fp^3 STARK proof {label} verifies claim {Address.blake3 outClaimBytes}"
  IO.println banner
  IO.println (BatchVerifier.outerNoticeFor vctx.vcfg.mode outer.zk devKeys)
  IO.println statement
  return 0

def verifyShrunkProofWith (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (statement : String) (vctx? : Option VerifyContext := none) : IO UInt32 := do
  match wrapper.claim with
  | .checkEnv .. | .catalog _ => pure ()
  | _ => throw (IO.userError s!"shrunk STARK proof {addr} must bundle a CheckEnv or Catalog claim")
  verifyShrunkRawProofWith p (toString addr) wrapper.proof (Ix.Claim.ser wrapper.claim)
    statement vctx?

def verifyShrunkProof (p : Cli.Parsed) (addr : Address) (wrapper : Ixon.Proof)
    (statement : String) (ctx? : Option Context := none) : IO UInt32 :=
  verifyShrunkProofWith p addr wrapper statement (ctx?.map VerifyContext.ofContext)

private def formatCoverageError : Aggr.CoverageError → String
  | .unparsedConst addr => s!"failed to decode environment constant {addr} within load depth"
  | .emptyCovered => "empty environment"
  | .manifestShardCountMismatch expected actual =>
    s!"manifest aggregation tree has {actual} leaf/leaves, expected {expected} shard(s)"
  | .manifestShardOutOfRange shard numShards =>
    s!"manifest aggregation tree references shard {shard} (only {numShards} shard(s))"
  | .manifestDuplicateShard shard =>
    s!"manifest aggregation tree references shard {shard} more than once"
  | .manifestMissingShard shard _ =>
    s!"manifest aggregation tree omits shard {shard}"
  | .manifestDuplicateBlock block s1 s2 =>
    s!"manifest lists block {block} in both shard {s1} and shard {s2}"
  | .manifestUncoveredConst addr block =>
    s!"manifest does not cover claimable constant {addr} (block {block})"
  | .manifestEmptyAfterPrune =>
    "manifest aggregation tree is empty after pruning shards with no claimable constants"

private def printCoverageSummary (s : Aggr.CoverageSummary) : IO Unit :=
  IO.eprintln s!"note: aggregate root covers {s.coveredCount} of {s.totalConsts} environment \
    constants ({s.excludedCount} excluded: {s.unsafeCount} unsafe, {s.partialCount} partial, \
    {s.outsideLogicBlockCount} outside-logic projections, {s.inertSorryAxCount} sorryAx, \
    {s.compilerTrustRoleCount} compiler-trust, {s.nativeEvalAxiomCount} native-eval, \
    {s.inertTransitiveCount} transitive inert; {s.userAxiomCount} user axiom(s) in covered)"

/-- Recompute the optional expected root claim (and table-admission env list)
from `--ixe` / `--ixes` / `--structural-above` for aggregate and L3 verification,
using the pure total `Aggr.coverage` / `Aggr.coverageWithInert` partitioner
(`Ix.Cert.Aggr.CoverageProof`). -/
def expectedClaimForVerify (p : Cli.Parsed) : IO (Option Ix.Claim × List Ixon.Env) := do
  match (p.flag? "ixe").map (·.as! String),
      (p.flag? "ixes").map (·.as! String) with
  | none, none => pure ((none : Option Ix.Claim), ([] : List Ixon.Env))
  | none, some _ => throw (IO.userError "--ixes requires --ixe")
  | some path, none => do
    let env ← IO.ofExcept (Ixon.deEnvVerifiedForVerify (← IO.FS.readBinFile path))
    let env ← IO.ofExcept (IxVM.ClaimHarness.withDefaultRoleBindingVerify env)
    let rep ← IO.ofExcept ((Aggr.coverage env none 0).mapError formatCoverageError)
    let envCtx ← IO.ofExcept (Ix.ClaimContext.ofEnv env false)
    printCoverageSummary rep.summary
    pure (some (.checkEnv envCtx rep.root none), [env])
  | some envPath, some ixesPath => do
    let env ← IO.ofExcept (Ixon.deEnvVerifiedForVerify (← IO.FS.readBinFile envPath))
    let env ← IO.ofExcept (IxVM.ClaimHarness.withDefaultRoleBindingVerify env)
    let inert := IxVM.ClaimHarness.inertUsers env
    let (view, _) ← manifestOf env ixesPath (some inert)
    let above := ((p.flag? "structural-above").map (·.as! Nat)).getD defaultStructuralAbove
    let rep ← IO.ofExcept
      ((Aggr.coverageWithInert env inert (some view) above).mapError formatCoverageError)
    let envCtx ← IO.ofExcept (Ix.ClaimContext.ofEnv env false)
    printCoverageSummary rep.summary
    pure (some (.checkEnv envCtx rep.root none), [env])

/-- Canonical fail-closed rejection message for standalone `CertiWHIR` (`F9 04` / `F9 05`)
envelopes presented as claim validity proofs in Ix 0.6.0. -/
def certiWhirUnboundErrorMessage (label : String) : String :=
  s!"{label}: CertiWHIR (F9 04 / F9 05) is a standalone PCS proximity envelope without \
    Hop-4 aggregation-v7 STARK-verifier AIR/GKR circuit binding in Ix 0.6.0 (planned for \
    0.7 Gauss) and is rejected fail-closed as a claim validity proof; verify a fully-bound \
    Pure Protocol v7 STARK proof (F9 00 / F9 02 / IXV7VM0 / IXV7LF0 / IXV7AG0), or use \
    `ix dev verify --diagnostic-pcs-only` / `ix-prover whir-check` for PCS-only diagnostics"

/-- Fail-closed gate rejecting standalone `CertiWHIR` (`F9 04` / `F9 05`) envelopes as
claim validity proofs in Ix 0.6.0. -/
def rejectUnboundCertiWhirProof (label : String) (proof : ByteArray) : IO Unit := do
  if StarkShrinker.isCertiWhir proof then
    throw (IO.userError (certiWhirUnboundErrorMessage label))

def verify (p : Cli.Parsed) (allowLegacy : Bool := false)
    (vcfg : BatchVerifier.Config := {}) (devMode : Bool := false) : IO UInt32 := do
  FormalAiur.rejectIxvmACompiledConflict p
  FormalAiur.rejectVerifyEnvVars p
  rejectFlags p #["shard", "record"]
  -- Fail closed rather than silently ignoring `--binding-proof`.
  if p.hasFlag "binding-proof" then
    throw (IO.userError "--binding-proof is not used when verifying an aggregation root: the \
      aggregation discharges the binding when it is proved (ix aggregate --binding-proof)")
  let compiledMode := FormalAiur.compiledIxvmSelected p
  if compiledMode && AiurCompression.selected p then
    throw (IO.userError "legacy Aiur pairing compression flags cannot be combined with the \
      default compiled IxVM (IxVM-C) backend; use `ix legacy verify --backend ixvm-a` \
      for legacy pairing proofs")
  -- the expected claim, and the environment whose records the kernel's admission of
  -- the claim's table reads
  let (expected, tableEnvs) ← expectedClaimForVerify p
  let rootOnly := p.hasFlag "root-only"
  if expected.isNone && rootOnly then
    IO.eprintln "note: --root-only supplied without --ixe; aggregate root is verified only against the proof itself \
      (pass --ixe FILE [--ixes MANIFEST] to bind the root to an environment and report covered/excluded constants)"
  let proofs := p.variableArgsAs! String
  if proofs.isEmpty then throw (IO.userError "expected an aggregate proof address")
  let vctxRef ← IO.mkRef (none : Option VerifyContext)
  let getVerifyCtx : IO VerifyContext := do
    match ← vctxRef.get with
    | some c => pure c
    | none =>
      let c ← verifyContext p vcfg
      vctxRef.set (some c)
      pure c
  let mut devSrsAccepted := false
  for hex in proofs do
    let some addr := Address.fromString hex | throw (IO.userError "invalid aggregate address")
    let wrapper ← Compression.readProof addr
    if isV7ZkEnvelopeHeader wrapper.proof && vcfg.hooks.pureV7Stark?.isNone then
      rejectUnwiredV7ZkEnvelope s!"aggregate proof {addr}" wrapper.proof
    rejectRetiredV6Proof s!"aggregate proof {addr}" wrapper.proof
    let isWhirV2 := Ix.Cert.Whir.isWhirV2EnvelopePrefix wrapper.proof
    let diagPcsOnly := devMode && p.hasFlag "diagnostic-pcs-only"
    if StarkShrinker.isCertiWhir wrapper.proof && !isWhirV2 && !diagPcsOnly then
      rejectUnboundCertiWhirProof s!"aggregate proof {addr}" wrapper.proof
    if isRetiredL3Bn254Proof wrapper.proof then
      throw (IO.userError s!"proof {addr} uses retired BN254 L3 wire format (IXL3BN1), \
        which was removed in Ix 0.6.0; re-compress with `ix compress` (Pure Protocol v7 + CertiWHIR)")
    unless expected.all (· == wrapper.claim) do throw (IO.userError "aggregate does not match the requested environment/manifest")
    let isRetiredKzg :=
      wrapper.proof.extract 0 5 == "IXCMP".toUTF8 || wrapper.proof.extract 0 4 == "IXBN".toUTF8
    if compiledMode && (isL3Proof wrapper.proof || (Compression.isCompressed wrapper.proof && !isRetiredKzg)) then
      throw (IO.userError s!"default compiled IxVM (IxVM-C) aggregate verification does not \
        support legacy pairing compressed proof {addr}; use `ix legacy verify --backend ixvm-a` \
        for legacy pairing proofs")
    let isWhir := StarkShrinker.isCertiWhir wrapper.proof
    let isShrunk := StarkShrinker.isShrunk wrapper.proof
    let devKeysOuter := p.hasFlag "dev-keys" && (isShrunk || isWhir)
    let devSrs := p.hasFlag "dev-srs" && (Compression.isCompressed wrapper.proof || isL3Proof wrapper.proof)
    let packed := isShrunk || isWhir || Compression.isCompressed wrapper.proof
      || isL3Proof wrapper.proof
    let isZk :=
      if isWhir then StarkShrinker.isCertiWhirZk wrapper.proof
      else if isV7ZkEnvelopeHeader wrapper.proof then true
      else (StarkShrinker.aiurEnvelopeIsZk wrapper.proof).getD false
    let prelimRoute : ClaimPolicy.Route :=
      if compiledMode then
        if isShrunk || isWhir then
          .compiledCompressed (zk := isZk) (devKeysOuter := devKeysOuter)
        else
          .compiledAggregated
      else
        if packed then .compressed (devKeysOuter := devKeysOuter) (devSrs := devSrs) else .aggregate
    -- Enforce ClaimPolicy before loading any STARK artifact or verifying key.
    let prelimStatement ← ClaimPolicy.admit p wrapper.claim (envs := pure tableEnvs)
      (route := prelimRoute) (vcfg := vcfg)
    if isL3Proof wrapper.proof then
      throw (IO.userError s!"L3 compressed proof {addr} is a legacy pairing proof; verify via \
        `ix legacy verify --backend ixvm-a --l3-verifier <bundle> --l3-verifier-digest <pin>`")
    if AiurCompression.selected p && !AiurCompression.isCompressed wrapper.proof then
      throw (IO.userError "expected an Aiur compression envelope for the supplied verifier")
    if !isRetiredKzg && expected.isNone && !rootOnly then
      throw (IO.userError s!"refused: aggregate proof {addr} has no --ixe environment binding \
        (an aggregate root alone names no verified constant set); pass --ixe FILE [--ixes MANIFEST] \
        to bind the root to a local environment, or pass --root-only to verify only the root hash")
    if isWhirV2 then
      IO.ofExcept (checkAggrClaimKind wrapper.claim)
      let vctx ← getVerifyCtx
      let statement ← if compiledMode || vctx.fixedIxvmVk then
          ClaimPolicy.admit p wrapper.claim (envs := pure tableEnvs)
            (route := vctx.route true (zk := isZk) (devKeysOuter := devKeysOuter)) (vcfg := vcfg)
        else pure prelimStatement
      let aggrProg :=
        if vctx.fixedIxvmVk then
          if vctx.compiledIxvm then FormalKeys.compiledAggrProgram else FormalKeys.ixvmAFixedAggrProgram
        else FormalKeys.aggrV7Program
      let claimsBytes :=
        PureStarkVerifier.aggrClaimsBytes vctx.allowed vctx.aggr.index (Ix.Claim.ser wrapper.claim)
      let hdr ← WhirD2.verifyBoundWhirV2WithKey vctx.aggr.key aggrProg claimsBytes
        wrapper.proof vctx.vcfg.hooks.pureV7Stark?
      IO.println (WhirD2.formatVerifiedBanner (toString addr) hdr wrapper.proof.size
        (Address.blake3 (Ix.Claim.ser wrapper.claim)))
      IO.println statement
    else if isWhir then
      let diagPcsOnly := devMode && p.hasFlag "diagnostic-pcs-only"
      unless diagPcsOnly do
        rejectUnboundCertiWhirProof s!"aggregate proof {addr}" wrapper.proof
      let vctx ← getVerifyCtx
      let statement ← if compiledMode || vctx.fixedIxvmVk then
          ClaimPolicy.admit p wrapper.claim (envs := pure tableEnvs)
            (route := vctx.route true (zk := isZk) (devKeysOuter := devKeysOuter)) (vcfg := vcfg)
        else pure prelimStatement
      let aggrProg :=
        if vctx.fixedIxvmVk then
          if vctx.compiledIxvm then FormalKeys.compiledAggrProgram else FormalKeys.ixvmAFixedAggrProgram
        else FormalKeys.aggrV7Program
      let _ ← FormalKeys.checkAggregationV7Vk vctx.aggr.key aggrProg
      let expectedInnerVkDigest64 := (Address.b2m16 vctx.aggr.key).hash
      let claimsBytes :=
        PureStarkVerifier.aggrClaimsBytes vctx.allowed vctx.aggr.index (Ix.Claim.ser wrapper.claim)
      let hdr ← PureStarkVerifier.verifyCertiWhirPcsDiagnostic expectedInnerVkDigest64 claimsBytes
        wrapper.proof vctx.vcfg.hooks.pureV7Stark?
      let modeLabel := if hdr.zk then "v7-whir-128-zk (F9 05, ZOOK MSB ZK)" else "v7-whir-128 (F9 04, transparent)"
      IO.println s!"[DIAGNOSTIC PCS-ONLY — NOT A CLAIM PROOF] CertiWHIR {modeLabel} proof {addr} ({wrapper.proof.size} B, preset {hdr.preset.name}) passed standalone PCS proximity check for header claim {Address.blake3 (Ix.Claim.ser wrapper.claim)} (no Hop-4 aggregation-v7 STARK-verifier circuit verified; planned for 0.7 Gauss)"
      IO.println statement
      devSrsAccepted := true
    else if isShrunk then
      let vctx ← getVerifyCtx
      let statement ← if compiledMode || vctx.fixedIxvmVk then
          ClaimPolicy.admit p wrapper.claim (envs := pure tableEnvs)
            (route := vctx.route true (zk := isZk) (devKeysOuter := devKeysOuter)) (vcfg := vcfg)
        else pure prelimStatement
      let rc ← verifyShrunkProofWith p addr wrapper statement (some vctx)
      if rc != 0 then return rc
    else if Compression.isCompressed wrapper.proof then
      let .checkEnv .. := wrapper.claim
        | throw (IO.userError s!"aggregate proof {addr} does not bundle a CheckEnv claim")
      if AiurCompression.isCompressed wrapper.proof then
        unless allowLegacy do
          throw (IO.userError "refusing legacy pairing proof: verify via `ix legacy verify`")
        let opts ← AiurCompression.options p
        let vctx ← getVerifyCtx
        let statement ← if vctx.fixedIxvmVk then
            ClaimPolicy.admit p wrapper.claim (envs := pure tableEnvs)
              (route := .compressed (devKeysOuter := devKeysOuter) (devSrs := devSrs)
                (fixedIxvmVk := true)) (vcfg := vcfg)
          else pure prelimStatement
        AiurCompression.verifyProof opts addr wrapper vctx.aggr.key (vctx.statementBytes wrapper.claim) (p.hasFlag "dev-srs") statement
        IO.println BatchVerifier.legacyRustOnlyNotice
        if devSrs then devSrsAccepted := true
      else
        Compression.refuse addr wrapper.proof
    else
      FormalAiur.checkDevKeysIxvmGuard p
      let vctx ← getVerifyCtx
      let statement ← if compiledMode || vctx.fixedIxvmVk then
          ClaimPolicy.admit p wrapper.claim (envs := pure tableEnvs)
            (route := vctx.route false) (vcfg := vcfg)
        else pure prelimStatement
      verifyAggrWrapper vctx wrapper
      IO.println s!"ok: aggregate {addr} verifies claim {Address.blake3 (Ix.Claim.ser wrapper.claim)}"
      IO.println statement
  return if devSrsAccepted then Ix.Cli.Options.exitPartial else 0

/-- Verify a transparent Protocol `v7` (`F9 00`) `MultiStark::ix_aggr_v7` envelope purely
in Lean against the committed `program` (`aggregation-v7` / `aggregation-v7-a` /
`aggregation-v7-c`) pin in `tools/formal-aiur.keys`. -/
def verifyAggrV7Envelope (vkBytes allowed outClaimBytes envelope : ByteArray)
    (backend? : Option PureStarkVerifier.V7Backend := none)
    (program : String := FormalKeys.aggrV7Program) : IO Ix.Cert.V7.V7Header := do
  rejectRetiredV6Proof s!"Protocol v7 {program} envelope" envelope
  let pin ← FormalKeys.checkAggregationV7Vk vkBytes program
  let claimsBytes := PureStarkVerifier.aggrClaimsBytes allowed pin.entry outClaimBytes
  let hdr ← PureStarkVerifier.verifyProtocolV7Envelope vkBytes claimsBytes envelope backend?
  let hdrVkHex := toString (Address.mk hdr.shrinkerVkDigest64.toBytes)
  unless hdrVkHex == pin.vkDigest64 do
    throw (IO.userError s!"Protocol v7 envelope vk_digest_64 {hdrVkHex} does not match pinned {pin.vkDigest64}")
  return hdr

/-- Verify a hiding Protocol `v7-zk` (`F9 02`) `MultiStark::ix_aggr_v7` envelope purely
in Lean against the committed `<program>` pin in `tools/formal-aiur.keys` (`#1068` P0-1):
pins `zkVkBytes` directly via `FormalKeys.checkAggregationV7ZkVk` (refusing untrusted arbitrary
VKs) AND binds the 141-byte `F9 02` header (`vkDigest64`, `claimDigest64`, and `FRI` params)
strictly to `(zkVkBytes, claimsBytes)` inside `PureStarkVerifier.verifyProtocolV7ZkEnvelope`. -/
def verifyAggrV7ZkEnvelope (zkVkBytes allowed outClaimBytes envelope : ByteArray)
    (backend? : Option PureStarkVerifier.V7Backend := none)
    (program : String := FormalKeys.aggrV7Program)
    (trustedFromSystem : Bool := false) : IO Ix.Cert.V7.V7Header := do
  rejectRetiredV6Proof s!"Protocol v7-zk {program} envelope" envelope
  let pin ← FormalKeys.checkAggregationV7ZkVk zkVkBytes program
    (trustedFromSystem := trustedFromSystem)
  let claimsBytes := PureStarkVerifier.aggrClaimsBytes allowed pin.entry outClaimBytes
  let hdr ← PureStarkVerifier.verifyProtocolV7ZkEnvelope zkVkBytes claimsBytes envelope backend?
  let hdrVkHex := toString (Address.mk hdr.shrinkerVkDigest64.toBytes)
  unless hdrVkHex == pin.zkVkDigest64 do
    throw (IO.userError s!"Protocol v7-zk envelope vk_digest_64 {hdrVkHex} does not match pinned {pin.zkVkDigest64}")
  return hdr

/-- Standalone `CertiWHIR` (`F9 04 00 06` transparent or `F9 05 00 06` ZOOK MSB ZK) envelope
check: **FAILS CLOSED unconditionally when `diagnosticPcsOnly = false` (the default)** because
`F9 04` / `F9 05` is a standalone PCS proximity proof without Hop-4 `aggregation-v7` STARK-verifier
AIR/GKR circuit binding in Ix 0.6.0 (planned for 0.7 Gauss). When `diagnosticPcsOnly = true`
(`ix dev verify --diagnostic-pcs-only` only), runs the pure-Lean PCS proximity diagnostic and
returns `exitPartial` (`4`), NEVER claiming claim validity. -/
def verifyCertiWhirRawProofWith (label : String) (proofBytes outClaimBytes : ByteArray)
    (statement : String) (vctx : VerifyContext)
    (diagnosticPcsOnly : Bool := false) : IO UInt32 := do
  rejectRetiredV6Proof s!"CertiWHIR proof {label}" proofBytes
  unless diagnosticPcsOnly do
    throw (IO.userError (certiWhirUnboundErrorMessage s!"CertiWHIR proof {label}"))
  let aggrProg :=
    if vctx.fixedIxvmVk then
      if vctx.compiledIxvm then FormalKeys.compiledAggrProgram else FormalKeys.ixvmAFixedAggrProgram
    else FormalKeys.aggrV7Program
  let _ ← FormalKeys.checkAggregationV7Vk vctx.aggr.key aggrProg
  let expectedInnerVkDigest64 := (Address.b2m16 vctx.aggr.key).hash
  let claimsBytes := PureStarkVerifier.aggrClaimsBytes vctx.allowed vctx.aggr.index outClaimBytes
  let hdr ← PureStarkVerifier.verifyCertiWhirPcsDiagnostic expectedInnerVkDigest64 claimsBytes
    proofBytes vctx.vcfg.hooks.pureV7Stark?
  let modeLabel := if hdr.zk then "v7-whir-128-zk (F9 05, ZOOK MSB ZK)" else "v7-whir-128 (F9 04, transparent)"
  IO.println s!"[DIAGNOSTIC PCS-ONLY — NOT A CLAIM PROOF] CertiWHIR {modeLabel} proof {label} ({proofBytes.size} B, preset {hdr.preset.name}) passed standalone PCS proximity check for header claim {Address.blake3 outClaimBytes} (no Hop-4 aggregation-v7 STARK-verifier circuit verified; planned for 0.7 Gauss)"
  IO.println statement
  return Ix.Cli.Options.exitPartial

/-- Verify a wrapped `Ixon.Proof` carrying a `CertiWHIR` (`F9 04` / `F9 05`) envelope:
**FAILS CLOSED by default (`diagnosticPcsOnly = false`)** in Ix 0.6.0. -/
def verifyCertiWhirProofWith (addr : Address) (wrapper : Ixon.Proof) (statement : String)
    (vctx : VerifyContext) (diagnosticPcsOnly : Bool := false) : IO UInt32 := do
  match wrapper.claim with
  | .checkEnv .. | .catalog _ => pure ()
  | _ => throw (IO.userError s!"CertiWHIR proof {addr} does not bundle a CheckEnv or Catalog claim")
  verifyCertiWhirRawProofWith (toString addr) wrapper.proof (Ix.Claim.ser wrapper.claim) statement
    vctx (diagnosticPcsOnly := diagnosticPcsOnly)

end Ix.Cli.FormalAggregate
end
