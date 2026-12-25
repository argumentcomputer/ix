import Ix.Cli.FormalAggregate
import Ix.Cli.IxProdBundle
import Ix.Cli.PureStarkVerifierKernel

/-! `formal-aiur-tests pins [ROOT]`: acceptance against the pinned verifying
keys and entry indices (`tools/formal-aiur.keys`), and, given the aggregate
root proof `ROOT` (an `IXAGGR2` proof file or store address; a direct IxVM
proof is refused), the identity blob.

- Keys other than the pinned ones are rejected before any proof is checked,
  and so are the pinned keys under entry indices other than the pinned ones
  (an artifact whose function table names another function of the pinned
  circuits).
- The root verifies under the identity blob built from the pins.
- It fails under every forged blob: either key digest or entry index
  changed. -/

namespace FormalPins
open Ix.Cli Ix.Cli.FormalAiur

/-- Run acceptance checks for both isolated IxVM-A (`ixvm-a`) and, when committed
in `tools/formal-aiur.keys`, the default compiled IxVM-C (`ixvm-c`) backend.
Returns `(aggrSystem, allowedA, allowedC?)`. -/
def checkAcceptanceBoth : IO (Ix.FormalProver.System × ByteArray × Option ByteArray) := do
  let registry ← Ix.FormalProver.Registry.new
  -- Check isolated IxVM-A (`ixvm-a`) + aggregation pins explicitly (`forceIxvmA := true`).
  let targets : Array Ix.FormalProver.Target := #[.ixvm, .aggregation]
  let resolvedA ← targetPathsWithPin default targets (forceIxvmA := true)
  let #[ixvmASelected, aggrSelected] ← (targets.zip resolvedA).mapM fun (target, path, _) => do
      let s ← Selected.load registry path
      checkExecutor target s
      return s
    | throw (IO.userError "expected the IxVM-A and aggregation programs")
  let ixvmASystem ← ixvmASelected.system
  let aggrSystem ← aggrSelected.system
  let ixvmA ← FormalAggregate.identity ixvmASystem false
  let aggr ← FormalAggregate.identity aggrSystem true
  let allowedA ← FormalKeys.pinnedAllowedIxvmA ixvmA.key ixvmA.index aggr.key aggr.index
  FormalAiur.checkPinnedIxvmSystem ixvmASystem
  IO.println s!"pinned IxVM-A keys accepted: ixvm-a {FormalKeys.keyDigest ixvmA.key} entry {ixvmA.index}, \
    aggregation {FormalKeys.keyDigest aggr.key} entry {aggr.index}"
  for (label, ixvmKey, aggrKey) in
      [("the aggregation key as IxVM-A's", aggr.key, aggr.key),
       ("the IxVM-A key as aggregation's", ixvmA.key, ixvmA.key)] do
    match ← (FormalKeys.pinnedAllowedIxvmA ixvmKey ixvmA.index aggrKey aggr.index).toBaseIO with
    | .ok _ => throw (IO.userError s!"{label} was accepted")
    | .error e => IO.println s!"rejected {label}: {e}"
  for (label, ixvmIndex, aggrIndex) in
      [("another IxVM-A entry index", ixvmA.index + 1, aggr.index),
       ("another aggregation entry index", ixvmA.index, aggr.index + 1)] do
    match ← (FormalKeys.pinnedAllowedIxvmA ixvmA.key ixvmIndex aggr.key aggrIndex).toBaseIO with
    | .ok _ => throw (IO.userError s!"{label} was accepted")
    | .error e => IO.println s!"rejected {label}: {e}"
  -- Direct & binding-proof IxVM-A identity pin checks (key, entry index, call namespace)
  FormalAiur.checkPinnedIxvmIdentity ixvmA.key ixvmA.index Aiur.functionChannel.n
  for (label, key, idx, chan) in
      [("direct IxVM-A with another entry index", ixvmA.key, ixvmA.index + 1, Aiur.functionChannel.n),
       ("direct IxVM-A with wrong verifying key", aggr.key, ixvmA.index, Aiur.functionChannel.n),
       ("direct IxVM-A with wrong call namespace", ixvmA.key, ixvmA.index, Aiur.functionChannel.n + 1)] do
    match ← (FormalAiur.checkPinnedIxvmIdentity key idx chan).toBaseIO with
    | .ok _ => throw (IO.userError s!"{label} was accepted")
    | .error e => IO.println s!"rejected {label}: {e}"
  -- When `aggregation-a` is committed in `tools/formal-aiur.keys`, verify fail-closed
  -- fixed IxVM-A key/entry/baked-digest checks (and live positive acceptance when cached).
  if let some aggrAPin ← FormalKeys.pinned? FormalKeys.ixvmAFixedAggrProgram then
    let ixvmADigest := (AddressV05.blake3 ixvmA.key).hash
    let wrongDigest := ixvmADigest.set! 0 (ixvmADigest.get! 0 ^^^ 1)
    for (label, checkIo) in
        [("aggregation-a with dynamic aggregation key",
          FormalKeys.pinnedAllowedFixedIxvm ixvmA.key ixvmA.index aggr.key aggr.index (some ixvmADigest)),
         ("aggregation-a without baked FixedIxvmKey",
          FormalKeys.pinnedAllowedFixedIxvm ixvmA.key ixvmA.index aggr.key aggr.index none),
         ("aggregation-a with mismatched baked FixedIxvmKey",
          FormalKeys.pinnedAllowedFixedIxvm ixvmA.key ixvmA.index aggr.key aggr.index (some wrongDigest)),
         ("aggregation-a pure-VK with dynamic aggregation key",
          FormalKeys.pinnedAllowedForCommittedFixedIxvmAAggrVk aggr.key aggr.index)] do
      match ← checkIo.toBaseIO with
      | .ok _ => throw (IO.userError s!"{label} was accepted")
      | .error e => IO.println s!"rejected {label}: {e}"
    let cachedPath := (← artifactCacheDir) /
      s!"stark-export-fixed-ixvm-{aggrAPin.identity}.{Ix.AiurArtifact.extension}"
    if ← cachedPath.pathExists then
      let _ ← Ix.AiurArtifact.admit "stark-export-fixed-ixvm" cachedPath.toString (some aggrAPin.identity)
      let aggrASelected ← Selected.load registry cachedPath.toString
      let aggrASystem ← aggrASelected.system
      let aggrA ← FormalAggregate.identity aggrASystem true
      let baked ← aggrASelected.program.fixedIxvmKey
      let blob1 ← FormalKeys.pinnedAllowedFixedIxvm ixvmA.key ixvmA.index aggrA.key aggrA.index baked
      let blob2 ← FormalKeys.pinnedAllowedForFixedIxvmAggr aggrA.key aggrA.index baked
      let blob3 ← FormalKeys.pinnedAllowedForCommittedFixedIxvmAAggrVk aggrA.key aggrA.index
      unless blob1 == blob2 && blob2 == blob3 do
        throw (IO.userError "aggregation-a allowed-blob helpers disagreed on pinned IxVM-A fixed key")
      IO.println s!"pinned IxVM-A fixed keys accepted: ixvm-a {FormalKeys.keyDigest ixvmA.key} entry {ixvmA.index}, \
        aggregation-a {FormalKeys.keyDigest aggrA.key} entry {aggrA.index}"
      match ← (FormalKeys.pinnedAllowedFixedIxvm ixvmA.key ixvmA.index aggrA.key (aggrA.index + 1) baked).toBaseIO with
      | .ok _ => throw (IO.userError "another aggregation-a entry index was accepted")
      | .error e => IO.println s!"rejected another aggregation-a entry index: {e}"
  -- When `ixvm-c` is committed in `tools/formal-aiur.keys`, also check the default
  -- compiled IxVM-C acceptance path and return its pinned identity blob.
  if (← FormalKeys.pinned? FormalKeys.compiledIxvmProgram).isSome then
    let (ixvmCPath, pin) ← resolveCompiledIxvmArtifact default
    let ixvmCSelected := { ← Selected.load registry ixvmCPath with compiledPin? := some pin }
    let ixvmCSystem ← ixvmCSelected.system
    let ixvmC ← FormalAggregate.identity ixvmCSystem false
    let _ ← FormalKeys.checkCompiledIxvm pin.packageBlake3 ixvmC.key ixvmC.index
      (pinVkDigest? := pin.vkBlake3?.map toString) (pinEntry? := pin.entryIndex?)
    let allowedC ← FormalKeys.pinnedAllowedCompiledIxvm pin.packageBlake3
      ixvmC.key ixvmC.index aggr.key aggr.index
      (pinVkDigest? := pin.vkBlake3?.map toString)
    IO.println s!"pinned IxVM-C keys accepted: ixvm-c {FormalKeys.keyDigest ixvmC.key} entry {ixvmC.index}, \
      aggregation {FormalKeys.keyDigest aggr.key} entry {aggr.index}"
    for (label, ixvmKey, aggrKey) in
        [("the aggregation key as IxVM-C's", aggr.key, aggr.key),
         ("the IxVM-C key as aggregation's", ixvmC.key, ixvmC.key)] do
      match ← (FormalKeys.pinnedAllowedCompiledIxvm pin.packageBlake3
          ixvmKey ixvmC.index aggrKey aggr.index).toBaseIO with
      | .ok _ => throw (IO.userError s!"{label} was accepted")
      | .error e => IO.println s!"rejected {label}: {e}"
    for (label, ixvmIndex, aggrIndex) in
        [("another IxVM-C entry index", ixvmC.index + 1, aggr.index),
         ("another aggregation entry index (IxVM-C)", ixvmC.index, aggr.index + 1)] do
      match ← (FormalKeys.pinnedAllowedCompiledIxvm pin.packageBlake3
          ixvmC.key ixvmIndex aggr.key aggrIndex).toBaseIO with
      | .ok _ => throw (IO.userError s!"{label} was accepted")
      | .error e => IO.println s!"rejected {label}: {e}"
    let badPkg : AddressV05 := ⟨pin.packageBlake3.hash.set! 0 (pin.packageBlake3.hash.get! 0 ^^^ 1)⟩
    match ← (FormalKeys.checkCompiledIxvm badPkg ixvmC.key ixvmC.index).toBaseIO with
    | .ok _ => throw (IO.userError "wrong IxVM-C package digest was accepted")
    | .error e => IO.println s!"rejected wrong IxVM-C package digest: {e}"
    return (aggrSystem, allowedA, some allowedC)
  return (aggrSystem, allowedA, none)

/-- The pinned keys and entry indices of both isolated IxVM-A (`ixvm-a`) and, when
committed in `tools/formal-aiur.keys`, the default compiled IxVM-C (`ixvm-c`)
backend are accepted; other keys, digests, and entry indices are rejected.
Returns the aggregation system and the default pinned identity blob (compiled
`IxVM-C` when committed, otherwise `IxVM-A`). -/
def checkAcceptance : IO (Ix.FormalProver.System × ByteArray) := do
  let (aggrSystem, allowedA, allowedC?) ← checkAcceptanceBoth
  return (aggrSystem, allowedC?.getD allowedA)

/-- `ROOT` must be an aggregate root (`IXAGGR2`): the identity blob is what an
aggregate proof commits to. A direct IxVM proof (`IXAIUR2`, as `ix prove` without
`--aggregate` writes) commits to none; `ix verify` checks it against the pinned
key, and `formal-aiur-tests pins` without `ROOT` runs the acceptance checks. The
root is read before the acceptance checks, which derive both verifying keys. -/
def run (root : String) (fixed := false) (ixvmA := false) : IO Unit := do
  let wrapper ← readProofFileOrStore root
  let raw ← do
    try FormalAggregate.rawProof .aggr wrapper.proof
    catch e => throw (IO.userError s!"formal-aiur-tests pins ROOT takes an aggregate root proof \
      (IXAGGR2); {root}: {e}. For a direct IxVM proof run `formal-aiur-tests pins` without ROOT")
  let (aggr, allowed) ← if fixed && ixvmA then do
      let some pin ← FormalKeys.pinned? FormalKeys.ixvmAFixedAggrProgram
        | throw (IO.userError "missing aggregation-a pin")
      let registry ← Ix.FormalProver.Registry.new
      let cachedPath := (← artifactCacheDir) /
        s!"stark-export-fixed-ixvm-{pin.identity}.{Ix.AiurArtifact.extension}"
      let aggrPath ← if ← cachedPath.pathExists then
          let _ ← Ix.AiurArtifact.admit "stark-export-fixed-ixvm" cachedPath.toString (some pin.identity)
          pure cachedPath.toString
        else
          let resolvedA ← targetPathsWithPin default #[.ixvm] (forceIxvmA := true)
          let some (ixvmAPath, _) := resolvedA[0]?
            | throw (IO.userError "missing ixvm-a program")
          let ixvmASel ← Selected.load registry ixvmAPath
          let ixvmAKey ← (← ixvmASel.system).key
          fixedIxvmAggregationArtifactPath default ixvmAKey (allowExternalOverride := false)
            (vcfg := { hooks := Ix.Cli.IxProdBundle.prodHooks })
      let aggrSelected ← Selected.load registry aggrPath
      let aggrSystem ← aggrSelected.system
      let aggrId ← FormalAggregate.identity aggrSystem true
      let baked ← aggrSelected.program.fixedIxvmKey
      FormalKeys.checkIxvmAFixedAggrPin pin aggrId.key aggrId.index
      let blob ← FormalKeys.pinnedAllowedForFixedIxvmAggr aggrId.key aggrId.index baked
      pure (aggrId, blob)
    else if fixed then do
      let some pin ← FormalKeys.pinned? FormalKeys.compiledAggrProgram
        | throw (IO.userError "missing aggregation-c pin")
      let ctx ← FormalAggregate.verifyContext default
        (vcfg := { hooks := Ix.Cli.IxProdBundle.prodHooks })
      unless ctx.compiledIxvm && ctx.fixedIxvmVk && !ctx.uncertified do
        throw (IO.userError "expected the pinned compiled fixed-key verifier")
      FormalKeys.checkCompiledAggrPin pin ctx.aggr.key ctx.aggr.index
      pure (ctx.aggr, ctx.allowed)
    else do
      let (aggrSystem, allowedA, allowedC?) ← checkAcceptanceBoth
      let aggr ← FormalAggregate.identity aggrSystem true
      let allowed : ByteArray := match allowedC? with
        | none => allowedA
        | some allowedC =>
          let embedded? := FormalAggregate.extractAggrEmbeddedAllowedWords raw
          let wordsA := (MultiStark.digestGs allowedA).map (·.val.toNat)
          if embedded? == some wordsA then allowedA else allowedC
      pure (aggr, allowed)
  let claim := Ix.Claim.ser wrapper.claim
  let verifies (blob : ByteArray) : IO Bool := do
    match ← (Ix.Cli.PureStarkVerifier.verifyAggrRawProof aggr.key blob aggr.index claim raw
      Ix.Cli.IxProdBundle.prodHooks.pureStark?).toBaseIO with
    | .ok () => pure true
    | .error _ => pure false
  unless ← verifies allowed do
    throw (IO.userError "the root does not verify under the pinned identity blob")
  IO.println "the root verifies under the pinned identity blob"
  for (label, offset) in [("IxVM key digest", 0), ("IxVM entry index", 32),
      ("aggregation key digest", 40), ("aggregation entry index", 72)] do
    let forged := allowed.set! offset (allowed.get! offset ^^^ 1)
    if ← verifies forged then
      throw (IO.userError s!"the root verifies under a forged {label}")
    IO.println s!"rejected under a forged {label}"

end FormalPins
