import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.ScheduleJson
import IxCCAiur.IxonSchedule
import IxCCAiur.IxVM.PinChecks
import Ix.Cert.ProgramBridge.CompiledPackageChecks
import FormalAiurKeys
import Ix.Cert.V7.Params
import Ix.Cert.V7.KeyValidate
import Ix.Cert.MultiStark.V7PureVerifier
import IxCC.Crypto.B2M16

/-! # `ixcc-aiur`

```text
ixcc-aiur CLOSURE.ixe [--equations EQUATIONS.json] [--preset ixvm] [--root NAME]
  [--args N,N,…] [-o PACKAGE.ixa] [--stats] [--certified-build | --uncertified]
  [--params-entry | --no-params-entry] [--row-cap N] [--schedule SCHEDULE.json]
```

Compiles a root of an Ix closure through the certified front half (`Driver.frontCertified` /
`Recheck.runFir`), typed/BigNat lowering, and Formal Aiur preparation, enforcing the certified
build gate by default (`CertifiedBuild.evaluateCertifiedCutoverChecks` for `--params-entry` /
`--preset ixvm`, or `evaluateGeneralCertifiedChecks` for general closures; pass `--uncertified`
explicitly to opt out). When `--args` are supplied, evaluates the root at FIR and on Aiur's
evaluator to check agreement before writing the `.ixa` execution package (`Driver.package`).
`--stats` prints the compiled chips. With several roots, `--root` selects one; the entry is
export 0 of what is selected.

Proving itself runs in the Rust host (`crates/aiur` / `ix prove`). -/

open IxCC IxCC.AiurBackend

namespace IxCC.AiurBackend.Main

structure Options where
  closure : Option String := none
  root : Option String := none
  args : Option (List Nat) := none
  out : Option String := none
  adviceOut : Option String := none
  execPackage : Bool := false
  typed : Bool := false
  inlineFuse : Bool := false
  streamElim : Bool := false
  partialEval : Bool := false
  partialEvalTargeted : Bool := false
  fieldLower : Bool := false
  fastGoldilocksLimbs : Bool := false
  fastGoldilocksAdd : Bool := false
  bigNatProofFragment : Bool := false
  recursiveEntry : Bool := false
  aggrEntry? : Option AggrStreamABI.Entry := none
  /-- Retired `--params-stream-entry` ABI (replaced by certified `--params-entry`).
  Parsed only so `run` can reject it fail-closed with exit code 1 and migration guidance. -/
  paramsStreamEntry : Bool := false
  preset? : Option String := none
  typedExplicit : Bool := false
  inlineFuseExplicit : Bool := false
  streamElimExplicit : Bool := false
  constFoldExplicit : Bool := false
  assertOkExplicit : Bool := false
  certifiedCompileExplicit : Bool := false
  certifiedLinkExplicit : Bool := false
  certifiedWordPrimsExplicit : Bool := false
  field : Driver.FieldTarget := .goldilocks
  degreeBudget : Bool := false
  logBlowup : Nat := 2
  enableGuesses : Bool := false
  skipAiurEval : Bool := false
  skipShapeCheck : Bool := false
  requireShapeCheck : Bool := false
  autoGroup : Bool := false
  autoGroupMaxMembers : Nat := 24
  autoGroupDense : Bool := false
  autoGroupColdRows : Nat := 64
  autoGroupPolicy : Driver.AutoGroupPolicy := .conservative
  autoGroupPolicyExplicit : Bool := false
  profileRows : Option String := none
  hotRowThreshold : Nat := 256
  coldRowThreshold : Nat := 64
  autoGroupBudgetBps : Nat := 500
  groupPlan : Option String := none
  schedule : Option String := none
  noInline : Bool := false
  inlineMaxNodes : Option Nat := none
  frontNoInline : Option Bool := none
  pairTable : Bool := false
  stats : Bool := false
  entryName : Option String := none
  entryNameExplicit : Bool := false
  assertOk : Bool := false
  emulateGoldilocks : Bool := false
  linkBlake3 : Bool := false
  linkBlake3Explicit : Bool := false
  witnessIO : Bool := false
  witnessIOExplicit : Bool := false
  maxIxeBytes : Nat := Driver.defaultMaxIxeBytes
  maxBackWork : Nat := 1 <<< 36
  anfInlineSize : Option Nat := none
  anfInlineRounds : Option Nat := none
  anfMaxSpecs : Option Nat := none
  dictSpecFirst : Bool := false
  fuelErase : Bool := true
  fuelEraseMin : Nat := FuelErase.depthRowBound
  fuelEraseMinExplicit : Bool := false
  deadFieldErase : Bool := true
  constFold : Bool := false
  embeddedMeta : Bool := true
  certifiedCompile : Bool := false
  /-- Certified-by-default: `true` unless the caller explicitly opts out via `--uncertified`. -/
  certifiedBuild : Bool := true
  certifiedBuildExplicit : Bool := false
  uncertified : Bool := false
  certifiedLink : Bool := false
  paramsEntry : Bool := false
  paramsEntryExplicit : Bool := false
  groundedFront : Bool := false
  certifiedWordPrimsOnly : Bool := false
  maxDegree : Option Nat := none
  dropIntrinsics : List String := []
  certifiedBindingsAllowlist : Option String := none
  certifiedBindingsAllowlistDigest : Option IxCC.Ixon.Address := none
  expectedRootAddress : Option IxCC.Ixon.Address := none
  rowCap : Option Nat := none
  autoVectorize : Bool := false
  vecSlotMode : Aiur.Optimized.Vectorize.VectorizeSlotMode := .pinned
  vecMaxWidth : Nat := 30
  vecMaxLanes : Nat := 4
  vecMaxTotalWidth : Nat := 256
  vecMaxSlots : Nat := 194
  vecMinRows : Nat := 1024
  vecAggrColOps : Nat := 0
  vecExtDegree : Nat := Aiur.MultiStarkSpec.goldilocksExtDegree
  vecAllLanes : Bool := false
  vecAllowQ4 : Bool := false
  vecUngroupNarrow : Bool := false
  degreeExtDegree : Nat := Aiur.Optimized.DegreeBudget.v7ExtDegree
  degreeExtDegreeExplicit : Bool := false
  blake2bRounds : Nat := 4
  vecProfile : Option String := none
  vectorizePlan : Option String := none
  vecOut : Option String := none
  verifyPin : Option String := none
  pinJson : Option String := none
  vkFile : Option String := none
  vkBlake3 : Option ByteArray := none

def Options.compression (o : Options) : Driver.CompressionOptions :=
  { fastGoldilocksLimbs := o.fastGoldilocksLimbs
    fastGoldilocksAdd := o.fastGoldilocksAdd
    bigNatProofFragment := o.bigNatProofFragment
    entryName := o.entryName
    assertOk := o.assertOk
    emulateGoldilocks := o.emulateGoldilocks
    linkBlake3 := o.linkBlake3
    witnessIO := o.witnessIO
    blake2bRounds := o.blake2bRounds }

def usage : String :=
  "usage: ixcc-aiur [verify-ixvm-pin] CLOSURE.ixe \
[--preset ixvm] [--root NAME|ADDR|NAME=ADDR] [--args N,N,...] [-o PACKAGE.ixa] [--advice-out ADVICE.ixa] \
[--verify-pin PACKAGE.ixa] [--pin-json PIN.json] [--vk-file VK.bin] [--vk-blake3 64-HEX] \
[--exec] [--typed] [--inline-fuse] [--no-inline-fuse] [--partial-eval] [--partial-eval-targeted] [--no-partial-eval] [--field-lower] [--goldilocks-limb-fast] [--goldilocks-limb-add] [--bignat-proof-fragment] \
[--field goldilocks|bn254|bls12-381] [--degree-budget] [--log-blowup N] [--blake2b-rounds 3|4|6|12] \
[--enable-guesses] [--skip-aiur-eval] [--skip-shape-check] [--require-shape-check] [--auto-group] [--auto-group-max-members N] [--auto-group-policy conservative|balanced|shrink|gpu] [--auto-group-budget-bps N] [--profile-rows PROFILE.json] [--hot-row-threshold N] [--cold-row-threshold N] [--group-plan PLAN.json] [--schedule SCHEDULE.json] \
[--auto-vectorize] [--vec-slot-mode pinned|streamed-zeros|streamed] [--vec-max-width N] [--vec-max-lanes N] [--vec-max-total-width N] [--vec-max-slots N] [--vec-min-rows N] [--vec-aggr-col-ops N] [--vec-ext-degree N] [--vec-allow-q4] [--vec-ungroup-narrow] [--vec-profile FILE] [--vectorize-plan FILE] [--vec-out FILE] \
[--entry-name NAME] [--assert-ok] [--emulate-goldilocks] [--link-blake3] [--witness-io] \
[--max-ixe-bytes N] [--max-back-work N] [--anf-inline-size N] [--anf-inline-rounds N] [--anf-max-specs N] \
[--no-fuel-erase] [--fuel-erase-min N] [--no-dead-field-erase] [--const-fold] [--no-const-fold] [--no-embedded-meta] [--no-inline] [--inline-max-nodes N] [--front-noinline] [--no-front-noinline] [--pair-table] [--stats] \
[--certified-compile] [--certified-build (default)] [--uncertified] [--certified-link] [--certified-bindings-allowlist FILE.json] [--certified-bindings-allowlist-digest 128-HEX] [--expected-root-address 128-HEX] [--row-cap N] [--certified-word-prims] [--no-certified-word-prims] [--grounded-front] [--params-entry] [--no-params-entry] \
[--recursive-entry | --aggr-envelope-entry | --aggr-range-entry | --aggr-wrap-entry ixvm|aggregate | --aggr-pair-entry (flat|tree)-(ixvm|aggr)-(ixvm|aggr)] [--max-degree N] [--drop-intrinsics PREFIX,PREFIX,...]"

def parseVecSlotMode? : String → Option Aiur.Optimized.Vectorize.VectorizeSlotMode
  | "pinned" => some .pinned
  | "streamed-zeros" | "streamed_zeros" | "streamedZeros" => some .streamedZeros
  | "streamed" => some .streamed
  | _ => none

/-- Record a named CLI option preset (resolved order-independently in `finalizeOptions`):
- `ixvm`: certified by default (`--params-entry`, default `--fuel-erase-min 2^62 - 1`, certified
  `--inline-fuse`, certified `--const-fold`, default `--row-cap 2^39` at `2^62 - 1` fuel for full
  standalone and `MultiStark::ix_aggr` aggregation parity, `--auto-group --auto-group-policy balanced`,
  `certifiedWordPrimsOnly=true`, passthrough `IxVM::verify_claim` alias; pass `--no-inline-fuse` to
  disable certified fusion). Combine with `--uncertified` (before or after `--preset ixvm`) to
  select the legacy uncertified IxVM benchmark preset (`--inline-fuse --const-fold --assert-ok`,
  stamped `certified_build: false`). -/
def applyPreset (name : String) (o : Options) : Except String Options :=
  match name with
  | "ixvm" => .ok { o with preset? := some "ixvm" }
  | _ => .error s!"unknown --preset '{name}' (expected ixvm)"

def parseNats (s : String) : Except String (List Nat) :=
  (s.splitOn ",").filter (· != "") |>.mapM fun w =>
    match w.toNat? with
    | some n => .ok n
    | none => .error s!"not a natural number: {w}"

/-- Resolve post-parse certified-by-default and preset options order-independently:
- Default (`certifiedBuild = true`, `!uncertified`):
  - `--preset ixvm` or explicit `--certified-build` (without `--no-params-entry`) selects the
    certified `--params-entry` IxVM cutover pipeline (`--preset ixvm` defaults `fuelEraseMin` to
    `2^62 - 1`, enables certified `--const-fold`, certified `--inline-fuse`, and
    `--auto-group --auto-group-policy balanced` at full `rowCap = 2^39` for standalone and
    `MultiStark::ix_aggr` aggregator parity; explicit `--certified-build` without `--preset ixvm`
    defaults to unfused `2^55`; policy requires `fuelEraseMin >= 2^55`; `certifiedWordPrimsOnly`,
    `IxVM::verify_claim` + `Blake3` + `WitnessIO`).
  - General invocations (`--no-params-entry`, or bare `ixcc-aiur foo.ixe ...`) select the general
    certified gate (`paramsEntry := false`, `requireShapeCheck := true`, default
    `fuelEraseMin = 2^55`, `certifiedWordPrimsOnly`, without injecting IxVM-only defaults).
  - Explicit incompatible flags (`--fuel-erase-min < 2^55`, `--partial-eval`, `--field-lower`,
    `--assert-ok`, or `--const-fold` / `--inline-fuse` under `--no-params-entry`, etc.)
    are preserved so `checkCertifiedPolicy` fails closed with clear `--uncertified` guidance.
- `--uncertified --preset ixvm` / `--preset ixvm --uncertified`: selects the legacy uncertified IxVM
  benchmark preset (`inlineFuse := true`, `constFold := true`, `assertOk := true`, unless explicitly
  overridden).
- Plain `--uncertified` (no preset): disables certified mode cleanly without forcing IxVM-only flags. -/
def finalizeOptions (o : Options) : Options :=
  let isIxvmPreset := o.preset? == some "ixvm"
  if o.certifiedBuild && !o.uncertified then
    let paramsEntry :=
      if o.paramsEntryExplicit then o.paramsEntry
      else isIxvmPreset || o.certifiedBuildExplicit
    let fuelEraseMin :=
      if o.fuelEraseMinExplicit then o.fuelEraseMin
      else if isIxvmPreset then 2 ^ 62 - 1
      else FuelErase.minFuel55Bound
    let certifiedWordPrimsOnly :=
      if o.certifiedWordPrimsExplicit then o.certifiedWordPrimsOnly else true
    let constFold :=
      if o.constFoldExplicit then o.constFold
      else if isIxvmPreset then true
      else o.constFold
    let inlineFuse :=
      if o.inlineFuseExplicit then o.inlineFuse
      else if isIxvmPreset then true
      else o.inlineFuse
    let streamElim :=
      if o.streamElimExplicit then o.streamElim
      else isIxvmPreset && inlineFuse && paramsEntry
    let autoGroup := if isIxvmPreset then true else o.autoGroup
    let autoGroupPolicy :=
      if o.autoGroupPolicyExplicit then o.autoGroupPolicy
      else if isIxvmPreset then .balanced
      else o.autoGroupPolicy
    let rowCap :=
      if isIxvmPreset && inlineFuse && fuelEraseMin < 2 ^ 62 - 1 then
        o.rowCap.orElse (fun _ => some (2 ^ 37))
      else o.rowCap
    let o := {
      o with
      certifiedBuild := true
      typed := true
      certifiedCompile := true
      certifiedLink := true
      paramsEntry := paramsEntry
      certifiedWordPrimsOnly := certifiedWordPrimsOnly
      constFold := constFold
      inlineFuse := inlineFuse
      streamElim := streamElim
      autoGroup := autoGroup
      autoGroupPolicy := autoGroupPolicy
      rowCap := rowCap
      fuelEraseMin := fuelEraseMin
      degreeBudget := if isIxvmPreset then true else o.degreeBudget
      frontNoInline := if isIxvmPreset then o.frontNoInline.orElse (fun _ => some true) else o.frontNoInline
    }
    if paramsEntry then
      { o with
        linkBlake3 := true
        witnessIO := true
        entryName := o.entryName.orElse (fun _ => some "IxVM::verify_claim") }
    else
      { o with
        requireShapeCheck := true
        linkBlake3 := if o.linkBlake3Explicit then o.linkBlake3 else false
        witnessIO := if o.witnessIOExplicit then o.witnessIO else false
        entryName := if o.entryNameExplicit then o.entryName else none }
  else if isIxvmPreset then
    { o with
      certifiedBuild := false
      typed := true
      inlineFuse := if o.inlineFuseExplicit then o.inlineFuse else true
      constFold := if o.constFoldExplicit then o.constFold else true
      certifiedLink := if o.certifiedLinkExplicit then o.certifiedLink else false
      certifiedWordPrimsOnly := if o.certifiedWordPrimsExplicit then o.certifiedWordPrimsOnly else false
      degreeBudget := true
      certifiedCompile := if o.certifiedCompileExplicit then o.certifiedCompile else true
      linkBlake3 := true
      witnessIO := true
      entryName := o.entryName.orElse (fun _ => some "IxVM::verify_claim")
      assertOk := if o.assertOkExplicit then o.assertOk else true
      frontNoInline := o.frontNoInline.orElse (fun _ => some true)
      fuelEraseMin := if o.fuelEraseMinExplicit then o.fuelEraseMin else FuelErase.depthRowBound }
  else
    { o with
      certifiedBuild := false
      fuelEraseMin := if o.fuelEraseMinExplicit then o.fuelEraseMin else FuelErase.depthRowBound }

/-- `--aggr-pair-entry FORM-LEFT-RIGHT`: `flat` (shapes `2..5`) or `tree` (shapes `6..9`),
each child `ixvm` or `aggr`. -/
def parsePairEntry? (s : String) : Option AggrStreamABI.Entry :=
  let kind? : String → Option Bool
    | "ixvm" => some false
    | "aggr" => some true
    | _ => none
  match s.splitOn "-" with
  | [form, l, r] => do
    let l ← kind? l
    let r ← kind? r
    match form with
    | "flat" => some (.pairFlat l r)
    | "tree" => some (.pairTree l r)
    | _ => none
  | _ => none

/-- Parse a strict 64-hex (32-byte BLAKE3) digest for `.vk` / `.ixa` pin checks. -/
private def parseBlake3Hex32 (flag : String) (hex : String) : Except String ByteArray := do
  if hex.length != 64 then
    throw s!"{flag}: invalid 64-hex BLAKE3 digest '{hex}' (length {hex.length})"
  let padded := "0000000000000000000000000000000000000000000000000000000000000000" ++ hex
  match IxCC.Ixon.Address.fromString padded with
  | some a => pure (a.hash.extract 32 64)
  | none => throw s!"{flag}: invalid hex digit in digest '{hex}'"

@[noinline]
private def parseNoArgFlag? (arg : String) (o : Options) : Option (Except String Options) :=
  match arg with
  | "--exec" => some (.ok { o with execPackage := true })
  | "--typed" => some (.ok { o with typed := true, typedExplicit := true })
  | "--inline-fuse" => some (.ok { o with inlineFuse := true, inlineFuseExplicit := true })
  | "--no-inline-fuse" => some (.ok { o with inlineFuse := false, inlineFuseExplicit := true })
  | "--stream-elim" => some (.ok { o with streamElim := true, streamElimExplicit := true })
  | "--no-stream-elim" => some (.ok { o with streamElim := false, streamElimExplicit := true })
  | "--partial-eval" => some (.ok { o with partialEval := true, partialEvalTargeted := false })
  | "--partial-eval-targeted" => some (.ok { o with partialEval := true, partialEvalTargeted := true })
  | "--no-partial-eval" => some (.ok { o with partialEval := false, partialEvalTargeted := false })
  | "--bignat-proof-fragment" => some (.ok { o with bigNatProofFragment := true })
  | "--goldilocks-limb-add" => some (.ok { o with fastGoldilocksAdd := true })
  | "--goldilocks-limb-fast" => some (.ok { o with fastGoldilocksLimbs := true })
  | "--field-lower" => some (.ok { o with fieldLower := true })
  | "--aggr-range-entry" => some <|
      if o.aggrEntry?.isSome then .error "choose one aggregation entry"
      else .ok { o with aggrEntry? := some .rangeLeaf, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--aggr-envelope-entry" => some <|
      if o.aggrEntry?.isSome then .error "choose one aggregation entry"
      else .ok { o with aggrEntry? := some .envelope, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--recursive-entry" => some (.ok { o with recursiveEntry := true, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true })
  | "--params-stream-entry" => some (.ok { o with paramsStreamEntry := true })
  | "--degree-budget" => some (.ok { o with degreeBudget := true })
  | "--enable-guesses" => some (.ok { o with enableGuesses := true })
  | "--skip-aiur-eval" => some (.ok { o with skipAiurEval := true })
  | "--skip-shape-check" => some (.ok { o with skipShapeCheck := true })
  | "--require-shape-check" => some (.ok { o with requireShapeCheck := true })
  | "--auto-group" => some (.ok { o with autoGroup := true })
  | "--auto-group-dense" => some (.ok { o with autoGroup := true, autoGroupDense := true })
  | "--no-inline" => some (.ok { o with noInline := true })
  | "--front-noinline" => some (.ok { o with frontNoInline := some true })
  | "--no-front-noinline" => some (.ok { o with frontNoInline := some false })
  | "--pair-table" => some (.ok { o with pairTable := true })
  | "--stats" => some (.ok { o with stats := true })
  | "--assert-ok" => some (.ok { o with assertOk := true, assertOkExplicit := true })
  | "--emulate-goldilocks" => some (.ok { o with emulateGoldilocks := true })
  | "--link-blake3" => some (.ok { o with linkBlake3 := true, linkBlake3Explicit := true })
  | "--witness-io" => some (.ok { o with witnessIO := true, witnessIOExplicit := true })
  | "--dict-spec" => some (.ok { o with dictSpecFirst := true })
  | "--no-fuel-erase" => some (.ok { o with fuelErase := false })
  | "--no-dead-field-erase" => some (.ok { o with deadFieldErase := false })
  | "--const-fold" => some (.ok { o with constFold := true, constFoldExplicit := true })
  | "--no-const-fold" => some (.ok { o with constFold := false, constFoldExplicit := true })
  | "--no-embedded-meta" => some (.ok { o with embeddedMeta := false })
  | "--certified-compile" => some (.ok { o with certifiedCompile := true, certifiedCompileExplicit := true })
  | "--certified-build" => some (.ok { o with certifiedBuild := true, certifiedBuildExplicit := true, uncertified := false })
  | "--uncertified" => some (.ok { o with uncertified := true, certifiedBuild := false, certifiedBuildExplicit := false })
  | "--certified-link" => some (.ok { o with certifiedLink := true, certifiedLinkExplicit := true })
  | "--certified-word-prims" => some (.ok { o with certifiedWordPrimsOnly := true, certifiedWordPrimsExplicit := true })
  | "--no-certified-word-prims" => some (.ok { o with certifiedWordPrimsOnly := false, certifiedWordPrimsExplicit := true })
  | "--grounded-front" => some (.ok { o with groundedFront := true })
  | "--params-entry" => some (.ok { o with paramsEntry := true, paramsEntryExplicit := true, typed := true, typedExplicit := true })
  | "--no-params-entry" => some (.ok { o with paramsEntry := false, paramsEntryExplicit := true })
  | "--auto-vectorize" => some (.ok { o with autoVectorize := true })
  | "--vec-all-lanes" => some (.ok { o with vecAllLanes := true })
  | "--vec-allow-q4" => some (.ok { o with vecAllowQ4 := true })
  | "--vec-ungroup-narrow" => some (.ok { o with vecUngroupNarrow := true })
  | "verify-ixvm-pin" => some (.ok (if o.preset?.isNone then { o with preset? := some "ixvm" } else o))
  | _ => none

@[noinline]
private def parseOneArgFlagCore? (flag val : String) (o : Options) : Option (Except String Options) :=
  match flag with
  | "--preset" => some (applyPreset val o)
  | "--root" => some (.ok { o with root := some val })
  | "--args" => some ((parseNats val).map fun ns => { o with args := some ns })
  | "-o" => some (.ok { o with out := some val })
  | "--advice-out" => some (.ok { o with adviceOut := some val })
  | "--aggr-wrap-entry" => some <| do
      let entry ← match val with
        | "ixvm" => pure AggrStreamABI.Entry.wrapIxvm
        | "aggregate" => pure AggrStreamABI.Entry.wrapAggregate
        | _ => throw "--aggr-wrap-entry expects ixvm or aggregate"
      if o.aggrEntry?.isSome then throw "choose one aggregation entry"
      pure { o with aggrEntry? := some entry, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--aggr-pair-entry" => some <| do
      let entry ← match parsePairEntry? val with
        | some e => pure e
        | none => throw "--aggr-pair-entry expects (flat|tree)-(ixvm|aggr)-(ixvm|aggr)"
      if o.aggrEntry?.isSome then throw "choose one aggregation entry"
      pure { o with aggrEntry? := some entry, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--field" => some <|
      match Driver.FieldTarget.parse? val with
      | some target => .ok { o with field := target }
      | none => .error s!"invalid --field '{val}' (expected goldilocks, bn254, or bls12-381)"
  | "--log-blowup" => some <|
      match val.toNat? with
      | some n =>
        if n == 0 then .error "--log-blowup must be positive (>= 1)"
        else .ok { o with logBlowup := n }
      | none => .error s!"invalid --log-blowup '{val}' (expected positive natural number)"
  | "--auto-group-cold-rows" => some <|
      match val.toNat? with
      | some n => .ok { o with autoGroup := true, autoGroupDense := true, autoGroupColdRows := n }
      | none => .error s!"invalid --auto-group-cold-rows '{val}' (expected natural number)"
  | "--auto-group-max-members" => some <|
      match val.toNat? with
      | some n =>
        if n < 2 then .error "--auto-group-max-members must be >= 2"
        else .ok { o with autoGroup := true, autoGroupMaxMembers := n }
      | none => .error s!"invalid --auto-group-max-members '{val}' (expected natural number >= 2)"
  | "--auto-group-policy" => some <|
      match Driver.AutoGroupPolicy.ofString? val with
      | some p => .ok { o with autoGroup := true, autoGroupPolicy := p, autoGroupPolicyExplicit := true }
      | none => .error s!"invalid --auto-group-policy '{val}' (expected conservative, balanced, shrink, or gpu)"
  | "--auto-group-budget-bps" => some <|
      match val.toNat? with
      | some n => .ok { o with autoGroup := true, autoGroupBudgetBps := n }
      | none => .error s!"invalid --auto-group-budget-bps '{val}' (expected natural number)"
  | "--profile-rows" =>
      let policy := if o.autoGroupPolicyExplicit then o.autoGroupPolicy else .balanced
      some (.ok { o with autoGroup := true, autoGroupPolicy := policy, profileRows := some val })
  | "--hot-row-threshold" => some <|
      match val.toNat? with
      | some n =>
        if n == 0 then .error "--hot-row-threshold must be positive (>= 1)"
        else .ok { o with hotRowThreshold := n }
      | none => .error s!"invalid --hot-row-threshold '{val}' (expected positive natural number)"
  | "--cold-row-threshold" => some <|
      match val.toNat? with
      | some n => .ok { o with coldRowThreshold := n }
      | none => .error s!"invalid --cold-row-threshold '{val}' (expected natural number)"
  | "--group-plan" => some (.ok { o with groupPlan := some val })
  | "--schedule" => some (.ok { o with schedule := some val })
  | "--inline-max-nodes" => some <|
      match val.toNat? with
      | some n => .ok { o with inlineMaxNodes := some n }
      | none => .error s!"invalid --inline-max-nodes '{val}' (expected natural number)"
  | "--entry-name" => some (.ok { o with entryName := some val, entryNameExplicit := true })
  | "--max-ixe-bytes" => some <|
      match val.toNat? with
      | some n =>
        if n == 0 then .error "--max-ixe-bytes must be positive (>= 1)"
        else .ok { o with maxIxeBytes := n }
      | none => .error s!"invalid --max-ixe-bytes '{val}' (expected positive natural number)"
  | "--max-back-work" => some <|
      match val.toNat? with
      | some n =>
        if n == 0 then .error "--max-back-work must be positive (>= 1)"
        else .ok { o with maxBackWork := n }
      | none => .error s!"invalid --max-back-work '{val}' (expected positive natural number)"
  | "--anf-inline-size" => some <|
      match val.toNat? with
      | some n => .ok { o with anfInlineSize := some n }
      | none => .error s!"invalid --anf-inline-size '{val}' (expected natural number)"
  | "--anf-inline-rounds" => some <|
      match val.toNat? with
      | some n => .ok { o with anfInlineRounds := some n }
      | none => .error s!"invalid --anf-inline-rounds '{val}' (expected natural number)"
  | "--anf-max-specs" => some <|
      match val.toNat? with
      | some n => .ok { o with anfMaxSpecs := some n }
      | none => .error s!"invalid --anf-max-specs '{val}' (expected natural number)"
  | _ => none

@[noinline]
private def parseOneArgFlagExt? (flag val : String) (o : Options) : Option (Except String Options) :=
  match flag with
  | "--fuel-erase-min" => some <|
      match val.toNat? with
      | some n => .ok { o with fuelEraseMin := n, fuelEraseMinExplicit := true }
      | none => .error s!"invalid --fuel-erase-min '{val}' (expected natural number)"
  | "--max-degree" => some <|
      match val.toNat? with
      | some n => .ok { o with maxDegree := some n }
      | none => .error s!"invalid --max-degree '{val}' (expected natural number)"
  | "--drop-intrinsics" =>
      some (.ok { o with dropIntrinsics := (val.splitOn ",").filter (· != "") })
  | "--certified-bindings-allowlist" =>
      some (.ok { o with certifiedBindingsAllowlist := some val })
  | "--certified-bindings-allowlist-digest" => some <| do
      let d ← CertifiedBuild.parseHexDigest64 "--certified-bindings-allowlist-digest" val
      pure { o with certifiedBindingsAllowlistDigest := some d }
  | "--expected-root-address" => some <| do
      let a ← CertifiedBuild.parseHexDigest64 "--expected-root-address" val
      pure { o with expectedRootAddress := some a }
  | "--row-cap" => some <|
      match val.toNat? with
      | some n => .ok { o with rowCap := some n }
      | none => .error s!"invalid --row-cap '{val}' (expected natural number)"
  | "--vec-slot-mode" => some <|
      match parseVecSlotMode? val with
      | some mode => .ok { o with vecSlotMode := mode }
      | none => .error s!"invalid --vec-slot-mode '{val}' (expected pinned, streamed-zeros, or streamed)"
  | "--vec-max-width" => some <|
      match val.toNat? with
      | some n =>
        if n < 3 then .error "--vec-max-width must be >= 3"
        else .ok { o with vecMaxWidth := n }
      | none => .error s!"invalid --vec-max-width '{val}' (expected natural number >= 3)"
  | "--vec-max-lanes" => some <|
      match val.toNat? with
      | some n =>
        if n < 2 then .error "--vec-max-lanes must be >= 2"
        else .ok { o with vecMaxLanes := n }
      | none => .error s!"invalid --vec-max-lanes '{val}' (expected natural number >= 2)"
  | "--vec-max-total-width" => some <|
      match val.toNat? with
      | some n =>
        if n < 8 then .error "--vec-max-total-width must be >= 8"
        else .ok { o with vecMaxTotalWidth := n }
      | none => .error s!"invalid --vec-max-total-width '{val}' (expected natural number >= 8)"
  | "--vec-max-slots" => some <|
      match val.toNat? with
      | some n =>
        if n == 0 then .error "--vec-max-slots must be positive (>= 1)"
        else .ok { o with vecMaxSlots := n }
      | none => .error s!"invalid --vec-max-slots '{val}' (expected positive natural number)"
  | "--vec-min-rows" => some <|
      match val.toNat? with
      | some n => .ok { o with vecMinRows := n }
      | none => .error s!"invalid --vec-min-rows '{val}' (expected natural number)"
  | "--vec-aggr-col-ops" => some <|
      match val.toNat? with
      | some n => .ok { o with vecAggrColOps := n }
      | none => .error s!"invalid --vec-aggr-col-ops '{val}' (expected natural number)"
  | "--vec-ext-degree" => some <|
      match val.toNat? with
      | some n =>
        if n == 0 then .error "--vec-ext-degree must be positive (>= 1)"
        else .ok { o with vecExtDegree := n }
      | none => .error s!"invalid --vec-ext-degree '{val}' (expected positive natural number)"
  | "--degree-ext-degree" => some <|
      match val.toNat? with
      | some n =>
        if n == 0 then .error "--degree-ext-degree must be positive (>= 1)"
        else .ok { o with degreeExtDegree := n, degreeExtDegreeExplicit := true }
      | none => .error s!"invalid --degree-ext-degree '{val}' (expected positive natural number)"
  | "--blake2b-rounds" => some <|
      match val.toNat? with
      | some 3 => .ok { o with blake2bRounds := 3 }
      | some 4 => .ok { o with blake2bRounds := 4 }
      | some 6 => .ok { o with blake2bRounds := 6 }
      | some 12 => .ok { o with blake2bRounds := 12 }
      | _ => .error s!"invalid --blake2b-rounds '{val}' (expected 3, 4, 6, or 12)"
  | "--vec-profile" => some (.ok { o with vecProfile := some val })
  | "--vectorize-plan" => some (.ok { o with vectorizePlan := some val })
  | "--vec-out" => some (.ok { o with vecOut := some val })
  | "--verify-pin" => some (.ok { o with verifyPin := some val })
  | "--pin-json" => some (.ok { o with pinJson := some val })
  | "--vk-file" => some (.ok { o with vkFile := some val })
  | "--vk-blake3" => some <| do
      let d ← parseBlake3Hex32 "--vk-blake3" val
      pure { o with vkBlake3 := some d }
  | _ => none

def parse (args : List String) (o : Options) : Except String Options :=
  match args with
  | [] => .ok (finalizeOptions o)
  | arg :: rest =>
    match parseNoArgFlag? arg o with
    | some (.ok o') => parse rest o'
    | some (.error e) => .error e
    | none =>
      match rest with
      | val :: rest' =>
        match parseOneArgFlagCore? arg val o with
        | some (.ok o') => parse rest' o'
        | some (.error e) => .error e
        | none =>
          match parseOneArgFlagExt? arg val o with
          | some (.ok o') => parse rest' o'
          | some (.error e) => .error e
          | none =>
            if arg.startsWith "-" then .error s!"unknown option {arg}"
            else if o.closure.isNone then parse (val :: rest') { o with closure := some arg }
            else .error s!"unexpected argument {arg}"
      | [] =>
        if arg.startsWith "-" then .error s!"unknown option {arg}"
        else if o.closure.isNone then parse [] { o with closure := some arg }
        else .error s!"unexpected argument {arg}"
termination_by args.length

def showObs : Option Sem.Obs → String
  | some o => reprStr o
  | none => "none"

def printChipStats (chips : List (String × Nat × Nat × Nat)) (ms : Nat) : IO Unit := do
  IO.println s!"chips: {chips.length} ({ms} ms)"
  for (name, columns, sends, memory) in chips do
    IO.println s!"chip {name}: columns {columns}, calls {sends}, memory {memory}"

/-- Run root-0 shape checks (`Driver.shapeCheckBoth`), enforcing mandatory fail-closed canonical
shape checking under `--require-shape-check` and under `--certified-build` when `!o.paramsEntry`
(forbidding `--skip-shape-check` in both cases, `S1-05` + `S1-08`). -/
def checkRootShape (o : Options) (front : Driver.Front) (arity : Nat) :
    IO (Except UInt32 (Option Bool × Option Bool)) := do
  let effectiveRequireShape := o.requireShapeCheck || (o.certifiedBuild && !o.paramsEntry)
  if o.skipShapeCheck then
    if o.certifiedBuild && !o.paramsEntry then
      IO.eprintln "ixcc-aiur: --certified-build without --params-entry forbids --skip-shape-check; no package written"
      return .error 1
    if o.requireShapeCheck then
      IO.eprintln "ixcc-aiur: --require-shape-check conflicts with --skip-shape-check; no package written"
      return .error 1
    IO.println "shape: skipped (--skip-shape-check)"
    return .ok (none, none)
  else
    let (ok, canonOk) := Driver.shapeCheckBoth front.levels arity
    IO.println s!"shape: {ok}, shape_canon: {canonOk} \
      (root 0 at {arity} Nat arguments; where shape_canon=true the claim has no stuck-source disjunct and canonical Nat/enum output)"
    if effectiveRequireShape && !canonOk then
      IO.eprintln s!"ixcc-aiur: canonical shape check failed (shape={ok}, shape_canon={canonOk} at root 0, {arity} Nat arguments); no package written"
      return .error 1
    return .ok (some ok, some canonOk)

def formatGroundResTy : Correct.ResTy → String
  | .nat => "nat"
  | .enum ctors => s!"enum({ctors.length})"
  | .word bits _ => s!"word({bits})"
  | .data _ => "data"

/-- Pure certified-build policy check (`B-5`): returns `some errMsg` whenever `o.certifiedBuild`
is active together with an incompatible flag, or `none` if the option combination is certified. -/
def certifiedPolicyError? (o : Options) : Option String :=
  if !o.certifiedBuild then none
  else if o.recursiveEntry || o.aggrEntry?.isSome then
    some "ixcc-aiur: certified build does not cover --recursive-entry or --aggr-*-entry (pass --uncertified to opt out); no package written"
  else if o.field.isWide then
    some "ixcc-aiur: certified build is only supported for --field goldilocks (pass --uncertified for wide fields); no package written"
  else if o.enableGuesses then
    some "ixcc-aiur: certified build forbids unproved --enable-guesses (pass --uncertified to opt out); no package written"
  else if o.fastGoldilocksLimbs || o.fastGoldilocksAdd then
    some "ixcc-aiur: certified build forbids unproved --goldilocks-limb-fast / --goldilocks-limb-add (pass --uncertified to opt out); no package written"
  else if o.partialEval || o.fieldLower then
    some "ixcc-aiur: certified build forbids unproved --partial-eval / --field-lower (pass --uncertified to opt out); no package written"
  else if (o.autoVectorize || o.vectorizePlan.isSome) &&
      o.vecMaxLanes > Aiur.Optimized.Vectorize.maxVectorizedLanes then
    some s!"ixcc-aiur: certified build requires --vec-max-lanes <= {Aiur.Optimized.Vectorize.maxVectorizedLanes} when --auto-vectorize / --vectorize-plan is enabled, got {o.vecMaxLanes} (pass --uncertified to opt out); no package written"
  else if !o.paramsEntry && o.constFold then
    some "ixcc-aiur: certified build without --params-entry forbids --const-fold (pass --params-entry or --uncertified); no package written"
  else if !o.paramsEntry && o.inlineFuse then
    some "ixcc-aiur: certified build without --params-entry forbids --inline-fuse (pass --params-entry or --uncertified); no package written"
  else if o.streamElim && (!o.paramsEntry || !o.inlineFuse) then
    some "ixcc-aiur: certified --stream-elim requires --params-entry and --inline-fuse (pass --no-stream-elim or --uncertified); no package written"
  else if o.assertOk then
    some "ixcc-aiur: certified build forbids --assert-ok (pass --uncertified for legacy assert-ok runs); no package written"
  else if o.bigNatProofFragment then
    some "ixcc-aiur: certified build forbids --bignat-proof-fragment (pass --uncertified to opt out); no package written"
  else if o.emulateGoldilocks then
    some "ixcc-aiur: certified build forbids --emulate-goldilocks (pass --uncertified to opt out); no package written"
  else if o.entryName.isSome &&
      o.entryName != some (if o.paramsEntry then "IxVM::verify_claim" else "Prog::main0") then
    let defaultEntry := if o.paramsEntry then "IxVM::verify_claim" else "Prog::main0"
    some s!"ixcc-aiur: certified build forbids non-default --entry-name '{o.entryName.getD ""}' (expected '{defaultEntry}'; pass --uncertified to opt out); no package written"
  else if !o.paramsEntry && o.skipShapeCheck then
    some "ixcc-aiur: certified build without --params-entry forbids --skip-shape-check (pass --uncertified to opt out); no package written"
  else if !o.certifiedWordPrimsOnly then
    some "ixcc-aiur: certified build requires --certified-word-prims (pass --uncertified to opt out); no package written"
  else if o.fuelEraseMin < FuelErase.minFuel55Bound then
    some s!"ixcc-aiur: certified build requires --fuel-erase-min >= {FuelErase.minFuel55Bound} (2^55), got {o.fuelEraseMin} (pass --uncertified to opt out); no package written"
  else if o.maxDegree.isSome then
    some "ixcc-aiur: certified build forbids --max-degree (compileAndReplayParCertified path required; pass --uncertified for manual max-degree); no package written"
  else if o.certifiedBindingsAllowlistDigest.isSome && o.certifiedBindingsAllowlist.isNone then
    some "ixcc-aiur: --certified-bindings-allowlist-digest requires --certified-bindings-allowlist FILE.json; no package written"
  else if let some rc := o.rowCap then
    if rc == 0 || rc > CertifiedBuild.goldilocksMaxRowCap then
      some s!"ixcc-aiur: --certified-build requires 1 <= --row-cap <= {CertifiedBuild.goldilocksMaxRowCap} (2^39), got {rc}; no package written"
    else none
  else none

/-- Fail-closed certified-build policy check (`B-5`): rejects flags incompatible with the
certified proof chain and directs callers to `--uncertified` for uncertified perf runs. -/
def checkCertifiedPolicy (o : Options) : IO (Option UInt32) := do
  match certifiedPolicyError? o with
  | some msg =>
    IO.eprintln msg
    return some 1
  | none => return none

def writePackageAndPin (path : String) (closureBytes : ByteArray)
    (equationsBytes? : Option ByteArray) (roots : List String) (exportIdx : Nat)
    (entry : String) (args : List Nat) (compiled : Driver.Compiled)
    (compileMs : Nat) (showStats : Bool)
    (certifiedBuild : Bool := false) (constFold : Bool := false)
    (paramsEntry : Bool := false) (inlineFuse : Bool := false)
    (fuelEraseMin : Nat := FuelErase.depthRowBound)
    (rootAddr? : Option Ixon.Address := none)
    (shapeOk? : Option Bool := none)
    (shapeCanonOk? : Option Bool := none)
    (paramsStreamEntry : Bool := false)
    (recursiveEntry : Bool := false)
    (aggrEntry? : Option AggrStreamABI.Entry := none)
    (bigNatProofFragment : Bool := false)
    (groundCheckOk? : Option Bool := none)
    (rowCap? : Option Nat := none) (bindSlope : Nat := 0) (bindSlack : Nat := 0)
    (ptrSlope : Nat := 0) (ptrSlack : Nat := 0) (romDepth : Nat := 0) (u32D : Nat := 0)
    (staticHfuelOk? : Option Bool := none)
    (certifiedBindingsAllowlistCount? : Option Nat := none)
    (certifiedBindingsAllowlistDigest? : Option String := none)
    (byteListElim : Bool := false) : IO Unit := do
  if showStats then
    printChipStats compiled.chips compileMs
  Aiur.Artifact.write path compiled.bytes
  let grpStr := if compiled.groupCount > 0 then s!", groups {compiled.groupCount}" else ""
  let vecStr := if compiled.vectorizedCount > 0 then s!", vectorized {compiled.vectorizedCount}" else ""
  IO.println s!"package: {path}, {compiled.bytes.size} bytes, kind {compiled.kind.label}, \
    format v{compiled.artifactFormatVersion}, maxDegree {compiled.chosenMaxDegree}, \
    chips {compiled.chips.length}{grpStr}{vecStr}, blake3 {compiled.digest} ({compileMs} ms)"
  let pinStart ← IO.monoMsNow
  let pin := Driver.pinJsonWithProvenance closureBytes equationsBytes? roots exportIdx entry args compiled
    certifiedBuild constFold paramsEntry inlineFuse fuelEraseMin rootAddr? shapeOk? shapeCanonOk?
    rowCap? bindSlope bindSlack ptrSlope ptrSlack romDepth u32D staticHfuelOk?
    certifiedBindingsAllowlistCount?
  let pin := pin.setObjVal! "certified_bindings_allowlist_blake3"
    (match certifiedBindingsAllowlistDigest? with
     | some h => .str h
     | none => .null)
  let pin := match groundCheckOk? with
    | some ok => pin.setObjVal! "ground_check_ok" ok
    | none => pin
  let pin := if paramsStreamEntry then pin.setObjVal! "params_stream_entry" true else pin
  let pin := if byteListElim then pin.setObjVal! "byte_list_elim" true else pin
  let pin := if recursiveEntry then pin.setObjVal! "recursive_entry" true else pin
  let pin := if bigNatProofFragment then pin.setObjVal! "bignat_proof_fragment" true else pin
  let pin := match aggrEntry? with
    | some .envelope => pin.setObjVal! "aggregation_envelope_version" 1
    | some .rangeLeaf => pin.setObjVal! "aggregation_range_shape" 10
    | some .wrapIxvm => pin.setObjVal! "aggregation_wrap_shape" 0
    | some .wrapAggregate => pin.setObjVal! "aggregation_wrap_shape" 1
    | some e@(.pairFlat ..) | some e@(.pairTree ..) =>
      pin.setObjVal! "aggregation_pair_shape" (e.shape?.getD 0)
    | none => pin
  let pinPath := s!"{path}.pin.json"
  IO.FS.writeFile pinPath (pin.pretty ++ "\n")
  let certLabel := if certifiedBuild then "CERTIFIED" else "UNCERTIFIED"
  let showOptBool : Option Bool → String
    | some true => "true"
    | some false => "false"
    | none => "null"
  let showOptNat : Option Nat → String
    | some n => toString n
    | none => "null"
  IO.println s!"pin: {pinPath} [{certLabel}], program {compiled.programBytes.size} bytes, \
    program_blake3 {compiled.programDigest}, package_blake3 {compiled.digest}, \
    certified_build {certifiedBuild}, certified_artifact {compiled.certifiedArtifact}, \
    const_fold {constFold}, params_entry {paramsEntry}, inline_fuse {inlineFuse}, \
    params_stream_entry {paramsStreamEntry}, byte_list_elim {byteListElim}, \
    fuel_erase_min {fuelEraseMin}, row_cap {showOptNat rowCap?}, \
    bind_slope {bindSlope}, bind_slack {bindSlack}, \
    static_hfuel_ok {showOptBool staticHfuelOk?}, \
    shape_ok {showOptBool shapeOk?}, \
    shape_canon_ok {showOptBool shapeCanonOk?}, ground_check_ok {showOptBool groundCheckOk?}, \
    certified_bindings_allowlist_blake3 {certifiedBindingsAllowlistDigest?.getD "null"}, \
    vectorized {compiled.vectorizedCount != 0} \
    ({(← IO.monoMsNow) - pinStart} ms)"

/-- Write `PATH.demand.json` (`Driver.demandAdviceJson`): which compiled functions the
verifier's designated environment lookups became, for the prover's Channel-8 demand
extraction. Prover-side advice, not part of the package or its key. Written only when the
closure contains a designated constant; a probe that did not survive is recorded with its
reason (the prover then refuses to extract demand from this package). -/
def writeDemandAdvice (path : String) (front : Driver.Front) (firWork : Fir.Program)
    (fns : List Lower.Fn) (entry : String) (compiled : Driver.Compiled) : IO Unit := do
  match Driver.demandAdviceJson front.input.env front.levels.src firWork fns entry compiled with
  | .error e =>
    IO.eprintln s!"demand: no sidecar written ({e})"
  | .ok none =>
    IO.println "demand: no designated lookup constant in this closure; no sidecar"
  | .ok (some j) =>
    let demandPath := s!"{path}.demand.json"
    IO.FS.writeFile demandPath (j.pretty ++ "\n")
    let probes : List Lean.Json := match j.getObjValD "probes" with
      | .arr ps => ps.toList
      | _ => []
    let summary : List String := probes.map fun (p : Lean.Json) =>
      let role := (p.getObjValAs? String "role").toOption.getD "?"
      let status := (p.getObjValAs? String "status").toOption.getD "?"
      let fns : List String := match p.getObjValD "instances" with
        | .arr is => is.toList.filterMap fun (i : Lean.Json) =>
          if (i.getObjValAs? Bool "usable").toOption.getD false then
            (i.getObjValAs? String "function").toOption
          else none
        | _ => []
      s!"{role} {status} {fns}"
    IO.println s!"demand: {demandPath} ({", ".intercalate summary})"

def parseGroupPlanJson (text : String) : Except String (List (String × List String)) := do
  let j ← Lean.Json.parse text
  let .arr groups := j | throw "group-plan: expected top-level JSON array"
  groups.toList.mapM fun g =>
    match g with
    | .arr #[.str gName, .arr ms] => do
      let members ← ms.toList.mapM fun m =>
        match m with
        | .str s => .ok s
        | _ => throw s!"group-plan: group '{gName}' member must be a string"
      return (gName, members)
    | _ => throw "group-plan: each entry must be [groupName, [chip1, chip2, ...]]"

def loadGroupPlan? (path? : Option String) : IO (Option (List (String × List String))) := do
  match path? with
  | some gpPath =>
    let gpText ← IO.FS.readFile gpPath
    let plan ← IO.ofExcept (parseGroupPlanJson gpText)
    IO.println s!"group-plan: loaded {plan.length} groups from {gpPath}"
    pure (some plan)
  | none => pure none

def parseVectorizePlanJson (text : String) : Except String (List (String × Nat)) := do
  let j ← Lean.Json.parse text
  let .arr entries := j | throw "vectorize-plan: expected top-level JSON array"
  entries.toList.mapM fun entry =>
    match entry with
    | .arr #[.str chipName, lanesJson] => do
      match lanesJson.getNat? with
      | .ok lanes => return (chipName, lanes)
      | .error _ => throw s!"vectorize-plan: chip '{chipName}' lanes must be a natural number"
    | _ => throw "vectorize-plan: each entry must be [chipName, lanes]"

/-- Load an explicit vectorization overlay from either a binary `IXAIURV\0` sidecar
(`Aiur.Trace.decodeVectorization`) or a JSON array `[["chip", lanes], ...]`. -/
def loadVectorizePlan? (path? : Option String) : IO (List (String × Nat)) := do
  match path? with
  | some vpPath =>
    let rawBytes ← IO.FS.readBinFile vpPath
    if decide (rawBytes.size ≥ Aiur.Artifact.vectorizationMagic.size) &&
        (rawBytes.extract 0 Aiur.Artifact.vectorizationMagic.size).data ==
          Aiur.Artifact.vectorizationMagic.data then
      let specs ← IO.ofExcept (Aiur.Trace.decodeVectorization rawBytes)
      IO.println s!"vectorize-plan: loaded {specs.length} entries (IXAIURV) from {vpPath}"
      pure specs
    else
      let some text := String.fromUTF8? rawBytes
        | throw (IO.userError s!"vectorize-plan: {vpPath} is neither IXAIURV binary nor valid UTF-8 JSON")
      let specs ← IO.ofExcept (parseVectorizePlanJson text)
      IO.println s!"vectorize-plan: loaded {specs.length} entries (JSON) from {vpPath}"
      pure specs
  | none => pure []

/-- Parse a per-chip row-count profile JSON for `--vec-profile`, accepting:
1. Multi-shard `ix-prover fft-compare --dump-profile` (`chip_names` + `shards[].chip_rows`,
   recording each chip's peak per-shard logical row count, with `0` for uninvoked chips),
2. Single-shard `function_rows` array (`[{"chip": ..., "rows": N}, ...]`), or
3. Flat JSON object (`{"chipName": count, ...}`). -/
def parseVectorizeProfileJson (text : String) : Except String (List (String × Nat)) := do
  let j ← Lean.Json.parse text
  match j.getObjValAs? (Array String) "chip_names", j.getObjValAs? (Array Lean.Json) "shards" with
  | .ok chipNames, .ok shardsJson =>
    let mut peak : Std.HashMap String Nat := {}
    for nm in chipNames do
      peak := peak.insert nm 0
    for sj in shardsJson do
      let pairs ← sj.getObjValAs? (Array (Array Nat)) "chip_rows"
      let mut shardAcc : Std.HashMap String Nat := {}
      for pair in pairs do
        let pIdx := pair[0]?.getD 0
        let r := pair[1]?.getD 0
        if r > 0 then
          if let some nm := chipNames[pIdx]? then
            shardAcc := shardAcc.insert nm (shardAcc.getD nm 0 + r)
      for (nm, r) in shardAcc.toList do
        let prev := peak.getD nm 0
        if r > prev then
          peak := peak.insert nm r
    return peak.toList
  | _, _ =>
    match j.getObjValAs? (Array Lean.Json) "function_rows" with
    | .ok fnRows =>
      let mut acc : Std.HashMap String Nat := {}
      for row in fnRows do
        let nm ← row.getObjValAs? String "chip"
        let r := (row.getObjValAs? Nat "rows").toOption.getD 0
        acc := acc.insert nm (acc.getD nm 0 + r)
      return acc.toList
    | .error _ =>
      match j with
      | .obj m =>
        m.toList.mapM fun (nm, v) =>
          match v.getNat? with
          | .ok n => .ok (nm, n)
          | .error _ => throw s!"vec-profile: chip '{nm}' row count must be a natural number"
      | _ =>
        throw "vec-profile: expected shard-profile JSON, function_rows JSON, or {chip: rows} object"

/-- Effective vectorization profile path: uses `--vec-profile` when given, and
otherwise falls back to `--profile-rows` whenever `--auto-vectorize` or
`--auto-group-dense` is enabled so uninvoked 0-row chips are never evaluated at
`defaultEvalRows = 65536`. -/
def effectiveVecProfilePath (o : Options) : Option String :=
  o.vecProfile.orElse fun _ =>
    if o.autoVectorize || o.autoGroupDense then o.profileRows else none

def loadVectorizeProfile? (path? : Option String) : IO (List (String × Nat)) := do
  match path? with
  | some p =>
    let text ← IO.FS.readFile p
    let rows ← IO.ofExcept (parseVectorizeProfileJson text)
    let hot := (rows.filter fun (_, n) => decide (n > 0)).length
    IO.println s!"vec-profile: loaded {rows.length} chips ({hot} active) from {p}"
    pure rows
  | none => pure []

def loadAutoGroupProfile (o : Options) : IO Driver.AutoGroupProfile := do
  match o.profileRows with
  | some pPath =>
    let text ← IO.FS.readFile pPath
    let (rows, shards?) ← IO.ofExcept (Driver.parseProfileShardsJson text)
    let (shardRows?, numShards) := match shards? with
      | some (n, m) => (some m, n)
      | none => (none, 0)
    let shardMsg := if numShards > 0 then s!", {numShards} shards" else ""
    IO.println s!"profile-rows: loaded {rows.size} chip row counts{shardMsg} from {pPath} \
      (hot>={o.hotRowThreshold}, cold>={o.coldRowThreshold})"
    pure {
      rows? := some rows
      shardRows?
      numShards
      hotRowThreshold := o.hotRowThreshold
      coldRowThreshold := o.coldRowThreshold
      gpuBudgetBps := o.autoGroupBudgetBps
    }
  | none =>
    pure {
      rows? := none
      hotRowThreshold := o.hotRowThreshold
      coldRowThreshold := o.coldRowThreshold
      gpuBudgetBps := o.autoGroupBudgetBps
    }

def runTypedWide (o : Options) (front : Driver.Front) (baseSched : Schedule.CircuitSchedule)
    (closureBytes : ByteArray) (equationsBytes? : Option ByteArray)
    (groundCheckOk? : Option Bool := none)
    (certifiedBindingsAllowlistDigest? : Option String := none) : IO UInt32 := do
  let fir := front.userFir
  let sched : Schedule.CircuitSchedule := {
    baseSched with
    autoInline := if o.noInline then false else baseSched.autoInline
    inlineMaxNodes := o.inlineMaxNodes.getD baseSched.inlineMaxNodes
    rangeCheck := if o.pairTable then .pairTable else baseSched.rangeCheck
  }
  let autoGroupProfile ← loadAutoGroupProfile o
  let profileRows := autoGroupProfile.rows?.getD {}
  let start ← IO.monoMsNow
  let comp := o.compression
  let (lowered, advice?, shapeAccepted, entry, exportRep, resolvedGroups, aliasSpec?, feRes, deadFields, splitArms, bigNatPlan, firWork, shapeDiag) ←
    if o.enableGuesses then
      let res ← IO.ofExcept (Driver.linkTypedWithGuesses front.levels.src fir 0 sched
        o.inlineFuse o.partialEval o.fieldLower o.field comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold o.partialEvalTargeted)
      let chs := res.manifest.channels.map (·.channel)
      IO.println s!"guesses: rewritten {res.resolved.length} ({chs}), skipped {res.skipped.length}, \
        complete={CertifiedBuild.checkResolvedGuessesComplete res.resolved}"
      for (cid, reason) in res.skipped do
        IO.println s!"guesses: skipped cid={cid}: {reason}"
      pure (res.linked.lowered, res.advice, res.linked.shapeAccepted, res.linked.entry,
        res.linked.exportRep, res.linked.resolvedGroups, res.linked.aliasSpec?,
        res.linked.fuelErase, res.linked.deadFieldsErased, res.linked.splitFastpathArms,
        res.linked.bigNatPlan, res.foldedFir, res.linked.shapeDiag)
    else
      let res ← IO.ofExcept (Driver.lowerTypedWithEnv (some front.input.env) front.levels.src fir 0 sched
        o.inlineFuse o.partialEval o.fieldLower o.field comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold o.partialEvalTargeted o.certifiedLink o.paramsEntry (profileRows := profileRows))
      pure (res.lowered, none, res.shapeAccepted, res.entry, res.exportRep,
        res.resolvedGroups, res.aliasSpec?, res.fuelErase, res.deadFieldsErased, res.splitFastpathArms,
        res.bigNatPlan, res.firWork, res.shapeDiag)
  if o.bigNatProofFragment then
    IO.println "big-nat: checked whole-program proof fragment"
  if o.fuelErase then
    let diagSuffix := if feRes.diag.isEmpty then "" else s!" [{feRes.diag}]"
    IO.println s!"fuel-erase: erased {feRes.erasedCount} (peel {feRes.peelCount}, \
      pass {feRes.passCount}, exact2Pow39 {feRes.exact2Pow39}){diagSuffix}"
  unless shapeDiag.isEmpty do
    IO.println s!"poly-shape: {shapeDiag}"
  if deadFields > 0 then
    IO.println s!"dead-field-erase: erased {deadFields} fields"
  if splitArms > 0 then
    IO.println s!"split-fastpath: outlined {splitArms} cold arms"
  unless bigNatPlan.isEmpty do
    let bigFuns := bigNatPlan.bigVars.fold (init := ({} : Std.HashSet Nat)) fun s (fid, _) => s.insert fid
    IO.println s!"big-nat: upgraded {bigNatPlan.bigVars.size} vars across {bigFuns.size} fns, \
      {bigNatPlan.bigRets.size} rets, {bigNatPlan.bigDataFields.size} data fields"
  let ptrEqWraps := (lowered.program.functions.filter (·.name.endsWith "_slow")).length
  if ptrEqWraps > 0 then
    IO.println s!"ptr-eq: wrapped {ptrEqWraps} reflexive equality functions"
  let peLabel := if o.partialEval then (if o.partialEvalTargeted then "targeted" else "true") else "false"
  IO.println s!"lowered (typed, field {o.field.label}, inline-fuse {o.inlineFuse}, \
    partial-eval {peLabel}, field-lower {o.fieldLower}, guesses {o.enableGuesses}, \
    assert-ok {o.assertOk}, emulate-gl {o.emulateGoldilocks}, blake3 {o.linkBlake3}, \
    witness-io {o.witnessIO}, tier {reprStr lowered.tier}, fir-shapes {shapeAccepted}, \
    ret {reprStr exportRep}): {lowered.program.functions.length} functions, entry {entry} \
    ({(← IO.monoMsNow) - start} ms)"
  let world ← match o.field with
    | .bn254 => IO.ofExcept (Driver.typedWorldReportForPrime FieldLower.bn254Modulus lowered 0 comp aliasSpec?)
    | .bls12381 => IO.ofExcept (Driver.typedWorldReportForPrime FieldLower.bls12381Modulus lowered 0 comp aliasSpec?)
    | .goldilocks => IO.ofExcept (Driver.typedWorldReportForPrime FieldLower.goldilocksModulus lowered 0 comp aliasSpec?)
  IO.println s!"world ({o.field.label}): tables {world.tables}, library {world.library}, \
    functions {world.functions}, refuses changed bodies and a changed table {world.refuses}"
  unless world.failing.isEmpty do
    IO.println s!"world: lowered functions that differ from the prepared source: {world.failing}"
  let arity := match o.args with
    | some ns => ns.length
    | none =>
      match fir.exports[0]?.bind fir.fun? with
      | some fd => fd.params.length
      | none => 0
  let (shapeOk?, shapeCanonOk?) ← match ← checkRootShape o front arity with
    | .ok r => pure r
    | .error code => return code
  let mut agree := true
  if let some args := o.args then
    let start ← IO.monoMsNow
    let expected := Driver.firRun fir 0 args
    IO.println s!"fir: {reprStr expected} ({(← IO.monoMsNow) - start} ms)"
    if o.skipAiurEval then
      IO.println "aiur: skipped (--skip-aiur-eval)"
      agree := expected matches .ok (some _)
    else
      let start ← IO.monoMsNow
      let actual := match o.field with
        | .bn254 => Driver.typedAiurRunForPrime FieldLower.bn254Modulus firWork lowered exportRep args 0 100000000 comp aliasSpec? bigNatPlan
        | .bls12381 => Driver.typedAiurRunForPrime FieldLower.bls12381Modulus firWork lowered exportRep args 0 100000000 comp aliasSpec? bigNatPlan
        | .goldilocks => Driver.typedAiurRunForPrime FieldLower.goldilocksModulus firWork lowered exportRep args 0 100000000 comp aliasSpec? bigNatPlan
      match actual with
      | .ok (valStr, obs) =>
        IO.println s!"aiur ({o.field.label}): value {valStr}, observation {showObs obs} ({(← IO.monoMsNow) - start} ms)"
      | .error e => IO.println s!"aiur ({o.field.label}): no derivation found: {e} ({(← IO.monoMsNow) - start} ms)"
      agree := match expected, actual with
        | .ok (some a), .ok (_, some b) => a == b
        | _, _ => false
    IO.println s!"agree: {agree}"
  if let some advPath := o.adviceOut then
    match advice? with
    | some adv =>
      let advStart ← IO.monoMsNow
      let advBytes ← IO.ofExcept (Driver.compileAdvicePackageForField o.field adv)
      Aiur.Artifact.write advPath advBytes
      IO.println s!"advice ({o.field.label}): {advPath}, {advBytes.size} bytes, entries {adv.entries} \
        ({(← IO.monoMsNow) - advStart} ms)"
    | none =>
      IO.println s!"advice ({o.field.label}): skipped writing {advPath} (no guesses rewritten)"
  if let some path := o.out then
    unless world.ok do
      IO.eprintln "ixcc-aiur: the world check failed; no package written"
      return 1
    unless agree do
      IO.eprintln "ixcc-aiur: the evaluators do not agree on a value; no package written"
      return 1
    if o.certifiedCompile then
      IO.eprintln "ixcc-aiur: --certified-compile is only supported for --field goldilocks"
      return 1
    if o.autoVectorize || o.vectorizePlan.isSome then
      IO.eprintln "ixcc-aiur: --auto-vectorize / --vectorize-plan is only supported for --field goldilocks"
      return 1
    let groupPlan? ← loadGroupPlan? o.groupPlan
    let kind : CompiledCert.ArtifactKind := if o.execPackage then .execution else .program
    let start ← IO.monoMsNow
    let compiled ← IO.ofExcept (Driver.compileTypedForField o.field lowered 0 sched resolvedGroups
      kind (o.args.getD []) o.degreeBudget o.logBlowup comp aliasSpec?
      o.autoGroup o.autoGroupMaxMembers groupPlan? o.autoGroupPolicy autoGroupProfile)
    let elapsed := (← IO.monoMsNow) - start
    if o.degreeBudget then
      IO.println s!"degree-budget: logBlowup {o.logBlowup}, chosen maxDegree {compiled.chosenMaxDegree}"
    let rootAddr? := front.levels.src.roots[0]?.map Prod.fst
    writePackageAndPin path closureBytes equationsBytes? front.userNames 0 entry
      (o.args.getD []) compiled elapsed o.stats o.certifiedBuild o.constFold
      (rootAddr? := rootAddr?) (shapeOk? := shapeOk?) (shapeCanonOk? := shapeCanonOk?)
      (bigNatProofFragment := o.bigNatProofFragment) (groundCheckOk? := groundCheckOk?)
      (certifiedBindingsAllowlistDigest? := certifiedBindingsAllowlistDigest?)
  else if o.stats then
    let start ← IO.monoMsNow
    let (chips, chosenMaxDeg) ← IO.ofExcept (Driver.typedChipStatsForField o.field lowered 0 sched
      o.degreeBudget o.logBlowup comp aliasSpec?)
    let elapsed := (← IO.monoMsNow) - start
    if o.degreeBudget then
      IO.println s!"degree-budget: logBlowup {o.logBlowup}, chosen maxDegree {chosenMaxDeg}"
    printChipStats chips elapsed
  return 0

/-- Push a little-endian `u64` onto `b` (inverse of `Ix.Cert.MultiStark.FixedTables.readU64`). -/
private def pushU64LE (b : ByteArray) (n : Nat) : ByteArray :=
  (List.range 8).foldl (init := b) fun acc i =>
    acc.push (UInt8.ofNat ((n >>> (8 * i)) % 256))

/-- Serialize an `Ix.Cert.MultiStark.FixedTables.Source` into the canonical little-endian `u64`
byte layout expected by `Ix.Cert.MultiStark.FixedTables.Source.ofBytes`. -/
def encodeFixedSource (s : Ix.Cert.MultiStark.FixedTables.Source) : ByteArray := Id.run do
  let mut b := pushU64LE ByteArray.empty s.tables.size
  for t in s.tables do
    let rows := t.size
    let width := (t.getD 0 #[]).size
    b := pushU64LE b rows
    b := pushU64LE b width
    for row in t do
      for cell in row do
        b := pushU64LE b cell
  b := pushU64LE b s.maps.size
  for (i, o) in s.maps do
    b := pushU64LE b i
    b := pushU64LE b o
  return b

private def parsePinDigest32? (j : Lean.Json) (field : String) : Option ByteArray :=
  match j.getObjValAs? String field with
  | .ok hex => (parseBlake3Hex32 field hex).toOption
  | .error _ => none

private def digestBytesToHex (b : ByteArray) : String :=
  if b.size = 32 || b.size = 64 then
    let hexDigit (n : Nat) : Char :=
      if n < 10 then Char.ofNat ('0'.toNat + n) else Char.ofNat ('a'.toNat + (n - 10))
    b.data.foldl (fun acc byte =>
      acc.push (hexDigit (byte.toNat / 16)) |>.push (hexDigit (byte.toNat % 16))) ""
  else s!"<len={b.size}>"

/-! ### Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512`, `mla=4, lfp=8`) Key Builder for `verify-ixvm-pin` -/

private def v7PinParams : Ix.Cert.V7.V7Params := Ix.Cert.V7.innerLb3Arity16Params

private def v7PinExtDegree : Nat := Ix.Cert.V7.ExtDegree.fp5.degree

private def v7PinMinHeight : Nat :=
  if v7PinParams.logFinalPolyLen > 0 then 1 <<< (v7PinParams.logFinalPolyLen + 1) else 1

private def v7NumPublics : Nat := 20

private def v7Stage2Width (c : Cryptix.CertiFRI.P3.Wire.KeyCircuit) : Nat :=
  c.lookupGroups * v7PinExtDegree

private def v7ConstraintCount (c : Cryptix.CertiFRI.P3.Wire.KeyCircuit) : Nat :=
  c.graph.zeros.size + c.lookupGroups * v7PinExtDegree

private def v7NodeBoundsOk (c : Cryptix.CertiFRI.P3.Wire.KeyCircuit) : Bool :=
  let s2w := v7Stage2Width c
  c.graph.nodes.all fun nd =>
    match nd with
    | .pub i => decide (i < v7NumPublics)
    | .var col =>
      let w := match col.source with
        | .preprocessed => c.preprocessedWidth
        | .main => c.mainWidth
        | .stage2 => s2w
      decide (col.index < w)
    | _ => true

private def v7ValidateCircuit (logBlowup : Nat)
    (c : Cryptix.CertiFRI.P3.Wire.KeyCircuit) : Option Nat := do
  if c.mainWidth == 0 then none
  let h := c.preprocessedHeight
  if h == 0 then
    if c.preprocessedWidth != 0 then none
  else if h &&& (h - 1) != 0 then none
  if !(1 ≤ c.lookupGroupSize && c.lookupGroupSize ≤ Cryptix.CertiFRI.P3.Wire.maxLookupGroup) then none
  if !(c.lookupPrefixLen ≤ c.graph.nodes.size) then none
  let degrees ← Cryptix.CertiFRI.P3.Wire.recomputeDegrees? c.graph.nodes
  if !v7NodeBoundsOk c then none
  if !c.graph.zeros.all (· < c.graph.nodes.size) then none
  if !c.graph.lookups.all (fun l =>
      (Cryptix.CertiFRI.P3.Wire.lookupRoots l).all (· < c.lookupPrefixLen)) then none
  if !c.contextsOk then none
  let userMax := c.graph.zeros.foldl (fun acc z => max acc (degrees.getD z 0)) 0
  if max userMax (c.lookupDegree degrees) != c.maxConstraintDegree then none
  if !decide (c.quotientDegree ≤ 2 ^ logBlowup) then none
  some userMax

private def v7VkDigestPreimage (circuits : Array Cryptix.CertiFRI.P3.Wire.KeyCircuit)
    (userMax : Array Nat) : ByteArray :=
  let openW := Cryptix.CertiFRI.P3.Wire.encU64
  let bytes : List UInt8 :=
    openW v7PinExtDegree ++ Cryptix.CertiFRI.P3.Wire.encU8 1 ++ openW 3 ++ openW circuits.size
      ++ (circuits.toList.zipIdx.flatMap fun (c, i) =>
        openW c.mainWidth ++ openW c.preprocessedWidth ++ openW c.preprocessedHeight
          ++ openW c.graph.lookups.size ++ openW (v7Stage2Width c) ++ openW v7NumPublics
          ++ openW c.lookupGroupSize ++ openW (v7ConstraintCount c) ++ openW c.maxConstraintDegree
          ++ openW c.lookupPrefixLen ++ Cryptix.CertiFRI.P3.Wire.encU32 (userMax.getD i 0)
          ++ openW c.graph.nodes.size
          ++ (c.graph.nodes.toList.flatMap fun
            | .const a => Cryptix.CertiFRI.P3.Wire.encU8 0 ++ Cryptix.CertiFRI.P3.Wire.encFelt a
            | .var col =>
              Cryptix.CertiFRI.P3.Wire.encU8 1
                ++ Cryptix.CertiFRI.P3.Wire.encU8 (Cryptix.CertiFRI.P3.Wire.sourceCode col.source)
                ++ Cryptix.CertiFRI.P3.Wire.encU8 (if col.next then 1 else 0)
                ++ Cryptix.CertiFRI.P3.Wire.encU32 col.index
            | .pub idx =>
              Cryptix.CertiFRI.P3.Wire.encU8 2 ++ Cryptix.CertiFRI.P3.Wire.encU32 idx
            | .isFirstRow => Cryptix.CertiFRI.P3.Wire.encU8 3
            | .isLastRow => Cryptix.CertiFRI.P3.Wire.encU8 4
            | .isTransition => Cryptix.CertiFRI.P3.Wire.encU8 5
            | .add a b =>
              Cryptix.CertiFRI.P3.Wire.encU8 6
                ++ Cryptix.CertiFRI.P3.Wire.encU32 a ++ Cryptix.CertiFRI.P3.Wire.encU32 b
            | .sub a b =>
              Cryptix.CertiFRI.P3.Wire.encU8 7
                ++ Cryptix.CertiFRI.P3.Wire.encU32 a ++ Cryptix.CertiFRI.P3.Wire.encU32 b
            | .mul a b =>
              Cryptix.CertiFRI.P3.Wire.encU8 8
                ++ Cryptix.CertiFRI.P3.Wire.encU32 a ++ Cryptix.CertiFRI.P3.Wire.encU32 b
            | .neg a =>
              Cryptix.CertiFRI.P3.Wire.encU8 9 ++ Cryptix.CertiFRI.P3.Wire.encU32 a)
          ++ openW c.graph.zeros.size
          ++ Cryptix.CertiFRI.P3.Wire.encMany Cryptix.CertiFRI.P3.Wire.encU32 c.graph.zeros
          ++ openW c.graph.lookups.size
          ++ (c.graph.lookups.toList.flatMap fun l =>
            Cryptix.CertiFRI.P3.Wire.encU32 l.multiplicity
              ++ openW l.args.size
              ++ Cryptix.CertiFRI.P3.Wire.encMany Cryptix.CertiFRI.P3.Wire.encU32 l.args))
  ⟨bytes.toArray⟩

private def v7KeyCircuitToCircuit (c : Cryptix.CertiFRI.P3.Wire.KeyCircuit) :
    Cryptix.CertiFRI.Stark.Circuit Cryptix.CertiFRI.P3.Goldilocks where
  graph := c.graph
  mainWidth := c.mainWidth
  preprocessedWidth := c.preprocessedWidth
  preprocessedHeight := c.preprocessedHeight
  stage2Width := v7Stage2Width c
  lookupGroupSize := c.lookupGroupSize
  constraintCount := v7ConstraintCount c
  maxConstraintDegree := c.maxConstraintDegree

private def encodeV7KeyBytes (p : Ix.Cert.V7.V7Params)
    (vkDigest64 : Cryptix.CertiFRI.P3.Digest64)
    (circuits : Array Cryptix.CertiFRI.P3.Wire.KeyCircuit)
    (prepCommit : Option Cryptix.CertiFRI.P3.Digest64)
    (prepIndices : Array (Option Nat)) : ByteArray :=
  let encU16 := Cryptix.CertiFRI.P3.Wire.encU16
  let commitBytes : List UInt8 :=
    match prepCommit with
    | none => Cryptix.CertiFRI.P3.Wire.encU8 0
    | some root => Cryptix.CertiFRI.P3.Wire.encU8 1 ++ encU16 1 ++ root.toBytes.data.toList
  let bytes : List UInt8 :=
    encU16 8 ++ encU16 v7PinExtDegree ++ encU16 1
      ++ vkDigest64.toBytes.data.toList
      ++ encU16 p.logBlowup ++ encU16 p.capHeight ++ encU16 p.logFinalPolyLen
      ++ encU16 p.maxLogArity ++ encU16 p.numQueries ++ encU16 p.commitPowBits
      ++ encU16 p.queryPowBits ++ encU16 1
      ++ encU16 circuits.size
      ++ Cryptix.CertiFRI.P3.Wire.encMany Cryptix.CertiFRI.P3.Wire.encKeyCircuit circuits
      ++ commitBytes
      ++ Cryptix.CertiFRI.P3.Wire.encMany Cryptix.CertiFRI.P3.Wire.encPrepIndex prepIndices
  ⟨bytes.toArray⟩

private structure FormalKeysIxvmCPins where
  pkgBlake3Hex : Option String := none
  vkBlake3Hex : Option String := none
  vkB2m16Hex : Option String := none
  vkDigest64Hex : Option String := none

private def parseFormalKeysIxvmC (text : String) : FormalKeysIxvmCPins := Id.run do
  let mut res : FormalKeysIxvmCPins := {}
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty || line.startsWith "#" then continue
    match line.splitOn " " with
    | ["ixvm-c", pkgHex, vkHex, _] =>
      res := { res with pkgBlake3Hex := some pkgHex, vkBlake3Hex := some vkHex }
    | ["vk-b2m16", "ixvm-c", b2m16Hex] =>
      res := { res with vkB2m16Hex := some b2m16Hex }
    | ["vk-b2m16", "ixvm-c-vk64", vk64Hex] =>
      res := { res with vkDigest64Hex := some vk64Hex }
    | _ => pure ()
  return res

private def buildFormalV7KeyOfPerChip
    {source : Aiur.Generic.Source Ix.Cert.MultiStark.Fp} {entry : String}
    {id : String → Except String Nat}
    (pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip source entry id)
    (ex : Aiur.Execution.Export Ix.Cert.MultiStark.Fp)
    (entryIdx : Nat) :
    Except String (ByteArray × Ix.Cert.MultiStark.V7PureVerifier.DecodedV7Key × Bool) := do
  let bc := Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex
  let callableId := Ix.Cert.MultiStark.FormalKey.callableIndexOf bc
  unless callableId entry == entryIdx do
    throw s!"{entry} is not callable {entryIdx}"
  let fixedMaps ← Ix.Cert.MultiStark.FormalKey.fixedMapsOf bc
  let romWidths := Ix.Cert.MultiStark.FormalKey.romWidthsOfPlan bc pc.plan
  let functions := Aiur.MultiStarkSpec.lowerPlanFunctionsOrdered callableId pc.plan
  let fixedRaw :=
    Aiur.MultiStarkSpec.lowerFixedTables (F := Ix.Cert.MultiStark.Fp) fixedMaps v7PinParams.logBlowup
  let fixed := fixedRaw.map fun c =>
    if c.preprocessed.height == 0 then c
    else
      let h := max c.preprocessed.height v7PinMinHeight
      { c with
        preprocessed := { c.preprocessed with height := h }
        lookupGroupSize :=
          if Aiur.MultiStarkSpec.pairLookups c.mainWidth h v7PinParams.logBlowup then 2 else 1 }
  let roms := Aiur.MultiStarkSpec.lowerRomCircuitsWithLayout
    (F := Ix.Cert.MultiStark.Fp) romWidths true .vectorized
  let inputs := functions ++ fixed ++ roms
  let csList ← Ix.Cert.MultiStark.KeyGraph.keyCircuitsOf Ix.Cert.MultiStark.FormalKey.toFelt
    v7PinParams.logBlowup v7PinExtDegree inputs
  let circuits := csList.toArray
  unless circuits.size > 0 && circuits.size < 65536 && circuits.all (·.wireOk) do
    throw "v7 key circuits fail wire limits"
  let some userMax := circuits.mapM (v7ValidateCircuit v7PinParams.logBlowup)
    | throw "v7 key circuit fails v7ValidateCircuit"
  let fixedTablesOk :=
    Ix.Cert.MultiStark.FormalKey.fixedTablesCheck bc
      (Aiur.Optimized.Depth.system pc.cert.cfg pc.cert.prepared.system) callableId
  let romBase := functions.length + fixed.length
  let planStaticOk :=
    decide (Aiur.Tiling.Grouped.circuitNames pc.plan).Nodup &&
    decide romWidths.Nodup &&
    romWidths.all (fun w => decide (w < 2 ^ 63)) &&
    (Aiur.Tiling.Grouped.allChips pc.plan).all
      (fun c => c.memory.all fun m => decide (m.value.words.length < 2 ^ 63)) &&
    (Aiur.Tiling.Grouped.allChips pc.plan).all Aiur.Tiling.Bridge.checkChipEnables &&
    (List.range romWidths.length).all fun j =>
      decide (Aiur.MultiStarkBridge.romLayoutLanes .vectorized (romWidths.getD j 0) ≤
        Ix.Cert.MultiStark.Pinned.keyCircuitRowWeight (circuits.getD (romBase + j) default))
  unless planStaticOk && fixedTablesOk do
    throw "v7 key fails planStaticOk or fixedTablesCheck"
  let prepIndices := Ix.Cert.MultiStark.FormalKey.prepIndices circuits
  unless prepIndices.any Option.isSome do
    throw "v7 key commits to no fixed traces"
  let vkDigest64 :=
    Cryptix.CertiFRI.P3.V7.Blake2bDomain.v7VerifyingKey.hashBytes
      (v7VkDigestPreimage circuits userMax)
  let fri : Cryptix.CertiFRI.FriParams := {
    logBlowup := v7PinParams.logBlowup
    logFinalPolyLen := v7PinParams.logFinalPolyLen
    maxLogArity := v7PinParams.maxLogArity
    numQueries := v7PinParams.numQueries
    commitPowBits := v7PinParams.commitPowBits
    queryPowBits := v7PinParams.queryPowBits
  }
  let sys0 : Cryptix.CertiFRI.Stark.System Cryptix.CertiFRI.P3.Goldilocks
      Cryptix.CertiFRI.P3.Digest64 := {
    circuits := circuits.map v7KeyCircuitToCircuit
    preprocessedCommit := some default
    preprocessedIndices := prepIndices
    fri
    maxLogDegree := Cryptix.CertiFRI.P3.Wire.twoAdicity - v7PinParams.logBlowup
  }
  let fixedSrc := Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val bc
  let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys0 (fixedSrc.fixedTables v7PinMinHeight)
  let fixedTraceOk := Ix.Cert.MultiStark.FixedTables.fixedTraceOkExec sys0 T
  unless fixedTraceOk do
    throw "v7 fixed trace shape check failed"
  let prepRoot :=
    Cryptix.CertiFRI.P3.FixedKeygen.fixedRootWith
      Cryptix.Merkle.Blake2b8Way.v7BaseHasher sys0 T
  let vkBytes := encodeV7KeyBytes v7PinParams vkDigest64 circuits (some prepRoot) prepIndices
  let some decoded := Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkBytes
    | throw "encoded v7 key failed decodeV7Key roundtrip"
  let rootMatches := decoded.sys.preprocessedCommit == some prepRoot
  pure (vkBytes, decoded, fixedTraceOk && rootMatches)

/-- **`IX-3` Per-Artifact Pure Protocol `v7` Theorem-Hypothesis Evaluator (`--verify-pin` / `verify-ixvm-pin`)**:
Loads the compiled `.ixa` package and `.pin.json` (plus optional `--vk-file` / `--vk-blake3`),
constructs the certified per-chip `ProgramBridge.CompiledCertOfPerChip` over the linked program
with `Driver.resolveCertifiedGroupsIO` + `l.prepared.exportExecutionFromInlined`, derives the
Pure Protocol `v7` (`Fp^5` + `BLAKE2b-512`, layout 8, `lb=3, mla=4, lfp=8, q=187, qpow=28`)
verifying key, validates it against `tools/formal-aiur.keys` / `tools/ixvm-c.pin.json` and
`KeyValidate.validateV7KeyHeader` + `V7PureVerifier.decodeV7Key`, prints `true`/`false` for each
check, and returns exit code `0` iff ALL checks pass. -/
def verifyIxvmPinIO (o : Options) (linked : Driver.TypedLinked)
    (sched : Schedule.CircuitSchedule) (pkgPath : String) : IO UInt32 := do
  let pinPath := o.pinJson.getD s!"{pkgPath}.pin.json"
  let packageBytes ← IO.FS.readBinFile pkgPath
  let pinText ← IO.FS.readFile pinPath
  let pinJson ← IO.ofExcept (Lean.Json.parse pinText)
  let pinnedPkgDigest? := parsePinDigest32? pinJson "package_blake3"
  let formalKeysPins := parseFormalKeysIxvmC Ix.FormalAiurKeys.text
  let formalKeysPkgDigest? :=
    formalKeysPins.pkgBlake3Hex.bind fun h => (parseBlake3Hex32 "formal-aiur.keys" h).toOption
  let formalKeysVkDigest? :=
    formalKeysPins.vkBlake3Hex.bind fun h => (parseBlake3Hex32 "formal-aiur.keys" h).toOption
  let matchesCommittedIxvmCPkg :=
    match pinnedPkgDigest?, formalKeysPkgDigest? with
    | some p, some f => p.data == f.data
    | _, _ => false
  let pinnedVkDigest? :=
    match o.vkBlake3 with
    | some b => some b
    | none =>
      match parsePinDigest32? pinJson "vk_blake3" with
      | some b => some b
      | none => if matchesCommittedIxvmCPkg then formalKeysVkDigest? else none
  let entry := (pinJson.getObjValAs? String "entry").toOption.getD linked.entry
  let entryIdx := (pinJson.getObjValAs? Nat "entry_index").toOption.getD 0
  let inlineFuse := (pinJson.getObjValAs? Bool "inline_fuse").toOption.getD o.inlineFuse
  let constFold := (pinJson.getObjValAs? Bool "const_fold").toOption.getD o.constFold
  let fuelEraseMin := (pinJson.getObjValAs? Nat "fuel_erase_min").toOption.getD o.fuelEraseMin
  let rowCap := (pinJson.getObjValAs? Nat "row_cap").toOption.getD
    (o.rowCap.getD CertifiedBuild.goldilocksMaxRowCap)
  let bindSlope := (pinJson.getObjValAs? Nat "bind_slope").toOption.getD 63
  let bindSlack := (pinJson.getObjValAs? Nat "bind_slack").toOption.getD 256
  let firLow : IxCC.Fir.Program :=
    if o.paramsEntry then { linked.firWork with exports := [] } else linked.firWork
  let ptrSlope := (pinJson.getObjValAs? Nat "ptr_slope").toOption.getD
    (CertifiedBuild.activePtrEqSlope firLow linked.lowered.cert linked.resolvedSched linked.bigNatPlan)
  let ptrSlack := (pinJson.getObjValAs? Nat "ptr_slack").toOption.getD
    (CertifiedBuild.activePtrEqSlack firLow linked.lowered.cert linked.resolvedSched linked.bigNatPlan)
  let u32D := (pinJson.getObjValAs? Nat "u32_d").toOption.getD
    (if inlineFuse then InlineFuseDriverBridge.u32SpecDepth else 0)
  let entryMatchesLinked := entry == linked.entry && linked.prepared.entries == [linked.entry]
  -- Mirror `Driver.compileTypedPackageCertifiedIO`'s `.ixa` degree-budget config so
  -- `checkCompiledIxVMPackageBytesPerChip` replays the exact shipped `.ixa` bytes; the
  -- verifying key constructed below is strictly Pure Protocol `v7` (`Fp^5`, `mla=4, lfp=8`).
  -- The pre-rotation committed `ixvm-c.ixa` (`05a6e56e...`) was compiled with historical
  -- `v6ExtDegree = 3`; all newly compiled v7 packages default to `o.degreeExtDegree`
  -- (`v7ExtDegree = 5`), and explicit `--degree-ext-degree` always takes precedence.
  let actualPkgDigest := (Blake3.Pure.hash packageBytes).val
  let legacyV6IxvmCDigestHex :=
    "05a6e56e99fec9b8377c46354ef05c7db4c20cc98d01f8464d23c345984b39b1"
  let replayExtDegree :=
    if o.degreeExtDegreeExplicit then o.degreeExtDegree
    else if digestBytesToHex actualPkgDigest == legacyV6IxvmCDigestHex then
      Aiur.Optimized.DegreeBudget.v6ExtDegree
    else
      o.degreeExtDegree
  let pCfg : Ix.Cert.ProgramBridge.PerChipConfig := {
    config := sched.aiurConfig
    perChipDegreeBudget := true
    logBlowup := o.logBlowup
    extDegree := replayExtDegree
    isZk := false
  }
  let source := linked.prepared.environment.source
  let specialized ← IO.ofExcept (Aiur.Generic.specialize source [entry])
  let inlined ← IO.ofExcept
    (Aiur.Inlining.prepareChecked specialized.program specialized.valid.1
      specialized.inlineNames [entry])
  let hcpRes := Aiur.Trace.compileAndReplayParProgram inlined.program inlined.valid.1 [entry]
    pCfg.config pCfg.perChipDegreeBudget pCfg.logBlowup pCfg.extDegree pCfg.isZk
  match hcp : hcpRes with
  | .error err =>
    IO.eprintln s!"ixcc-aiur: verify-pin per-chip compile failed: {err}"
    return 1
  | .ok cp =>
    let hvalid := (Aiur.Trace.compileAndReplayParProgram_valid hcp).2
    let compiled : Aiur.Optimized.GenericArtifact specialized :=
      ⟨inlined, cp.artifact, cp.artifact.config, hvalid⟩
    let ex ← IO.ofExcept (linked.prepared.exportExecutionFromInlined inlined.program inlined.valid.1)
    let physical ← IO.ofExcept (Aiur.Optimized.Physical.prepare cp.artifact)
    let groupPlan? ← loadGroupPlan? o.groupPlan
    let autoGroupProfile ← loadAutoGroupProfile o
    let (finalGroups, _) ← Driver.resolveCertifiedGroupsIO linked sched cp.artifact physical
      o.autoGroup o.autoGroupMaxMembers groupPlan? {} o.autoGroupDense o.autoGroupColdRows
      o.autoGroupPolicy autoGroupProfile (quiet := true)
    let ⟨id, cert⟩ ← IO.ofExcept
      (Ix.Cert.ProgramBridge.buildFromCompiled specialized compiled finalGroups ex)
    let pc : Ix.Cert.ProgramBridge.CompiledCertOfPerChip source entry id :=
      { cert, replays := cp.replays, maxChosenDegree := cp.maxChosenDegree }
    let bc := Ix.Cert.ProgramBridge.certBytecodeOf pc.cert ex
    let pkgDigestMatchesPin :=
      match pinnedPkgDigest? with
      | some d => actualPkgDigest.data == d.data
      | none => false
    let packageBytesPerChipOk :=
      Ix.Cert.ProgramBridge.checkCompiledIxVMPackageBytesPerChip pc ex packageBytes
    let rootChecksFields16Ok :=
      IxCCAiur.IxVM.CompiledChain.rootChecksFields16B pc.cert
        (Ix.Cert.IxVMBridge.callableIndexFast bc) entryIdx
    let fnCount := pc.cert.compiled.inlined.program.functions.length
    let maxExpand := pc.cert.compiled.inlined.maxExpandDepth
    let hDepthCapOk :=
      CertifiedBuild.checkGroupedCallDepthCap rowCap fnCount maxExpand inlineFuse u32D
    let effRomDepth :=
      IxCCAiur.IxVM.CompiledVerifyBridge.effectiveRomDepthBound
        pc.cert.compiled.system pc.cert.specialized.program.enums ptrSlope rowCap
    let hHfuelOk :=
      CertifiedBuild.checkStaticHfuelParametric inlineFuse rowCap fuelEraseMin
        fnCount maxExpand bindSlope bindSlack ptrSlope ptrSlack effRomDepth u32D constFold
    match buildFormalV7KeyOfPerChip pc ex entryIdx with
    | .error err =>
      IO.println s!"entry_matches_linked: {entryMatchesLinked}"
      IO.println s!"package_bytes_per_chip_ok: {packageBytesPerChipOk}"
      IO.println s!"pkg_blake3_matches_pin: {pkgDigestMatchesPin}"
      IO.println s!"root_checks_fields16_ok: {rootChecksFields16Ok}"
      IO.println s!"h_depth_cap_ok: {hDepthCapOk}"
      IO.println s!"h_hfuel_ok: {hHfuelOk}"
      IO.println s!"formal_v7_key_ok: false ({err})"
      IO.println "verify_ixvm_pin_all_ok: false"
      return 1
    | .ok (vkBytesLean, decodedLean, fixedTraceOkBool) =>
      let vkBytes ←
        match o.vkFile with
        | some vkPath => IO.FS.readBinFile vkPath
        | none => pure vkBytesLean
      let leanVkDigest := (Blake3.Pure.hash vkBytesLean).val
      let actualVkDigest := (Blake3.Pure.hash vkBytes).val
      let leanVkB2m16 := (IxCC.Crypto.B2M16.AddressV1.b2m16Pure vkBytesLean).hash
      let actualVkB2m16 := (IxCC.Crypto.B2M16.AddressV1.b2m16Pure vkBytes).hash
      let vkDigestMatchesPin :=
        match pinnedVkDigest? with
        | some d => leanVkDigest.data == d.data && actualVkDigest.data == d.data
        | none => false
      let vkB2m16MatchesPin :=
        if matchesCommittedIxvmCPkg then
          match formalKeysPins.vkB2m16Hex, formalKeysPins.vkDigest64Hex with
          | some expB2m16, some expVk64 =>
            digestBytesToHex leanVkB2m16 == expB2m16 &&
            digestBytesToHex actualVkB2m16 == expB2m16 &&
            digestBytesToHex decodedLean.vkDigest64.toBytes == expVk64
          | _, _ => false
        else
          leanVkB2m16.data == actualVkB2m16.data
      let v7HeaderValid :=
        (Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytes false).isOk &&
        (Ix.Cert.V7.KeyValidate.validateV7KeyHeader vkBytesLean false).isOk
      let (decodeV7KeyOk, v7Sys?) :=
        match Ix.Cert.MultiStark.V7PureVerifier.decodeV7Key vkBytes with
        | some decoded =>
          let exactMatch :=
            vkBytes.data == vkBytesLean.data &&
            decoded.vkDigest64 == decodedLean.vkDigest64 &&
            decoded.sys.preprocessedCommit == decodedLean.sys.preprocessedCommit
          (exactMatch, some decoded.sys)
        | none => (false, none)
      let v7TensorKeyOk :=
        match v7Sys? with
        | some sys => Ix.Cert.MultiStark.KeyBounds.tensorKeyOk sys v7PinExtDegree
        | none => false
      let v7ParamsFromKey? : Option Ix.Cert.V7.V7Params :=
        v7Sys?.map fun sys => {
          logBlowup := sys.fri.logBlowup
          numQueries := sys.fri.numQueries
          commitPowBits := sys.fri.commitPowBits
          queryPowBits := sys.fri.queryPowBits
          maxLogArity := sys.fri.maxLogArity
          logFinalPolyLen := sys.fri.logFinalPolyLen
          capHeight := 0
        }
      let v7Cdhz25FloorOk :=
        match v7ParamsFromKey? with
        | some p => Ix.Cert.V7.meetsCdhz25Floor p
        | none => false
      let logBlowupEq3 := decodedLean.sys.fri.logBlowup == 3
      let maxLogArityEq4 := decodedLean.sys.fri.maxLogArity == 4
      let logFinalPolyLenEq8 := decodedLean.sys.fri.logFinalPolyLen == 8
      let numQueriesGe187 := decide (187 ≤ decodedLean.sys.fri.numQueries)
      let queryPowBitsEq28 := decodedLean.sys.fri.queryPowBits == 28
      let allOk :=
        entryMatchesLinked &&
        pkgDigestMatchesPin &&
        vkDigestMatchesPin &&
        vkB2m16MatchesPin &&
        v7HeaderValid &&
        decodeV7KeyOk &&
        packageBytesPerChipOk &&
        rootChecksFields16Ok &&
        v7TensorKeyOk &&
        v7Cdhz25FloorOk &&
        fixedTraceOkBool &&
        logBlowupEq3 &&
        maxLogArityEq4 &&
        logFinalPolyLenEq8 &&
        numQueriesGe187 &&
        queryPowBitsEq28 &&
        hDepthCapOk &&
        hHfuelOk
      IO.println "protocol_version: v7"
      IO.println s!"actual_pkg_blake3: {digestBytesToHex actualPkgDigest}"
      IO.println s!"lean_vk_blake3: {digestBytesToHex leanVkDigest}"
      IO.println s!"lean_vk_b2m16: {digestBytesToHex leanVkB2m16}"
      IO.println s!"lean_vk_digest64: {digestBytesToHex decodedLean.vkDigest64.toBytes}"
      IO.println s!"entry_matches_linked: {entryMatchesLinked}"
      IO.println s!"formal_v7_key_ok: true"
      IO.println s!"vk_blake3_matches_pin: {vkDigestMatchesPin}"
      IO.println s!"vk_b2m16_matches_pin: {vkB2m16MatchesPin}"
      IO.println s!"pkg_blake3_matches_pin: {pkgDigestMatchesPin}"
      IO.println s!"v7_header_valid: {v7HeaderValid}"
      IO.println s!"decode_v7_key_ok: {decodeV7KeyOk}"
      IO.println s!"package_bytes_per_chip_ok: {packageBytesPerChipOk}"
      IO.println s!"root_checks_fields16_ok: {rootChecksFields16Ok}"
      IO.println s!"v7_tensor_key_ok: {v7TensorKeyOk}"
      IO.println s!"v7_cdhz25_floor_ok: {v7Cdhz25FloorOk}"
      IO.println s!"fixed_trace_ok: {fixedTraceOkBool}"
      IO.println s!"log_blowup_eq_3: {logBlowupEq3}"
      IO.println s!"max_log_arity_eq_4: {maxLogArityEq4}"
      IO.println s!"log_final_poly_len_eq_8: {logFinalPolyLenEq8}"
      IO.println s!"num_queries_ge_187: {numQueriesGe187}"
      IO.println s!"query_pow_bits_eq_28: {queryPowBitsEq28}"
      IO.println s!"h_depth_cap_ok: {hDepthCapOk}"
      IO.println s!"h_hfuel_ok: {hHfuelOk}"
      IO.println s!"verify_ixvm_pin_all_ok: {allOk}"
      return if allOk then 0 else 1

@[noinline]
private def logLinkedStatsIO (o : Options) (front : Driver.Front)
    (sched : Schedule.CircuitSchedule) (linked : Driver.TypedLinked) (start : Nat) : IO (Option UInt32) := do
  if o.bigNatProofFragment then
    IO.println "big-nat: checked whole-program proof fragment"
  if o.fuelErase then
    let diagSuffix := if linked.fuelErase.diag.isEmpty then "" else s!" [{linked.fuelErase.diag}]"
    IO.println s!"fuel-erase: erased {linked.fuelErase.erasedCount} (peel {linked.fuelErase.peelCount}, \
      pass {linked.fuelErase.passCount}, exact2Pow39 {linked.fuelErase.exact2Pow39}, \
      extRejects {linked.fuelErase.extRejects.length}, memRejects {linked.fuelErase.memRejects.length}){diagSuffix}"
    if o.preset? == some "ixvm" && !CertifiedBuild.checkFuelEraseNoExtRejects linked then
      IO.eprintln s!"ixcc-aiur: --preset ixvm failed closed on FuelErase rejects (extRejects={linked.fuelErase.extRejects.length}: {linked.fuelErase.extRejects}, memRejects={linked.fuelErase.memRejects.length}: {linked.fuelErase.memRejects}); no package written"
      return some 1
  unless linked.shapeDiag.isEmpty do
    IO.println s!"poly-shape: {linked.shapeDiag}"
  if linked.deadFieldsErased > 0 then
    IO.println s!"dead-field-erase: erased {linked.deadFieldsErased} fields"
  if linked.deadJpsErased > 0 then
    IO.println s!"dead-jp-erase: erased {linked.deadJpsErased} join points"
  if linked.splitFastpathArms > 0 then
    IO.println s!"split-fastpath: outlined {linked.splitFastpathArms} cold arms"
  unless linked.bigNatPlan.isEmpty do
    let bigFuns := linked.bigNatPlan.bigVars.fold (init := ({} : Std.HashSet Nat)) fun s (fid, _) => s.insert fid
    IO.println s!"big-nat: upgraded {linked.bigNatPlan.bigVars.size} vars across {bigFuns.size} fns, \
      {linked.bigNatPlan.bigRets.size} rets, {linked.bigNatPlan.bigDataFields.size} data fields"
  let ptrEqWraps := (linked.lowered.program.functions.filter (·.name.endsWith "_slow")).length
  if ptrEqWraps > 0 || o.certifiedBuild then
    IO.println s!"ptr-eq: wrapped {ptrEqWraps} reflexive equality functions ({CertifiedBuild.formatPtrEqWraps linked.ptrEqWrapFns})"
  if o.constFold || o.certifiedBuild then
    IO.println s!"const-fold: enabled={o.constFold}, changedFns={linked.constFoldChangedFns.length} ({linked.constFoldChangedFns.take 12})"
  let nonInlCount := (linked.lowered.program.functions.filter (!·.isInline)).length
  let preFns := (linked.loweredPreFuse?.getD linked.lowered).program.functions
  let preJp := preFns.filter fun f => f.name.startsWith "j"
  let preJpInl := (preJp.filter (·.isInline)).length
  let postJpNonInl := (linked.lowered.program.functions.filter fun f =>
    f.name.startsWith "j" && !f.isInline).length
  let peLabel := if o.partialEval then (if o.partialEvalTargeted then "targeted" else "true") else "false"
  IO.println s!"lowered (typed, field {o.field.label}, inline-fuse {o.inlineFuse}, \
    partial-eval {peLabel}, field-lower {o.fieldLower}, guesses {o.enableGuesses}, \
    assert-ok {o.assertOk}, emulate-gl {o.emulateGoldilocks}, blake3 {o.linkBlake3}, \
    witness-io {o.witnessIO}, tier {reprStr linked.lowered.tier}, \
    fir-shapes {linked.shapeAccepted}, ret {reprStr linked.exportRep}): \
    {linked.lowered.program.functions.length} functions ({nonInlCount} non-inline), \
    entry {linked.entry} ({(← IO.monoMsNow) - start} ms)"
  IO.println s!"jp-inline: preFuse j*={preJp.length} (inline={preJpInl}, non-inline={preJp.length - preJpInl}), \
    postFuse non-inline j*={postJpNonInl}, inlineMaxNodes={sched.inlineMaxNodes}"
  if let some dumpPath ← IO.getEnv "IXCC_DUMP_FIR_DIAG" then
    let addrToName : Std.HashMap Ixon.Address String :=
      match IxCC.Src.AutoHints.extractNamedMap front.input.env with
      | .ok nmMap => nmMap.fold (init := {}) fun m nm a => m.insert a nm
      | .error _ => {}
    let mut lines : Array String := #["fid\taddr\tlean_name\tgroup\tparams\twork_size\tin_line\tgkey"]
    for ((fid, fd) : Fir.FunId × Fir.Fun) in linked.firWork.funList do
      let grp := (linked.resolvedSched.forFun fid (Driver.funGroupAddress? front.levels.src fd)).group.getD "-"
      let (addrHex, leanNm) := match Driver.funGroupAddress? front.levels.src fd with
        | some a => (toString a, addrToName.getD a "-")
        | none => ("-", "-")
      let isInl := TypedRep.shouldInlineFun linked.firWork linked.resolvedSched fid fd
      lines := lines.push s!"f{fid}\t{addrHex}\t{leanNm}\t{grp}\t{fd.params.length}\t{fd.body.size}\t{isInl}\t{reprStr fd.key}"
    IO.FS.writeFile dumpPath ("\n".intercalate lines.toList ++ "\n")
    IO.println s!"fir-diag: wrote {lines.size - 1} fns to {dumpPath}"
  return none

@[noinline]
private def runCutoverChecksIO (o : Options) (front : Driver.Front) (linked : Driver.TypedLinked)
    (certifiedAllowlist : CertifiedBindings23.CertifiedBindingAllowlist) : IO (Option UInt32) := do
  let certRep? : Option CertifiedBuild.CertifiedCutoverReport :=
    if (o.certifiedBuild && o.paramsEntry) || (!o.certifiedBuild && (o.witnessIO || o.linkBlake3 || o.paramsEntry)) then
      let expectedRoot := CertifiedBuild.resolveCertifiedCutoverRoot o.root
      some (CertifiedBuild.evaluateCertifiedCutoverChecks linked o.fuelEraseMin o.inlineFuse 0 (some front)
        (if o.certifiedBuild then some certifiedAllowlist else none) expectedRoot
        o.constFold true true o.streamElim o.expectedRootAddress)
    else none
  if let some cut := certRep? then
    let cr := cut.base
    IO.println s!"certified-checks: mandatoryOk={cut.mandatoryOk}, strictOk={cut.strictOk}, noConstFold={cr.noConstFold} \
      (changed={cr.constFoldChangedCount}), fuelErase={cr.fuelEraseOk}, \
      deadFieldErase={cr.deadFieldEraseOk}, checkClone={cr.polyCloneOk}, \
      checkSplit={cr.splitProgramOk}, bigCore={cr.bigCoreOk}, \
      typedWorld={cr.typedWorldFinalOk} (raw={cr.rawTypedWorldOk}, unfusedBig={cut.unfusedBigLoweredWorldOk}), \
      runTierEq={cr.runTierEqOk}, runSub={cr.runSubOk}, \
      kernelPrimWorld={cr.kernelPrimWorldOk}, emptyBindings={cr.emptyBindingsOk}, \
      p4Root={cr.p4RootOk}, skipNonProg={cr.skipNonProgOk}, skipNonIxVMIO={cr.skipNonIxVMIOOk}, \
      noCallsToSkip={cr.noCallsToSkipOk}, typedTier(lpRun)={cr.typedTierPreFuseOk}, \
      inlineFuseSideCond(lpRun)={cr.inlineFuseSideCondOk}, \
      prunedFns={cr.prunedFnsOk}, onlyPruned={cr.onlyPrunedOk}, \
      noDollarCalls={cr.noDollarCallsOk}, progNonGeneric={cr.progNonGenericOk}, \
      noDollarMaps={cr.noDollarMapsOk}, libNoProgCalls(strict={cr.libNoProgCallsStrictOk}, \
      exceptWrapper={cr.libNoProgCallsExceptWrapperOk}), \
      helpersSelfContained={cr.helpersSelfContainedOk}, \
      unfusedOnly={cut.unfusedOnlyOk}, fuelFloor55={cut.fuelFloor55Ok}, \
      blake3World={cut.blake3WorldOk}, bytesWorld={cut.bytesPrimWorldOk}, codecWorld={cut.codecPrimWorldOk}, ixvmIOWorld={cut.ixvmIOWorldOk}, aliasSelected={cut.aliasSelectedOk}, \
      paramsEntry(active={cr.paramsEntryActive},matches={cr.paramsDescMatchesOk},clean={cr.paramsBigRepCleanOk},bigCoreLow={cut.bigCoreLowOk},matchesLow={cut.paramsDescLowMatchesOk},cleanLow={cut.paramsBigRepCleanLowOk},fnsOrReaders={cr.paramsFnsOrReadersOk},entryFn={cut.paramsEntryFnOk},alias={cut.paramsAliasOk}), \
      h3PureVerify(firEq={cut.frontFirMatchesInputOk},rootVerify={cut.frontPureVerifyRootNameOk},cids={cut.frontPureVerifyCIdsFound},arity17={cut.frontPureVerifyArityOk},frontCtors={cut.frontPureVerifyCtorsOk},frontDesc={cut.frontPureVerifyDescOk},p4Ctors={cut.frontPureVerifyP4Ok}), \
      ptrEqCtorBounded={cut.ptrEqCtorBoundedOk}, guessesComplete={cut.guessesCompleteOk}, \
      certifiedBindingsAllowlist={cut.certifiedBindingsAllowlistOk}, \
      fuelEraseNoExtRejects={cut.fuelEraseNoExtRejectsOk}"
    IO.println s!"linker-trace: certifiedLink={cr.certifiedLinkMode}, \
      byteListElim={cr.byteListElimFired}, opaqueContainerElim={cr.opaqueContainerElimFired}, \
      linkedBindings={cr.totalLinkedBindings} (canInline={cr.inlinedBindingsCount}), \
      boundFids={linked.boundFunIds.length}, ptrEqRecursive={cr.anyPtrEqWrapRecursive}"
    if !cr.bigCoreOk then
      IO.println s!"bigCore-diag: {CertifiedBuild.diagnoseBigCoreProgram linked.firWork linked.lowered.cert linked.bigNatPlan}"
    if o.inlineFuse && !cr.inlineFuseSideCondOk then
      let lpRun := linked.loweredPreFuse?.getD linked.lowered
      let entryWrappers := match linked.aliasSpec? with | some spec => [spec.entry] | none => []
      let entryLocal := linked.paramsEntryName?.getD (Lower.entryName 0)
      IO.println s!"inlineFuseSideCond-diag: {CertifiedBuild.diagnoseInlineFuseDriverExceptDynamic entryWrappers linked.prepared.environment.source [entryLocal] lpRun linked.profileRows}"
    if o.inlineFuse && !cr.runSubOk then
      if let some lpOrig := linked.loweredRaw? then
        let lpRun := linked.loweredPreFuse?.getD linked.lowered
        let missing :=
          match linked.byteListElimFired, linked.paramsDesc? with
          | true, some desc => LinkPasses.missingUnboundFnsStream lpOrig lpRun desc.byteListDesc linked.boundFunIds
          | _, _ => LinkPasses.missingUnboundFns lpOrig lpRun linked.boundFunIds
        IO.println s!"runSub-diag: missing unbound fns ({missing.length}): {missing.take 16}"
    if o.inlineFuse && linked.byteListElimFired && !cut.unfusedBigLoweredWorldOk then
      if let (some lpOrig, some lpRun, some desc, some root) :=
          (linked.loweredRaw?, linked.loweredPreFuse?, linked.paramsDesc?, linked.firInput.exports[0]?) then
        let entryWrappers := match linked.aliasSpec? with | some spec => [spec.entry] | none => []
        IO.println s!"stageA-diag: {CertifiedBuild.diagnoseStreamElimStageAGate linked.prepared.environment.source entryWrappers lpOrig lpRun desc linked.boundFunIds root}"
    if !o.inlineFuse && !cut.unfusedBigLoweredWorldOk then
      if let some lpRaw := linked.loweredRaw? then
        let s := linked.prepared.environment.source
        let bad := lpRaw.program.functions.filter fun g =>
          LinkPasses.isUnboundFnNameB linked.boundFunIds g.name && !World.checkFunction s g
        IO.println s!"unfusedBig-diag: tierOk={InlineFuseDriverBridge.checkTypedTier s lpRaw.tier}, \
          kpOk={linked.bigNatPlan.isEmpty || KernelPrimSpec.checkKernelPrimWorld s}, \
          failingUnboundFns ({bad.length}): {(bad.map (·.name)).take 16}"
    unless cut.strictOk do
      let strictGates : List String :=
        (if cut.mandatoryOk then [] else [s!"mandatoryOk ({cut.failedMandatory})"]) ++
        (if cut.ptrEqCtorBoundedOk then [] else ["ptrEqCtorBoundedOk"]) ++
        (if cut.guessesCompleteOk then [] else ["guessesCompleteOk"])
      IO.println s!"certified-checks: failed strict checks (strictOk=false; mandatoryOk={cut.mandatoryOk}, ptrEqCtorBoundedOk={cut.ptrEqCtorBoundedOk}, guessesCompleteOk={cut.guessesCompleteOk}): {cut.failedStrict}"
      if o.certifiedBuild then
        IO.eprintln s!"ixcc-aiur: --certified-build failed closed on strictOk ({strictGates}; failedStrict={cut.failedStrict}); no package written"
        return some 1
  return none

@[noinline]
private def runGeneralChecksIO (o : Options) (front : Driver.Front) (linked : Driver.TypedLinked)
    (arity : Nat) (certifiedAllowlist : CertifiedBindings23.CertifiedBindingAllowlist) : IO (Option UInt32) := do
  if o.certifiedBuild && !o.paramsEntry then
    if let some expAddr := o.expectedRootAddress then
      unless CertifiedBuild.checkFrontPureVerifyRootAddress front 0 (some expAddr) do
        let actualHex := (front.levels.src.roots[0]?.map (fun p => p.1.toHex)).getD "<none>"
        IO.eprintln s!"ixcc-aiur: --certified-build (general) failed closed on --expected-root-address \
          (expected {expAddr.toHex}, got {actualHex}, inConsts={front.input.env.consts.contains expAddr}); no package written"
        return some 1
    let genRep := CertifiedBuild.evaluateGeneralCertifiedChecks linked front arity
      o.fuelEraseMin o.inlineFuse (some certifiedAllowlist) o.constFold true
    IO.println s!"general-certified-checks: mandatoryOk={genRep.mandatoryOk}, \
      shapeCheckCanon={genRep.shapeCheckCanonOk}, noOpaque={genRep.noOpaqueOk}, \
      noGuesses={genRep.noGuessesOk}, noCsimp={genRep.noCsimpOk}, \
      noArrayLimb={genRep.noArrayLimbOk}, frontFirEq={genRep.frontFirMatchesInputOk}, \
      noConstFold={genRep.noConstFoldOk}, fuelErase={genRep.fuelEraseOk}, \
      deadFieldErase={genRep.deadFieldEraseOk}, checkClone={genRep.polyCloneOk}, \
      checkSplit={genRep.splitProgramOk}, world={genRep.worldOk}, \
      unfusedOnly={genRep.unfusedOnlyOk}, unfusedBig={genRep.unfusedBigLoweredWorldOk}, \
      rootExport={genRep.rootExportOk}, ptrEqCtorBounded={genRep.ptrEqCtorBoundedOk}, \
      guessesComplete={genRep.guessesCompleteOk}, bigCore={genRep.bigCoreOk}, \
      exportParams={genRep.exportParamsOk}, emptyBindings={genRep.emptyBindingsOk}, \
      p4Root={genRep.p4RootOk}, certifiedBindingsAllowlist={genRep.certifiedBindingsAllowlistOk}, \
      fuelFloor55={genRep.fuelFloor55Ok}"
    if !genRep.bigCoreOk then
      IO.println s!"bigCore-diag: {CertifiedBuild.diagnoseBigCoreProgram linked.firWork linked.lowered.cert linked.bigNatPlan}"
    unless genRep.mandatoryOk do
      IO.eprintln s!"ixcc-aiur: --certified-build (general) failed closed on: {genRep.failedMandatory}; no package written"
      return some 1
  return none

@[noinline]
private def emitTypedPackageIO (o : Options) (front : Driver.Front)
    (sched : Schedule.CircuitSchedule) (linked : Driver.TypedLinked)
    (autoGroupProfile : Driver.AutoGroupProfile)
    (closureBytes : ByteArray) (equationsBytes? : Option ByteArray)
    (shapeOk? shapeCanonOk? groundCheckOk? : Option Bool)
    (certifiedAllowlist : CertifiedBindings23.CertifiedBindingAllowlist)
    (certifiedBindingsAllowlistDigest? : Option String)
    (path : String) : IO UInt32 := do
  let groupPlan? ← loadGroupPlan? o.groupPlan
  let vecExplicit ← loadVectorizePlan? o.vectorizePlan
  if o.certifiedBuild then
    if let some (badChip, badLanes) := vecExplicit.find? fun (_, k) =>
        decide (k > Aiur.Optimized.Vectorize.maxVectorizedLanes) then
      IO.eprintln s!"ixcc-aiur: --certified-build forbids --vectorize-plan entry '{badChip}' with {badLanes} lanes (> {Aiur.Optimized.Vectorize.maxVectorizedLanes}); no package written"
      return 1
  let vecProfileRows ← loadVectorizeProfile? (effectiveVecProfilePath o)
  let vecOpts : Driver.VectorizeOptions := {
    auto := o.autoVectorize
    slotMode := o.vecSlotMode
    maxNarrowMainWidth := o.vecMaxWidth
    maxLanes := o.vecMaxLanes
    maxTotalMainWidth := o.vecMaxTotalWidth
    maxSlotCount := o.vecMaxSlots
    minLogicalRows := o.vecMinRows
    aggrColOps := o.vecAggrColOps
    extDegree := o.vecExtDegree
    allLanes := o.vecAllLanes
    allowQuotientBump := o.vecAllowQ4
    ungroupNarrow := o.vecUngroupNarrow
    profileRows := vecProfileRows
    explicit := vecExplicit
  }
  let kind : CompiledCert.ArtifactKind := if o.execPackage then .execution else .program
  let start ← IO.monoMsNow
  let compiled ←
    if o.certifiedCompile || o.certifiedBuild then
      Driver.compileTypedPackageCertifiedIO linked sched kind (o.args.getD [])
        o.maxDegree o.logBlowup o.autoGroup o.autoGroupMaxMembers groupPlan? vecOpts
        o.autoGroupDense o.autoGroupColdRows o.autoGroupPolicy autoGroupProfile o.degreeExtDegree
    else
      Driver.compileTypedPackageIO linked sched kind (o.args.getD [])
        o.degreeBudget o.logBlowup o.autoGroup o.autoGroupMaxMembers groupPlan? vecOpts
        o.autoGroupDense o.autoGroupColdRows o.autoGroupPolicy autoGroupProfile
  let elapsed := (← IO.monoMsNow) - start
  if o.certifiedBuild && !compiled.certifiedArtifact then
    IO.eprintln "ixcc-aiur: --certified-build requires an ArtifactValid-certified compile; no package written"
    return 1
  let hasBindings := o.linkBlake3 || !linked.linkedBindings.isEmpty || !linked.boundFunIds.isEmpty
  let bindSlope := if hasBindings then 63 else 0
  let bindSlack := if hasBindings then 256 else 0
  let firLow : IxCC.Fir.Program :=
    if o.paramsEntry then { linked.firWork with exports := [] } else linked.firWork
  let ptrSlope := CertifiedBuild.activePtrEqSlope firLow linked.lowered.cert
    linked.resolvedSched linked.bigNatPlan
  let ptrSlack := CertifiedBuild.activePtrEqSlack firLow linked.lowered.cert
    linked.resolvedSched linked.bigNatPlan
  let paramRowCap := o.rowCap.getD
    (if (ptrSlope > 0 || hasBindings) && o.fuelEraseMin < 2 ^ 61 then 2 ^ 30
     else if o.inlineFuse && o.fuelEraseMin < 2 ^ 62 - 1 then 2 ^ 37
     else CertifiedBuild.goldilocksMaxRowCap)
  if o.certifiedBuild && (paramRowCap == 0 || paramRowCap > CertifiedBuild.goldilocksMaxRowCap) then
    IO.eprintln s!"ixcc-aiur: --certified-build requires 1 <= --row-cap <= {CertifiedBuild.goldilocksMaxRowCap} (2^39), got {paramRowCap}; no package written"
    return 1
  let romDepth := if ptrSlope == 0 then 0 else paramRowCap * compiled.romDepthPerRow
  let u32D := if o.inlineFuse then InlineFuseDriverBridge.u32SpecDepth else 0
  let mut rowCapPin? : Option Nat := none
  let mut staticHfuelPin? : Option Bool := none
  if compiled.certifiedArtifact then
    let maxRows :=
      if o.inlineFuse then
        CertifiedBuild.maxRowsForInlineFuseHfuel o.fuelEraseMin
          compiled.inlinedFnCount compiled.maxExpandDepth u32D
      else
        CertifiedBuild.maxRowsForGroupedHfuel o.fuelEraseMin
          compiled.inlinedFnCount compiled.maxExpandDepth
    let maxRowsBound :=
      if o.inlineFuse then
        CertifiedBuild.maxRowsForInlineFuseHfuel o.fuelEraseMin
          compiled.inlinedFnCount compiled.maxExpandDepth u32D
          bindSlope bindSlack ptrSlope ptrSlack romDepth
      else
        CertifiedBuild.maxRowsForGroupedHfuel o.fuelEraseMin
          compiled.inlinedFnCount compiled.maxExpandDepth
          bindSlope bindSlack ptrSlope ptrSlack romDepth
    let static55 := CertifiedBuild.checkStaticHfuel55 o.inlineFuse o.fuelEraseMin
      compiled.inlinedFnCount compiled.maxExpandDepth u32D
      bindSlope bindSlack ptrSlope ptrSlack romDepth
    let staticParam := CertifiedBuild.checkStaticHfuelParametric o.inlineFuse paramRowCap
      o.fuelEraseMin compiled.inlinedFnCount compiled.maxExpandDepth
      bindSlope bindSlack ptrSlope ptrSlack romDepth u32D o.constFold
    let depthCapOk := CertifiedBuild.checkGroupedCallDepthCap paramRowCap
      compiled.inlinedFnCount compiled.maxExpandDepth o.inlineFuse u32D
    let inlinedFnsPos := decide (0 < compiled.inlinedFnCount)
    rowCapPin? := some paramRowCap
    staticHfuelPin? := some (staticParam && depthCapOk && inlinedFnsPos)
    IO.println s!"certified-compile: ArtifactValid=true, inlineFuse={o.inlineFuse}, \
      inlinedFns={compiled.inlinedFnCount}, maxExpandDepth={compiled.maxExpandDepth}, \
      fuelEraseMin={o.fuelEraseMin}, hfuelMaxRows(slopes=0,u32D={u32D})={maxRows}, \
      staticHfuel55={static55}, \
      hfuelMaxRows(bindSlope={bindSlope},bindSlack={bindSlack},ptrSlope={ptrSlope},ptrSlack={ptrSlack},romDepth={romDepth},u32D={u32D})={maxRowsBound}, \
      staticHfuelParametric(rowCap={paramRowCap},bindSlope={bindSlope},bindSlack={bindSlack},ptrSlope={ptrSlope},ptrSlack={ptrSlack},romDepth={romDepth},u32D={u32D})={staticParam}, \
      groupedCallDepthCap(2^56)={depthCapOk}"
    if o.certifiedBuild && !inlinedFnsPos then
      IO.eprintln s!"ixcc-aiur: --certified-build requires inlinedFns >= 1, got {compiled.inlinedFnCount}; no package written"
      return 1
    if o.certifiedBuild && !depthCapOk then
      let baseDepth := CertifiedBuild.groupedCallDepthVal paramRowCap
        compiled.inlinedFnCount compiled.maxExpandDepth
      let effDepth :=
        if o.inlineFuse then InlineFuseDriverBridge.inlineFuseDepthBound u32D baseDepth
        else baseDepth
      IO.eprintln s!"ixcc-aiur: --certified-build failed closed on groupedCallDepth cap \
        (inlineFuse={o.inlineFuse}, u32D={u32D}, rowCap={paramRowCap}, \
        inlinedFns={compiled.inlinedFnCount}, maxExpandDepth={compiled.maxExpandDepth}: \
        effectiveDepth + 1 = {effDepth + 1} > {CertifiedBuild.groupedCallDepthLimit} = 2^56); \
        no package written"
      return 1
    if o.certifiedBuild && !staticParam then
      IO.eprintln s!"ixcc-aiur: --certified-build failed closed on staticHfuelParametric \
        (rowCap={paramRowCap}, bindSlope={bindSlope}, bindSlack={bindSlack}, \
        ptrSlope={ptrSlope}, ptrSlack={ptrSlack}, romDepth={romDepth}, u32D={u32D}, \
        fuelEraseMin={o.fuelEraseMin}, inlinedFns={compiled.inlinedFnCount}, \
        maxExpandDepth={compiled.maxExpandDepth}, staticHfuel55={static55}); no package written"
      return 1
  if o.degreeBudget then
    IO.println s!"degree-budget: logBlowup {o.logBlowup}, chosen maxDegree {compiled.chosenMaxDegree}"
  let rootAddr? := front.levels.src.roots[0]?.map Prod.fst
  writePackageAndPin path closureBytes equationsBytes? front.userNames 0 linked.entry
    (o.args.getD []) compiled elapsed o.stats o.certifiedBuild o.constFold
    o.paramsEntry o.inlineFuse o.fuelEraseMin rootAddr? shapeOk? shapeCanonOk?
    (o.paramsStreamEntry || (linked.byteListElimFired && o.paramsEntry))
    o.recursiveEntry o.aggrEntry? o.bigNatProofFragment groundCheckOk?
    rowCapPin? bindSlope bindSlack ptrSlope ptrSlack romDepth u32D staticHfuelPin?
    (if o.certifiedBuild then some certifiedAllowlist.length else none)
    certifiedBindingsAllowlistDigest?
    (byteListElim := linked.byteListElimFired)
  if let some vecPath := o.vecOut then
    let vecBytes ← IO.ofExcept (Aiur.Trace.encodeVectorizationEntries compiled.vectorizedSpecs)
    Aiur.Artifact.write vecPath vecBytes
    IO.println s!"vectorization: {vecPath}, {vecBytes.size} bytes, entries {compiled.vectorizedSpecs.length}"
  writeDemandAdvice path front linked.firWork linked.lowered.program.functions linked.entry compiled
  return 0

def runTyped (o : Options) (front : Driver.Front) (baseSched : Schedule.CircuitSchedule)
    (closureBytes : ByteArray) (equationsBytes? : Option ByteArray)
    (groundCheckOk? : Option Bool := none)
    (certifiedAllowlist : CertifiedBindings23.CertifiedBindingAllowlist := [])
    (certifiedBindingsAllowlistDigest? : Option String := none) : IO UInt32 := do
  if o.paramsStreamEntry then
    IO.eprintln "ixcc-aiur: --params-stream-entry is retired in favor of the certified --params-entry ABI; pass --params-entry instead; no package written"
    return 1
  if [o.paramsEntry, o.recursiveEntry, o.aggrEntry?.isSome].count true > 1 then
    IO.eprintln "ixcc-aiur: choose one structured entry ABI (--params-entry, --recursive-entry, --aggr-*-entry)"
    return 2
  let aggregation := o.aggrEntry?.isSome
  let structured := o.recursiveEntry || aggregation
  if let some code ← checkCertifiedPolicy o then
    return code
  if structured && (o.field.isWide || o.enableGuesses) then
    IO.eprintln "ixcc-aiur: structured entries require the regular Goldilocks typed path"
    return 2
  if structured && (o.args.isSome || o.execPackage) then
    IO.eprintln "ixcc-aiur: structured entries build a program with witness channels; --args and --exec require a flat input"
    return 2
  if !o.certifiedBuild && (o.witnessIO || o.linkBlake3 || o.paramsEntry) then
    IO.println "ixcc-aiur: UNCERTIFIED build (--uncertified opt-out; omit --uncertified for the fail-closed certified gate; pin stamped certified_build=false)"
  if o.field.isWide then
    return ← runTypedWide o front baseSched closureBytes equationsBytes? groundCheckOk?
      certifiedBindingsAllowlistDigest?
  let fir := front.userFir
  let sched : Schedule.CircuitSchedule := {
    baseSched with
    autoInline := if o.noInline then false else baseSched.autoInline
    inlineMaxNodes := o.inlineMaxNodes.getD baseSched.inlineMaxNodes
    rangeCheck := if o.pairTable then .pairTable else baseSched.rangeCheck
  }
  let autoGroupProfile ← loadAutoGroupProfile o
  let profileRows := autoGroupProfile.rows?.getD {}
  let start ← IO.monoMsNow
  let comp := o.compression
  let (linked, advice?, firWork) ←
    if o.enableGuesses then
      let addrToName : Std.HashMap Ixon.Address String :=
        match IxCC.Src.AutoHints.extractNamedMap front.input.env with
        | .ok nmMap => nmMap.fold (init := {}) fun m nm a => m.insert a nm
        | .error _ => {}
      let res ← Driver.linkTypedWithGuessesIO front.levels.src fir 0 sched
        o.inlineFuse o.partialEval o.fieldLower .goldilocks comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold o.partialEvalTargeted addrToName
      let chs := res.manifest.channels.map (·.channel)
      IO.println s!"guesses: rewritten {res.resolved.length} ({chs}), skipped {res.skipped.length}, \
        complete={CertifiedBuild.checkResolvedGuessesComplete res.resolved}"
      for (cid, reason) in res.skipped do
        IO.println s!"guesses: skipped cid={cid}: {reason}"
      pure (res.linked, res.advice, res.foldedFir)
    else
      let linked ← IO.ofExcept <|
        if structured then
          Driver.linkTyped front.levels.src fir 0 sched
            o.inlineFuse o.partialEval o.fieldLower comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold
            o.partialEvalTargeted o.certifiedLink false
            none
            (if o.recursiveEntry then some front.input.env else none)
            (if aggregation then some front.input.env else none) (o.aggrEntry?.getD .rangeLeaf)
            profileRows
        else
          Driver.linkTypedWithEnv (some front.input.env) front.levels.src fir 0 sched
            o.inlineFuse o.partialEval o.fieldLower comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold o.partialEvalTargeted o.certifiedLink o.paramsEntry o.streamElim profileRows
      pure (linked, none, linked.firWork)
  if let some code ← logLinkedStatsIO o front sched linked start then
    return code
  let world := Driver.typedWorldReport linked
  IO.println s!"world: tables {world.tables}, library {world.library}, functions {world.functions}, \
    refuses changed bodies and a changed table {world.refuses}"
  unless world.failing.isEmpty do
    IO.println s!"world: lowered functions that differ from the prepared source: {world.failing}"
  if let some code ← runCutoverChecksIO o front linked certifiedAllowlist then
    return code
  if let some pkgPath := o.verifyPin then
    return ← verifyIxvmPinIO o linked sched pkgPath
  let arity := match o.args with
    | some ns => ns.length
    | none =>
      match fir.exports[0]?.bind fir.fun? with
      | some fd => fd.params.length
      | none => 0
  let (shapeOk?, shapeCanonOk?) ←
    if let some entry := o.aggrEntry? then do
      IO.println s!"shape: checked {entry.publicName} source signature and FIR certificate, two public digests and {entry.slots.length} private byte streams"
      pure (none, none)
    else if o.recursiveEntry then do
      IO.println "shape: checked recursive source signature and FIR certificate; two public digests and three private byte streams"
      pure (none, none)
    else
      match ← checkRootShape o front arity with
      | .ok r => pure r
      | .error code => return code
  if let some code ← runGeneralChecksIO o front linked arity certifiedAllowlist then
    return code
  let mut agree := true
  if let some args := o.args then
    let start ← IO.monoMsNow
    let expected := Driver.firRun fir 0 args
    IO.println s!"fir: {reprStr expected} ({(← IO.monoMsNow) - start} ms)"
    if o.skipAiurEval then
      IO.println "aiur: skipped (--skip-aiur-eval)"
      agree := expected matches .ok (some _)
    else
      let start ← IO.monoMsNow
      let actual :=
        if o.enableGuesses then
          Driver.typedAiurRunWithAdvice firWork linked advice? args
        else
          Driver.typedAiurRun fir linked args
      match actual with
      | .ok (value, obs) =>
        IO.println s!"aiur: value {reprStr value}, observation {showObs obs} ({(← IO.monoMsNow) - start} ms)"
      | .error e => IO.println s!"aiur: no derivation found: {e} ({(← IO.monoMsNow) - start} ms)"
      agree := match expected, actual with
        | .ok (some a), .ok (_, some b) => a == b
        | _, _ => false
    IO.println s!"agree: {agree}"
  if let some advPath := o.adviceOut then
    match advice? with
    | some adv =>
      let advStart ← IO.monoMsNow
      let advBytes ← IO.ofExcept (Driver.compileAdvicePackage adv)
      Aiur.Artifact.write advPath advBytes
      IO.println s!"advice: {advPath}, {advBytes.size} bytes, entries {adv.entries} \
        ({(← IO.monoMsNow) - advStart} ms)"
    | none =>
      IO.println s!"advice: skipped writing {advPath} (no guesses rewritten)"
  if let some path := o.out then
    unless world.ok do
      IO.eprintln "ixcc-aiur: the world check failed; no package written"
      return 1
    unless agree do
      IO.eprintln "ixcc-aiur: the evaluators do not agree on a value; no package written"
      return 1
    return ← emitTypedPackageIO o front sched linked autoGroupProfile closureBytes equationsBytes?
      shapeOk? shapeCanonOk? groundCheckOk? certifiedAllowlist certifiedBindingsAllowlistDigest? path
  else if o.stats then
    let start ← IO.monoMsNow
    let chips ← IO.ofExcept (Driver.typedChipStats linked sched o.degreeBudget o.logBlowup)
    printChipStats chips ((← IO.monoMsNow) - start)
  return 0

def run (o : Options) : IO UInt32 := do
  if o.paramsStreamEntry then
    IO.eprintln "ixcc-aiur: --params-stream-entry is retired in favor of the certified --params-entry ABI; pass --params-entry instead; no package written"
    return 1
  let some closure := o.closure
    | IO.eprintln usage; return 2
  if let some code ← checkCertifiedPolicy o then
    return code
  if o.requireShapeCheck && o.skipShapeCheck then
    IO.eprintln "ixcc-aiur: --require-shape-check conflicts with --skip-shape-check"
    return 1
  if (o.fastGoldilocksLimbs || o.fastGoldilocksAdd) && (!o.fieldLower || o.field != .goldilocks || o.emulateGoldilocks) then
    IO.eprintln "ixcc-aiur: limb arithmetic requires native Goldilocks and --field-lower"
    return 2
  let bytes ← IO.FS.readBinFile closure
  let embedded? ←
    if o.embeddedMeta then IO.ofExcept (IxonSchedule.fromIxeBytesFast bytes)
    else pure none
  let (rawSched?, embeddedSchedLoaded) : Option Schedule.CircuitSchedule × Bool ← match o.schedule with
    | some schedPath =>
      let text ← IO.FS.readFile schedPath
      let s ← IO.ofExcept (ScheduleJson.fromJsonString text)
      if o.certifiedBuild && !CertifiedBindings23.checkCertifiedExternalSchedule s then
        let diags := CertifiedBindings23.diagnoseCertifiedExternalSchedule s
        IO.eprintln s!"ixcc-aiur: --certified-build rejects arbitrary --schedule '{schedPath}' \
          (only pure grouping/budget schedules with empty byAddress/byFun and default aiurConfig are permitted; \
          violations: {", ".intercalate diags}); no package written"
        return 1
      pure (some s, false)
    | none =>
      match embedded? with
      | some (embSched, _) => pure (some embSched, true)
      | none => pure (none, false)
  let (certifiedAllowlist, allowlistDigest?) :
      CertifiedBindings23.CertifiedBindingAllowlist × Option String ←
    match o.certifiedBindingsAllowlist with
    | some alPath =>
      let alBytes ← IO.FS.readBinFile alPath
      let digestHex ← match CertifiedBuild.checkAllowlistDigest alBytes o.certifiedBindingsAllowlistDigest with
        | .ok h => pure h
        | .error e =>
          IO.eprintln s!"ixcc-aiur: {e} (file '{alPath}'); no package written"
          return 1
      let some text := String.fromUTF8? alBytes
        | IO.eprintln s!"ixcc-aiur: certified-bindings-allowlist '{alPath}' is not valid UTF-8; no package written"
          return 1
      match CertifiedBuild.parseCertifiedBindingsAllowlistStrict text with
      | .ok al => pure (al, some digestHex)
      | .error e =>
        IO.eprintln s!"ixcc-aiur: {e}; no package written"
        return 1
    | none =>
      if o.certifiedBindingsAllowlistDigest.isSome then
        IO.eprintln "ixcc-aiur: --certified-bindings-allowlist-digest requires --certified-bindings-allowlist FILE.json; no package written"
        return 1
      pure ([], none)
  let rawFrontOpts : Driver.FrontOptions := {
    maxIxeBytes := o.maxIxeBytes
    maxBackWork := o.maxBackWork
    anfInlineSize := o.anfInlineSize
    anfInlineRounds := o.anfInlineRounds
    anfMaxSpecs := o.anfMaxSpecs
    dictSpecFirst := o.dictSpecFirst
    bigNatProofFragment := o.bigNatProofFragment
  }
  let (baseSched, droppedIntrinsics, effectiveDropIntrinsics, noInlineAddrs, frontOpts, limits) :=
    if o.certifiedBuild || o.certifiedLink then
      let ci := Driver.certifiedFrontInputs rawSched? rawFrontOpts o.dropIntrinsics o.frontNoInline
      (ci.sched, ci.droppedIntrinsics, ci.effectiveDropIntrinsics, ci.noInlineAddrs, ci.frontOpts, ci.limits)
    else
      let rawSched := rawSched?.getD {}
      let (sched, dropped) := Driver.dropIntrinsics o.dropIntrinsics rawSched
      let hasScheduledIntrinsic :=
        sched.byAddress.any fun (_, fs) => fs.intrinsic.isSome
      let intrNoInline :=
        if o.fieldLower || o.emulateGoldilocks || o.linkBlake3 || o.witnessIO || hasScheduledIntrinsic then
          Driver.intrinsicAddresses sched
        else []
      let useFrontNoInline := o.frontNoInline.getD embeddedSchedLoaded
      let noInl :=
        (intrNoInline ++
          (if useFrontNoInline then Driver.noInlineAddresses sched else [])).eraseDups
      let fOpts : Driver.FrontOptions := {
        rawFrontOpts with
        inlineAddrs := Driver.inlineAddresses sched
      }
      (sched, dropped, o.dropIntrinsics, noInl, fOpts, Driver.admissionLimitsFor o.maxIxeBytes)
  if o.certifiedBuild && !CertifiedBindings23.checkScheduleBindingsAllowlist baseSched certifiedAllowlist then
    let offenders := CertifiedBindings23.unauthenticatedScheduleBindings baseSched certifiedAllowlist
    IO.eprintln s!"ixcc-aiur: --certified-build rejected unauthenticated §7/schedule intrinsic binding(s) \
      (pass --certified-bindings-allowlist FILE.json pinning the 23 certified bindings, or --no-embedded-meta): \
      {", ".intercalate offenders}; no package written"
    return 1
  unless effectiveDropIntrinsics.isEmpty do
    if !droppedIntrinsics.isEmpty || !o.dropIntrinsics.isEmpty then
      IO.println s!"drop-intrinsics: removed {droppedIntrinsics.length} binding(s) with prefix \
        {effectiveDropIntrinsics}: {droppedIntrinsics}"
  let embeddedGuesses : List Src.Proposal := match embedded? with
    | some (_, gs) => gs
    | none => []
  if o.certifiedBuild && !embeddedGuesses.isEmpty then
    IO.eprintln s!"ixcc-aiur: --certified-build forbids §7 binary-embedded guesses \
      ({embeddedGuesses.length} embedded guess proposal(s) found; pass --no-embedded-meta or --uncertified)"
    return 1
  if o.certifiedBuild && o.enableGuesses then
    IO.eprintln "ixcc-aiur: --certified-build forbids unproved --enable-guesses"
    return 1
  if o.groundedFront && !embeddedGuesses.isEmpty then
    IO.eprintln s!"ixcc-aiur: --grounded-front forbids §7 binary-embedded guesses \
      ({embeddedGuesses.length} embedded guess proposal(s) found; pass --no-embedded-meta)"
    return 1
  if o.groundedFront && o.enableGuesses then
    IO.eprintln "ixcc-aiur: --grounded-front forbids Tier-2 --enable-guesses"
    return 1
  let o : Options := { o with enableGuesses := o.enableGuesses || !embeddedGuesses.isEmpty }
  if embeddedSchedLoaded || !embeddedGuesses.isEmpty then
    IO.println s!"ixon-meta: auto-loaded §7 binary metadata (byAddress {baseSched.byAddress.length}, \
      byFun {baseSched.byFun.length}, groups {baseSched.groups.length}, guesses {embeddedGuesses.length})"
  let start ← IO.monoMsNow
  let front ← if !embeddedGuesses.isEmpty then
      IO.ofExcept (Driver.frontAutoWithGuesses bytes embeddedGuesses.toArray o.root.toList limits
        noInlineAddrs frontOpts)
    else if o.groundedFront then
      IO.ofExcept (Driver.frontAutoGrounded bytes o.root.toList limits noInlineAddrs frontOpts)
    else if o.certifiedWordPrimsOnly then
      IO.ofExcept (Driver.frontAutoCertified bytes o.root.toList limits noInlineAddrs frontOpts)
    else
      IO.ofExcept (Driver.frontAuto bytes o.root.toList limits noInlineAddrs frontOpts)
  let equationsBytes? : Option ByteArray := none
  let fir := front.userFir
  IO.println s!"front: roots {front.userNames}, fir functions {fir.funList.length}, \
    constructors {fir.ctors.length}, exports {fir.exports.length} ({(← IO.monoMsNow) - start} ms)"
  if o.certifiedBuild && !certifiedAllowlist.isEmpty then
    match CertifiedBuild.validateAllowlistAgainstFront certifiedAllowlist front.input.env front.levels.src fir with
    | .ok () =>
      IO.println s!"certified-bindings-allowlist: validated {certifiedAllowlist.length} binding(s) \
        (Src/Fir existence, arity, canonical Lean identity, blake3 {allowlistDigest?.getD "null"})"
    | .error e =>
      IO.eprintln s!"ixcc-aiur: --certified-build rejected --certified-bindings-allowlist ({e}); no package written"
      return 1
  let groundCheckOk? : Option Bool ←
    if o.groundedFront then
      let gcStart ← IO.monoMsNow
      match CertifiedBuild.groundCheckFront front with
      | .error reason =>
        IO.eprintln s!"ixcc-aiur: --grounded-front failed closed (IxCC.Correct.groundCheck: {reason}); no package written"
        return 1
      | .ok (targetAddr, abi) =>
        if let some ns := o.args then
          if ns.length != abi.arity then
            IO.eprintln s!"ixcc-aiur: --grounded-front arity mismatch (groundCheck abi.arity={abi.arity}, got --args with {ns.length} arguments); no package written"
            return 1
        IO.println s!"ground-check: ok (arity {abi.arity}, result {formatGroundResTy abi.result}, target {targetAddr.toHex}, {(← IO.monoMsNow) - gcStart} ms)"
        pure (some true)
    else if o.certifiedBuild && !o.paramsEntry then
      -- The general driver theorems (`GeneralDriverSound`) need `groundCheckFront fr = .ok _`,
      -- so a general certified build without grounding is refused rather than stamped
      -- certified. `--params-entry` builds are covered by the translator binding instead.
      let gcStart ← IO.monoMsNow
      match CertifiedBuild.groundCheckFront front with
      | .ok (targetAddr, abi) =>
        IO.println s!"ground-check: ok (arity {abi.arity}, result {formatGroundResTy abi.result}, target {targetAddr.toHex}, {(← IO.monoMsNow) - gcStart} ms)"
        pure (some true)
      | .error reason =>
        IO.eprintln s!"ixcc-aiur: ground-check failed closed (IxCC.Correct.groundCheck: {reason}; a certified general build requires grounding; pass --uncertified to build without it); no package written"
        return 1
    else
      pure none
  if o.typed || o.certifiedBuild || o.enableGuesses || o.partialEval || o.fieldLower ||
     o.field != .goldilocks || o.compression.hasNonDefault then
    return ← runTyped o front baseSched bytes equationsBytes? groundCheckOk? certifiedAllowlist allowlistDigest?
  let start ← IO.monoMsNow
  let linked ← IO.ofExcept (Driver.link fir 0)
  IO.println s!"lowered: {linked.lowered.functions.length} functions, entry {linked.entry} \
    ({(← IO.monoMsNow) - start} ms)"
  let world := Driver.worldReport linked
  IO.println s!"world: tables {world.tables}, library {world.library}, functions {world.functions}, \
    refuses changed bodies and a changed table {world.refuses}"
  unless world.failing.isEmpty do
    IO.println s!"world: lowered functions that differ from the prepared source: {world.failing}"
  let arity := match o.args with
    | some ns => ns.length
    | none =>
      match fir.exports[0]?.bind fir.fun? with
      | some fd => fd.params.length
      | none => 0
  let (shapeOk?, shapeCanonOk?) ← match ← checkRootShape o front arity with
    | .ok r => pure r
    | .error code => return code
  let mut agree := true
  if let some args := o.args then
    let start ← IO.monoMsNow
    let expected := Driver.firRun fir 0 args
    IO.println s!"fir: {reprStr expected} ({(← IO.monoMsNow) - start} ms)"
    if o.skipAiurEval then
      IO.println "aiur: skipped (--skip-aiur-eval)"
      agree := expected matches .ok (some _)
    else
      let start ← IO.monoMsNow
      let actual := Driver.aiurRun fir linked args
      match actual with
      | .ok (value, obs) =>
        IO.println s!"aiur: value {reprStr value}, observation {showObs obs} ({(← IO.monoMsNow) - start} ms)"
      | .error e => IO.println s!"aiur: no derivation found: {e} ({(← IO.monoMsNow) - start} ms)"
      agree := match expected, actual with
        | .ok (some a), .ok (_, some b) => a == b
        | _, _ => false
    IO.println s!"agree: {agree}"
  if let some path := o.out then
    unless world.ok do
      IO.eprintln "ixcc-aiur: the world check failed; no package written"
      return 1
    unless agree do
      IO.eprintln "ixcc-aiur: the evaluators do not agree on a value; no package written"
      return 1
    let kind : CompiledCert.ArtifactKind := if o.execPackage then .execution else .program
    let start ← IO.monoMsNow
    let compiled ← IO.ofExcept (Driver.compilePackage linked kind (o.args.getD []) {} []
      o.degreeBudget o.logBlowup)
    let elapsed := (← IO.monoMsNow) - start
    if o.degreeBudget then
      IO.println s!"degree-budget: logBlowup {o.logBlowup}, chosen maxDegree {compiled.chosenMaxDegree}"
    let rootAddr? := front.levels.src.roots[0]?.map Prod.fst
    writePackageAndPin path bytes equationsBytes? front.userNames 0 linked.entry
      (o.args.getD []) compiled elapsed o.stats o.certifiedBuild o.constFold
      (rootAddr? := rootAddr?) (shapeOk? := shapeOk?) (shapeCanonOk? := shapeCanonOk?)
      (groundCheckOk? := groundCheckOk?)
      (certifiedBindingsAllowlistDigest? := allowlistDigest?)
  else if o.stats then
    let start ← IO.monoMsNow
    let chips ← IO.ofExcept (Driver.chipStats linked {} o.degreeBudget o.logBlowup)
    printChipStats chips ((← IO.monoMsNow) - start)
  return 0

end IxCC.AiurBackend.Main
