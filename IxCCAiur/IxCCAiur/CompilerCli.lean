import IxCCAiur.Driver
import IxCCAiur.CertifiedBuild
import IxCCAiur.CertifiedEntryGate
import IxCCAiur.CertifiedEntryFused
import IxCCAiur.CertifiedEntryFusedExcept
import IxCCAiur.CertifiedEntryFusedAug
import IxCCAiur.CertifiedScheduleSidecar
import IxCCAiur.ScheduleJson
import IxCCAiur.IxonSchedule
import IxCCAiur.IxVM.PinChecks
import Ix.Cert.ProgramBridge.CompiledPackageChecks
import Aiur.Library.Blake3Narrow
import IxCCAiur.CertifiedBlake3FieldBinding
import IxCCAiur.CertifiedBlake3MmcsBinding
import IxCCAiur.CertifiedGuardedBlake3
import IxCCAiur.AggrEnvelopePlain
import IxCCAiur.FixedIxvmLinkProof
import Aiur.Tiling.EnablesFast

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

structure Tiling2CheckFiles where
  layout : String
  vk : String
  fixedTrace : String

/-- An optional pin-time check. The normal compiler does not link the outer verifier's
proof library. The pin-time executable supplies the program-to-key replay. -/
abbrev Tiling2Check := Driver.TypedLinked → Aiur.Optimized.Config → Nat → Driver.Compiled →
  Tiling2CheckFiles → IO Lean.Json

structure Options where
  closure : Option String := none
  equationOverrides : Option String := none
  tiling2Check? : Option Tiling2CheckFiles := none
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
  ixvmTables? : Option String := none
  /-- Fail when shape inference widens a field the structured entry seed bounds. -/
  requireEntryBounds : Bool := false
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
  maxHotChips : Nat := 0
  maxHotChipsExplicit : Bool := false
  autoGroupBudgetBps : Nat := 500
  autoGroupJpAffinity : Bool := false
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
  blake3Narrow : Bool := false
  blake3GCall : Bool := false
  /-- Uncertified builds only: write the package when the world check's `library` verdict is
  its only false conjunct, and pin `world_ok = false`, `library_mismatch = true`. -/
  uncertifiedAllowLibraryMismatch : Bool := false
  /-- The package is meant for the tiling export: run the export's enable certifier
  (`IChip.checkEnables`) on every chip before writing it. -/
  checkEnables : Bool := false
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
  vecAllowQ4 : Bool := false
  vecUngroupNarrow : Bool := false
  vecMaxChips : Nat := 0
  vecMaxChipsExplicit : Bool := false
  vecProfile : Option String := none
  vectorizePlan : Option String := none
  vecOut : Option String := none
  verifyPin : Option String := none
  pinJson : Option String := none
  vkFile : Option String := none
  vkBlake3 : Option IxCC.Ixon.Address := none

def Options.compression (o : Options) : Driver.CompressionOptions :=
  { fastGoldilocksLimbs := o.fastGoldilocksLimbs
    fastGoldilocksAdd := o.fastGoldilocksAdd
    bigNatProofFragment := o.bigNatProofFragment
    entryName := o.entryName
    assertOk := o.assertOk
    emulateGoldilocks := o.emulateGoldilocks
    linkBlake3 := o.linkBlake3
    witnessIO := o.witnessIO }

def usage : String :=
  "usage: ixcc-aiur [verify-ixvm-pin] CLOSURE.ixe \
[--preset ixvm] [--root NAME|ADDR|NAME=ADDR] [--args N,N,...] [-o PACKAGE.ixa] [--advice-out ADVICE.ixa] \
[--verify-pin PACKAGE.ixa] [--pin-json PIN.json] [--vk-file VK.bin] [--vk-blake3 64-HEX] \
[--exec] [--typed] [--inline-fuse] [--no-inline-fuse] [--partial-eval] [--partial-eval-targeted] [--no-partial-eval] [--field-lower] [--goldilocks-limb-fast] [--goldilocks-limb-add] [--bignat-proof-fragment] \
[--field goldilocks|bn254|bls12-381] [--degree-budget] [--log-blowup N] \
[--enable-guesses] [--skip-aiur-eval] [--skip-shape-check] [--require-shape-check] [--auto-group] [--auto-group-max-members N] [--auto-group-policy conservative|balanced|shrink|gpu] [--auto-group-budget-bps N] [--profile-rows PROFILE.json] [--hot-row-threshold N] [--cold-row-threshold N] [--max-hot-chips N] [--group-plan PLAN.json] [--schedule SCHEDULE.json] \
[--auto-vectorize] [--vec-slot-mode pinned|streamed-zeros|streamed] [--vec-max-width N] [--vec-max-lanes N] [--vec-max-total-width N] [--vec-max-slots N] [--vec-min-rows N] [--vec-aggr-col-ops N] [--vec-allow-q4] [--vec-ungroup-narrow] [--vec-max-chips N] [--vec-profile FILE] [--vectorize-plan FILE] [--vec-out FILE] \
[--entry-name NAME] [--assert-ok] [--emulate-goldilocks] [--link-blake3] [--witness-io] \
[--max-ixe-bytes N] [--max-back-work N] [--anf-inline-size N] [--anf-inline-rounds N] [--anf-max-specs N] \
[--no-fuel-erase] [--fuel-erase-min N] [--no-dead-field-erase] [--const-fold] [--no-const-fold] [--no-embedded-meta] [--no-inline] [--inline-max-nodes N] [--front-noinline] [--no-front-noinline] [--pair-table] [--stats] \
[--certified-compile] [--certified-build (default)] [--uncertified] [--certified-link] [--certified-bindings-allowlist FILE.json] [--certified-bindings-allowlist-digest 64-HEX] [--expected-root-address 64-HEX] [--row-cap N] [--certified-word-prims] [--no-certified-word-prims] [--grounded-front] [--params-entry] [--no-params-entry] \
[--recursive-entry | --aggr-envelope-entry | --aggr-split-entry | --aggr-split-fixed-entry --ixvm-tables TABLES.json | --aggr-range-entry | --aggr-wrap-entry ixvm|aggregate | --aggr-pair-entry (flat|tree)-(ixvm|aggr)-(ixvm|aggr)] [--max-degree N] [--drop-intrinsics PREFIX,PREFIX,...] \
[--uncertified-allow-library-mismatch] [--check-enables] [--require-entry-bounds] \
[--check-tiling2 INPUT.json VK.bin FIXED.bin (Scripts/CheckCompiledHop.lean)]"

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
  - `--preset ixvm` or explicit `--certified-build` with no other entry ABI selects the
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
      else isIxvmPreset || (o.certifiedBuildExplicit && !o.recursiveEntry && o.aggrEntry?.isNone)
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
    let capAggrHot := o.aggrEntry?.isSome || (!isIxvmPreset && autoGroupPolicy == .shrink)
    let maxHotChips :=
      if o.maxHotChipsExplicit then o.maxHotChips
      else if capAggrHot then 48
      else o.maxHotChips
    let vecMaxChips :=
      if o.vecMaxChipsExplicit then o.vecMaxChips
      else if capAggrHot && o.autoVectorize then 40
      else o.vecMaxChips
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
      maxHotChips := maxHotChips
      vecMaxChips := vecMaxChips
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

#guard parsePairEntry? "flat-ixvm-ixvm" == some (.pairFlat false false)
#guard parsePairEntry? "flat-ixvm-aggr" == some (.pairFlat false true)
#guard parsePairEntry? "tree-aggr-ixvm" == some (.pairTree true false)
#guard parsePairEntry? "tree-aggr-aggr" == some (.pairTree true true)
#guard parsePairEntry? "tree-aggr" == none
#guard parsePairEntry? "wide-ixvm-ixvm" == none
#guard parsePairEntry? "flat-ixvm-range" == none

def parse : List String → Options → Except String Options
  | [], o => .ok (finalizeOptions o)
  | "--preset" :: name :: rest, o => do parse rest (← applyPreset name o)
  | "--check-tiling2" :: layout :: vk :: fixedTrace :: rest, o =>
    parse rest { o with tiling2Check? := some { layout, vk, fixedTrace } }
  | "--root" :: name :: rest, o => parse rest { o with root := some name }
  | "--args" :: ns :: rest, o => do parse rest { o with args := some (← parseNats ns) }
  | "-o" :: path :: rest, o => parse rest { o with out := some path }
  | "--advice-out" :: path :: rest, o => parse rest { o with adviceOut := some path }
  | "--exec" :: rest, o => parse rest { o with execPackage := true }
  | "--typed" :: rest, o => parse rest { o with typed := true, typedExplicit := true }
  | "--inline-fuse" :: rest, o => parse rest { o with inlineFuse := true, inlineFuseExplicit := true }
  | "--no-inline-fuse" :: rest, o => parse rest { o with inlineFuse := false, inlineFuseExplicit := true }
  | "--stream-elim" :: rest, o => parse rest { o with streamElim := true, streamElimExplicit := true }
  | "--no-stream-elim" :: rest, o => parse rest { o with streamElim := false, streamElimExplicit := true }
  | "--partial-eval" :: rest, o => parse rest { o with partialEval := true, partialEvalTargeted := false }
  | "--partial-eval-targeted" :: rest, o => parse rest { o with partialEval := true, partialEvalTargeted := true }
  | "--no-partial-eval" :: rest, o => parse rest { o with partialEval := false, partialEvalTargeted := false }
  | "--bignat-proof-fragment" :: rest, o => parse rest { o with bigNatProofFragment := true }
  | "--goldilocks-limb-add" :: rest, o => parse rest { o with fastGoldilocksAdd := true }
  | "--goldilocks-limb-fast" :: rest, o => parse rest { o with fastGoldilocksLimbs := true }
  | "--field-lower" :: rest, o => parse rest { o with fieldLower := true }
  | "--aggr-wrap-entry" :: kind :: rest, o => do
    let entry ← match kind with
      | "ixvm" => pure AggrStreamABI.Entry.wrapIxvm
      | "aggregate" => pure AggrStreamABI.Entry.wrapAggregate
      | _ => throw "--aggr-wrap-entry expects ixvm or aggregate"
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some entry, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--aggr-range-entry" :: rest, o => do
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some .rangeLeaf, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--aggr-envelope-entry" :: rest, o => do
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some .envelope, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--aggr-split-entry" :: rest, o => do
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some .envelopeSplit, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--aggr-split-fixed-entry" :: rest, o => do
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some .envelopeSplitFixed, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--aggr-split-fixed8-entry" :: rest, o => do
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some .envelopeSplitFixed8, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--ixvm-tables" :: path :: rest, o =>
    parse rest { o with ixvmTables? := some path }
  | "--equation-overrides" :: path :: rest, o =>
    parse rest { o with equationOverrides := some path }
  | "--aggr-pair-entry" :: kind :: rest, o => do
    let entry ← match parsePairEntry? kind with
      | some e => pure e
      | none => throw "--aggr-pair-entry expects (flat|tree)-(ixvm|aggr)-(ixvm|aggr)"
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some entry, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--recursive-entry" :: rest, o =>
    parse rest { o with recursiveEntry := true, typed := true, typedExplicit := true, witnessIO := true, witnessIOExplicit := true }
  | "--params-stream-entry" :: rest, o =>
    parse rest { o with paramsStreamEntry := true }
  | "--require-entry-bounds" :: rest, o =>
    parse rest { o with requireEntryBounds := true }
  | "--field" :: name :: rest, o =>
    match Driver.FieldTarget.parse? name with
    | some target => parse rest { o with field := target }
    | none => .error s!"invalid --field '{name}' (expected goldilocks, bn254, or bls12-381)"
  | "--degree-budget" :: rest, o => parse rest { o with degreeBudget := true }
  | "--log-blowup" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n == 0 then .error "--log-blowup must be positive (>= 1)"
      else parse rest { o with logBlowup := n }
    | none => .error s!"invalid --log-blowup '{nStr}' (expected positive natural number)"
  | "--enable-guesses" :: rest, o => parse rest { o with enableGuesses := true }
  | "--skip-aiur-eval" :: rest, o => parse rest { o with skipAiurEval := true }
  | "--skip-shape-check" :: rest, o => parse rest { o with skipShapeCheck := true }
  | "--require-shape-check" :: rest, o => parse rest { o with requireShapeCheck := true }
  | "--auto-group" :: rest, o => parse rest { o with autoGroup := true }
  | "--auto-group-dense" :: rest, o => parse rest { o with autoGroup := true, autoGroupDense := true }
  | "--auto-group-cold-rows" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with autoGroup := true, autoGroupDense := true, autoGroupColdRows := n }
    | none => .error s!"invalid --auto-group-cold-rows '{nStr}' (expected natural number)"
  | "--auto-group-max-members" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n < 2 then .error "--auto-group-max-members must be >= 2"
      else parse rest { o with autoGroup := true, autoGroupMaxMembers := n }
    | none => .error s!"invalid --auto-group-max-members '{nStr}' (expected natural number >= 2)"
  | "--auto-group-policy" :: pol :: rest, o =>
    match Driver.AutoGroupPolicy.ofString? pol with
    | some p => parse rest { o with autoGroup := true, autoGroupPolicy := p, autoGroupPolicyExplicit := true }
    | none => .error s!"invalid --auto-group-policy '{pol}' (expected conservative, balanced, shrink, or gpu)"
  | "--auto-group-budget-bps" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with autoGroup := true, autoGroupBudgetBps := n }
    | none => .error s!"invalid --auto-group-budget-bps '{nStr}' (expected natural number)"
  | "--profile-rows" :: path :: rest, o =>
    let policy := if o.autoGroupPolicyExplicit then o.autoGroupPolicy else .balanced
    parse rest { o with autoGroup := true, autoGroupPolicy := policy, profileRows := some path }
  | "--hot-row-threshold" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n == 0 then .error "--hot-row-threshold must be positive (>= 1)"
      else parse rest { o with hotRowThreshold := n }
    | none => .error s!"invalid --hot-row-threshold '{nStr}' (expected positive natural number)"
  | "--cold-row-threshold" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with coldRowThreshold := n }
    | none => .error s!"invalid --cold-row-threshold '{nStr}' (expected natural number)"
  | "--max-hot-chips" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with maxHotChips := n, maxHotChipsExplicit := true }
    | none => .error s!"invalid --max-hot-chips '{nStr}' (expected natural number, 0 = unlimited)"
  | "--auto-group-jp-affinity" :: rest, o => parse rest { o with autoGroupJpAffinity := true }
  | "--group-plan" :: path :: rest, o => parse rest { o with groupPlan := some path }
  | "--schedule" :: path :: rest, o => parse rest { o with schedule := some path }
  | "--no-inline" :: rest, o => parse rest { o with noInline := true }
  | "--inline-max-nodes" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with inlineMaxNodes := some n }
    | none => .error s!"invalid --inline-max-nodes '{nStr}' (expected natural number)"
  | "--front-noinline" :: rest, o => parse rest { o with frontNoInline := some true }
  | "--no-front-noinline" :: rest, o => parse rest { o with frontNoInline := some false }
  | "--pair-table" :: rest, o => parse rest { o with pairTable := true }
  | "--stats" :: rest, o => parse rest { o with stats := true }
  | "--entry-name" :: name :: rest, o => parse rest { o with entryName := some name, entryNameExplicit := true }
  | "--assert-ok" :: rest, o => parse rest { o with assertOk := true, assertOkExplicit := true }
  | "--emulate-goldilocks" :: rest, o => parse rest { o with emulateGoldilocks := true }
  | "--link-blake3" :: rest, o => parse rest { o with linkBlake3 := true, linkBlake3Explicit := true }
  | "--blake3-narrow" :: rest, o => parse rest { o with blake3Narrow := true }
  | "--blake3-g-call" :: rest, o => parse rest { o with blake3GCall := true }
  | "--witness-io" :: rest, o => parse rest { o with witnessIO := true, witnessIOExplicit := true }
  | "--max-ixe-bytes" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n == 0 then .error "--max-ixe-bytes must be positive (>= 1)"
      else parse rest { o with maxIxeBytes := n }
    | none => .error s!"invalid --max-ixe-bytes '{nStr}' (expected positive natural number)"
  | "--max-back-work" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n == 0 then .error "--max-back-work must be positive (>= 1)"
      else parse rest { o with maxBackWork := n }
    | none => .error s!"invalid --max-back-work '{nStr}' (expected positive natural number)"
  | "--anf-inline-size" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with anfInlineSize := some n }
    | none => .error s!"invalid --anf-inline-size '{nStr}' (expected natural number)"
  | "--anf-inline-rounds" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with anfInlineRounds := some n }
    | none => .error s!"invalid --anf-inline-rounds '{nStr}' (expected natural number)"
  | "--anf-max-specs" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with anfMaxSpecs := some n }
    | none => .error s!"invalid --anf-max-specs '{nStr}' (expected natural number)"
  | "--dict-spec" :: rest, o => parse rest { o with dictSpecFirst := true }
  | "--no-fuel-erase" :: rest, o => parse rest { o with fuelErase := false }
  | "--fuel-erase-min" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with fuelEraseMin := n, fuelEraseMinExplicit := true }
    | none => .error s!"invalid --fuel-erase-min '{nStr}' (expected natural number)"
  | "--no-dead-field-erase" :: rest, o => parse rest { o with deadFieldErase := false }
  | "--const-fold" :: rest, o => parse rest { o with constFold := true, constFoldExplicit := true }
  | "--no-const-fold" :: rest, o => parse rest { o with constFold := false, constFoldExplicit := true }
  | "--no-embedded-meta" :: rest, o => parse rest { o with embeddedMeta := false }
  | "--certified-compile" :: rest, o => parse rest { o with certifiedCompile := true, certifiedCompileExplicit := true }
  | "--certified-build" :: rest, o =>
    parse rest { o with certifiedBuild := true, certifiedBuildExplicit := true, uncertified := false }
  | "--uncertified" :: rest, o =>
    parse rest { o with uncertified := true, certifiedBuild := false, certifiedBuildExplicit := false }
  | "--certified-link" :: rest, o => parse rest { o with certifiedLink := true, certifiedLinkExplicit := true }
  | "--certified-word-prims" :: rest, o => parse rest { o with certifiedWordPrimsOnly := true, certifiedWordPrimsExplicit := true }
  | "--no-certified-word-prims" :: rest, o => parse rest { o with certifiedWordPrimsOnly := false, certifiedWordPrimsExplicit := true }
  | "--grounded-front" :: rest, o => parse rest { o with groundedFront := true }
  | "--params-entry" :: rest, o => parse rest { o with paramsEntry := true, paramsEntryExplicit := true, typed := true, typedExplicit := true }
  | "--no-params-entry" :: rest, o => parse rest { o with paramsEntry := false, paramsEntryExplicit := true }
  | "--uncertified-allow-library-mismatch" :: rest, o =>
    parse rest { o with uncertifiedAllowLibraryMismatch := true }
  | "--check-enables" :: rest, o => parse rest { o with checkEnables := true }
  | "--max-degree" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with maxDegree := some n }
    | none => .error s!"invalid --max-degree '{nStr}' (expected natural number)"
  | "--drop-intrinsics" :: ps :: rest, o =>
    parse rest { o with dropIntrinsics := (ps.splitOn ",").filter (· != "") }
  | "--certified-bindings-allowlist" :: path :: rest, o =>
    parse rest { o with certifiedBindingsAllowlist := some path }
  | "--certified-bindings-allowlist-digest" :: hex :: rest, o => do
    let d ← CertifiedBuild.parseHexDigest64 "--certified-bindings-allowlist-digest" hex
    parse rest { o with certifiedBindingsAllowlistDigest := some d }
  | "--expected-root-address" :: hex :: rest, o => do
    let a ← CertifiedBuild.parseHexDigest64 "--expected-root-address" hex
    parse rest { o with expectedRootAddress := some a }
  | "--row-cap" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with rowCap := some n }
    | none => .error s!"invalid --row-cap '{nStr}' (expected natural number)"
  | "--auto-vectorize" :: rest, o =>
    parse rest { o with autoVectorize := true }
  | "--vec-slot-mode" :: modeStr :: rest, o =>
    match parseVecSlotMode? modeStr with
    | some mode => parse rest { o with vecSlotMode := mode }
    | none => .error s!"invalid --vec-slot-mode '{modeStr}' (expected pinned, streamed-zeros, or streamed)"
  | "--vec-max-width" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n < 3 then .error "--vec-max-width must be >= 3"
      else parse rest { o with vecMaxWidth := n }
    | none => .error s!"invalid --vec-max-width '{nStr}' (expected natural number >= 3)"
  | "--vec-max-lanes" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n < 2 then .error "--vec-max-lanes must be >= 2"
      else parse rest { o with vecMaxLanes := n }
    | none => .error s!"invalid --vec-max-lanes '{nStr}' (expected natural number >= 2)"
  | "--vec-max-total-width" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n < 8 then .error "--vec-max-total-width must be >= 8"
      else parse rest { o with vecMaxTotalWidth := n }
    | none => .error s!"invalid --vec-max-total-width '{nStr}' (expected natural number >= 8)"
  | "--vec-max-slots" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n == 0 then .error "--vec-max-slots must be positive (>= 1)"
      else parse rest { o with vecMaxSlots := n }
    | none => .error s!"invalid --vec-max-slots '{nStr}' (expected positive natural number)"
  | "--vec-min-rows" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with vecMinRows := n }
    | none => .error s!"invalid --vec-min-rows '{nStr}' (expected natural number)"
  | "--vec-aggr-col-ops" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with vecAggrColOps := n }
    | none => .error s!"invalid --vec-aggr-col-ops '{nStr}' (expected natural number)"
  | "--vec-allow-q4" :: rest, o =>
    parse rest { o with vecAllowQ4 := true }
  | "--vec-ungroup-narrow" :: rest, o =>
    parse rest { o with vecUngroupNarrow := true }
  | "--vec-max-chips" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with vecMaxChips := n, vecMaxChipsExplicit := true }
    | none => .error s!"invalid --vec-max-chips '{nStr}' (expected natural number, 0 = unlimited)"
  | "--vec-profile" :: path :: rest, o =>
    parse rest { o with vecProfile := some path }
  | "--vectorize-plan" :: path :: rest, o =>
    parse rest { o with vectorizePlan := some path }
  | "--vec-out" :: path :: rest, o =>
    parse rest { o with vecOut := some path }
  | "verify-ixvm-pin" :: rest, o =>
    let o' := if o.preset?.isNone then { o with preset? := some "ixvm" } else o
    parse rest o'
  | "--verify-pin" :: path :: rest, o =>
    parse rest { o with verifyPin := some path }
  | "--pin-json" :: path :: rest, o =>
    parse rest { o with pinJson := some path }
  | "--vk-file" :: path :: rest, o =>
    parse rest { o with vkFile := some path }
  | "--vk-blake3" :: hex :: rest, o => do
    let d ← CertifiedBuild.parseHexDigest64 "--vk-blake3" hex
    parse rest { o with vkBlake3 := some d }
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"unknown option {arg}"
    else if o.closure.isNone then parse rest { o with closure := some arg }
    else .error s!"unexpected argument {arg}"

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

/-- `l` with its linked `Blake3` library module replaced by `Aiur.Library.Blake3Narrow`'s,
whose `g_function` is a separate callable that the tiling export can place in a wide unit. -/
def withBlake3Narrow (l : Driver.TypedLinked) : Except String Driver.TypedLinked := do
  let some m := (Aiur.Library.Blake3Narrow.declarations.toField Driver.F).modules.find?
      (·.name == "Blake3")
    | throw "Aiur.Library.Blake3Narrow declares no Blake3 module"
  unless l.program.modules.any (·.name == "Blake3") do return l
  let program := { l.program with
    modules := l.program.modules.map fun x => if x.name == "Blake3" then m else x }
  let prepared ← Aiur.Modules.prepareWithKey ZMod.val program [l.entry]
  return { l with program, prepared }

/-- `l` with `Blake3::g_function` of its linked `Blake3` library module compiled as a called
chip instead of being expanded into each caller. `isInline` is circuit-only (execution makes an
ordinary call either way), and the library bodies are unchanged, so `Blake3Spec.checkBlake3World`
still applies to the result. -/
def withBlake3GCall (l : Driver.TypedLinked) : Except String Driver.TypedLinked := do
  unless l.program.modules.any (·.name == "Blake3") do return l
  let flip (m : Aiur.Modules.Module Driver.F) : Aiur.Modules.Module Driver.F :=
    match m.body with
    | .definitions d =>
      { m with body := .definitions { d with program := { d.program with
          functions := d.program.functions.map fun f =>
            if f.name == "g_function" || f.name == "Blake3::g_function" then
              { f with isInline := false } else f } } }
    | .alias _ => m
  let program := { l.program with
    modules := l.program.modules.map fun x => if x.name == "Blake3" then flip x else x }
  let prepared ← Aiur.Modules.prepareWithKey ZMod.val program [l.entry]
  return { l with program, prepared }

def Options.isCertifiedAggr (o : Options) : Bool :=
  o.aggrEntry? == some .envelope || o.aggrEntry? == some .envelopeSplit ||
    o.aggrEntry? == some .envelopeSplitFixed || o.aggrEntry? == some .envelopeSplitFixed8

def Options.certifiedGuardedLimbs (o : Options) : Bool :=
  o.certifiedBuild && (o.recursiveEntry || o.isCertifiedAggr) &&
    (o.fastGoldilocksLimbs || o.fastGoldilocksAdd) && (!o.inlineFuse || o.fieldLower) &&
    !o.partialEval && !o.streamElim && !o.emulateGoldilocks && o.field == .goldilocks

/-- Pure certified-build policy check (`B-5`): returns `some errMsg` whenever `o.certifiedBuild`
is active together with an incompatible flag, or `none` if the option combination is certified. -/
def certifiedPolicyError? (o : Options) : Option String :=
  if !o.certifiedBuild then none
  else if o.uncertifiedAllowLibraryMismatch then
    some "ixcc-aiur: certified build forbids --uncertified-allow-library-mismatch (the library world verdict is part of the certified chain; pass --uncertified to opt out); no package written"
  else if o.blake3Narrow then
    some "ixcc-aiur: certified build forbids --blake3-narrow (no Blake3Spec world check for the narrow library; pass --uncertified to opt out); no package written"
  else if o.aggrEntry?.isSome && !o.isCertifiedAggr then
    some "ixcc-aiur: certified build does not cover the --aggr-*-entry ABIs other than --aggr-envelope-entry / --aggr-split-entry / --aggr-split-fixed-entry (pass --uncertified to opt out); no package written"
  else if o.recursiveEntry && o.entryName.isNone then
    some "ixcc-aiur: certified --recursive-entry requires --entry-name (the public alias the entry ABI checks); no package written"
  else if o.recursiveEntry &&
      ((o.inlineFuse && !o.fieldLower) || o.partialEval || o.streamElim ||
        ((o.fastGoldilocksLimbs || o.fastGoldilocksAdd) && !o.certifiedGuardedLimbs)) then
    some "ixcc-aiur: certified --recursive-entry covers the unfused build, with or without --field-lower, and --inline-fuse only together with --field-lower (--partial-eval and --stream-elim are unsupported); no package written"
  else if o.isCertifiedAggr &&
      ((o.inlineFuse && !o.fieldLower) || o.partialEval || o.streamElim ||
        ((o.fastGoldilocksLimbs || o.fastGoldilocksAdd) && !o.certifiedGuardedLimbs)) then
    some "ixcc-aiur: certified aggregation entry covers the unfused build, with or without --field-lower, and --inline-fuse only together with --field-lower (--partial-eval and --stream-elim are unsupported); no package written"
  else if o.field.isWide then
    some "ixcc-aiur: certified build is only supported for --field goldilocks (pass --uncertified for wide fields); no package written"
  else if o.enableGuesses then
    some "ixcc-aiur: certified build forbids unproved --enable-guesses (pass --uncertified to opt out); no package written"
  else if (o.fastGoldilocksLimbs || o.fastGoldilocksAdd) && !o.certifiedGuardedLimbs then
    some "ixcc-aiur: guarded Goldilocks requires a certified recursive or aggregation envelope/split entry (with --field-lower if --inline-fuse is enabled); no package written"
  else if o.partialEval ||
      (o.fieldLower && !o.recursiveEntry && !o.isCertifiedAggr) then
    some "ixcc-aiur: certified build forbids unproved --partial-eval / --field-lower (pass --uncertified to opt out); no package written"
  else if (o.autoVectorize || o.vectorizePlan.isSome) &&
      o.vecMaxLanes > Aiur.Optimized.Vectorize.maxVectorizedLanes then
    some s!"ixcc-aiur: certified build requires --vec-max-lanes <= {Aiur.Optimized.Vectorize.maxVectorizedLanes} when --auto-vectorize / --vectorize-plan is enabled, got {o.vecMaxLanes} (pass --uncertified to opt out); no package written"
  else if !o.paramsEntry && !o.isCertifiedAggr && o.constFold then
    some "ixcc-aiur: certified build without --params-entry forbids --const-fold (pass --params-entry or --uncertified); no package written"
  else if !o.paramsEntry && !o.recursiveEntry && !o.isCertifiedAggr &&
      o.inlineFuse then
    some "ixcc-aiur: certified build without --params-entry or --recursive-entry forbids --inline-fuse (pass --params-entry or --uncertified); no package written"
  else if o.streamElim && (!o.paramsEntry || !o.inlineFuse) then
    some "ixcc-aiur: certified --stream-elim requires --params-entry and --inline-fuse (pass --no-stream-elim or --uncertified); no package written"
  else if o.assertOk then
    some "ixcc-aiur: certified build forbids --assert-ok (pass --uncertified for legacy assert-ok runs); no package written"
  else if o.bigNatProofFragment then
    some "ixcc-aiur: certified build forbids --bignat-proof-fragment (pass --uncertified to opt out); no package written"
  else if o.emulateGoldilocks then
    some "ixcc-aiur: certified build forbids --emulate-goldilocks (pass --uncertified to opt out); no package written"
  else if !o.recursiveEntry && o.entryName.isSome &&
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

/-- Option combinations rejected in every build: `--max-degree` reaches only the
`--certified-compile` path (`compileTypedPackageCertifiedIO`); the uncertified compile ignores it. -/
def optionPolicyError? (o : Options) : Option String :=
  if o.tiling2Check?.isSome && !(o.certifiedBuild && (o.recursiveEntry || o.isCertifiedAggr) && o.checkEnables &&
      o.field == .goldilocks && !o.execPackage && o.out.isSome && o.maxDegree.isNone) then
    some "--check-tiling2 needs a certified Goldilocks recursive or envelope program package (-o), per-chip degree budgets, and --check-enables"
  else if o.maxDegree.isSome && !o.certifiedCompile then
    some "ixcc-aiur: --max-degree requires --certified-compile (the uncertified compile path ignores it; use --degree-budget there); no package written"
  else none

/-- Fail-closed certified-build policy check (`B-5`): rejects flags incompatible with the
certified proof chain and directs callers to `--uncertified` for uncertified perf runs. -/
def checkCertifiedPolicy (o : Options) : IO (Option UInt32) := do
  match optionPolicyError? o <|> certifiedPolicyError? o with
  | some msg =>
    IO.eprintln msg
    return some 1
  | none => return none

/-- The world check before a package is written: `some libraryMismatch` when it may be
written, `none` (after printing why) when it may not. `WorldReport.ok` passes with
`libraryMismatch = false`; under `--uncertified-allow-library-mismatch`, an uncertified build
whose only false conjunct is `library` passes with `libraryMismatch = true`. -/
def worldGate (o : Options) (world : Driver.WorldReport) : IO (Option Bool) := do
  if world.ok then return some false
  if o.uncertifiedAllowLibraryMismatch && !o.certifiedBuild && !world.library &&
      world.tables && world.functions && world.refuses then
    IO.eprintln "ixcc-aiur: WARNING: the library world check FAILED; writing an UNCERTIFIED package \
      anyway (--uncertified-allow-library-mismatch); its pin records world_ok false, \
      library_mismatch true"
    return some true
  IO.eprintln "ixcc-aiur: the world check failed; no package written"
  return none

/-- `SmallCast` bound for the compile-time enable check. The tiling export checks at its stage's
own bound, at least the stage's lookup count; this one exceeds every per-chip variable count
`checkEnables` compares against and is below the export bound of any full-size stage. The export's
check remains the one the layout relies on. -/
def enablesCheckBound : Nat := 2 ^ 32

/-- Under `--check-enables`: decode the package `bytes` as the tiling export does and run
`IChip.checkEnables` on every chip. `false` (after naming each rejected chip) when one fails. -/
def enablesGate (o : Options) (bytes : ByteArray) : IO Bool := do
  if !o.checkEnables then return true
  match o.field with
  | .goldilocks => pure ()
  | _ =>
    IO.eprintln "ixcc-aiur: --check-enables supports --field goldilocks only; no package written"
    return false
  let start ← IO.monoMsNow
  let pkg ← match Aiur.Tiling.Ixa.decodePackage (F := Driver.F)
      Aiur.Library.U32.Goldilocks.modulus bytes with
    | .ok pkg => pure pkg
    | .error e =>
      IO.eprintln s!"ixcc-aiur: --check-enables cannot decode the package: {e}; no package written"
      return false
  let tasks ← pkg.chips.mapM fun x => IO.asTask (prio := .dedicated) do
    let t0 ← IO.monoMsNow
    -- `t0` keeps the check from being hoisted out of the timed region.
    let ok := t0 != 0 && x.checkEnables enablesCheckBound
    return (x, ok, (← IO.monoMsNow) - t0)
  let verdicts ← tasks.mapM fun t => IO.ofExcept t.get
  for (x, _, ms) in verdicts do
    if ms > 60000 then IO.println s!"check-enables: {x.name} took {ms} ms"
  let rejected := verdicts.filterMap fun (x, ok, _) => if ok then none else some x
  for x in rejected do IO.eprintln s!"checkEnables rejects {x.name}"
  IO.println s!"check-enables: {pkg.chips.size - rejected.size}/{pkg.chips.size} chips certified \
    at bound 2^32 ({(← IO.monoMsNow) - start} ms)"
  unless rejected.isEmpty do
    IO.eprintln s!"ixcc-aiur: --check-enables rejected {rejected.size} chip(s); no package written"
  return rejected.isEmpty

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
    (byteListElim : Bool := false) (libraryMismatch : Bool := false)
    (scheduleBlake3? : Option String := none) (checkedEnables : Bool := false)
    (tiling2Link? : Option Lean.Json := none) : IO Unit := do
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
  let pin := pin.setObjVal! "schedule_blake3"
    (match scheduleBlake3? with
     | some h => .str h
     | none => .null)
  let pin := match groundCheckOk? with
    | some ok => pin.setObjVal! "ground_check_ok" ok
    | none => pin
  let pin := if paramsStreamEntry then pin.setObjVal! "params_stream_entry" true else pin
  let pin := if checkedEnables then pin.setObjVal! "checked_enables" true else pin
  let pin := match tiling2Link? with
    | some link => pin.setObjVal! "tiling2_link" link
    | none => pin
  let pin := if byteListElim then pin.setObjVal! "byte_list_elim" true else pin
  let pin := if libraryMismatch then
      (pin.setObjVal! "world_ok" false).setObjVal! "library_mismatch" true
    else pin
  let pin := if recursiveEntry then pin.setObjVal! "recursive_entry" true else pin
  let pin := if bigNatProofFragment then pin.setObjVal! "bignat_proof_fragment" true else pin
  let pin := match aggrEntry? with
    | some .envelope => pin.setObjVal! "aggregation_envelope_version" 1
    | some .envelopeSplit => pin.setObjVal! "aggregation_split_envelope_version" 1
    | some .envelopeSplitFixed | some .envelopeSplitFixed8 =>
      (pin.setObjVal! "aggregation_split_envelope_version" 1).setObjVal! "fixed_ixvm_key" true
    | some .rangeLeaf => pin.setObjVal! "aggregation_range_shape" 10
    | some .wrapIxvm => pin.setObjVal! "aggregation_wrap_shape" 0
    | some .wrapAggregate => pin.setObjVal! "aggregation_wrap_shape" 1
    | some e@(.pairFlat ..) | some e@(.pairTree ..) =>
      pin.setObjVal! "aggregation_pair_shape" (e.shape?.getD 0)
    | none => pin
  let pinPath := s!"{path}.pin.json"
  IO.FS.writeFile pinPath (pin.pretty ++ "\n")
  let certLabel := if certifiedBuild then "CERTIFIED"
    else if libraryMismatch then "UNCERTIFIED, LIBRARY MISMATCH" else "UNCERTIFIED"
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
      maxHotChips := o.maxHotChips
      gpuBudgetBps := o.autoGroupBudgetBps
    }
  | none =>
    pure {
      rows? := none
      hotRowThreshold := o.hotRowThreshold
      coldRowThreshold := o.coldRowThreshold
      maxHotChips := o.maxHotChips
      gpuBudgetBps := o.autoGroupBudgetBps
    }

#guard
  match parse ["--profile-rows", "prof.json"] {} with
  | .ok o => o.autoGroup && o.autoGroupPolicy == .balanced && o.profileRows == some "prof.json"
  | .error _ => false

#guard
  match parse ["--preset", "ixvm", "--auto-vectorize"] {} with
  | .ok o => o.maxHotChips == 0 && o.vecMaxChips == 0
  | .error _ => false

#guard
  match parse ["--preset", "ixvm", "--auto-group-policy", "shrink", "--auto-vectorize"] {} with
  | .ok o => o.maxHotChips == 0 && o.vecMaxChips == 0
  | .error _ => false

#guard
  match parse ["--aggr-split-fixed-entry", "--auto-vectorize"] {} with
  | .ok o => o.maxHotChips == 48 && o.vecMaxChips == 40
  | .error _ => false

#guard
  match parse ["--aggr-split-fixed-entry", "--auto-vectorize", "--max-hot-chips", "0", "--vec-max-chips", "16"] {} with
  | .ok o => o.maxHotChips == 0 && o.vecMaxChips == 16
  | .error _ => false

#guard
  match parse ["--auto-group-policy", "shrink", "--profile-rows", "prof.json",
               "--hot-row-threshold", "512", "--cold-row-threshold", "32"] {} with
  | .ok o => o.autoGroup && o.autoGroupPolicy == .shrink &&
      o.hotRowThreshold == 512 && o.coldRowThreshold == 32
  | .error _ => false

#guard (parse ["--hot-row-threshold", "0"] {}).isOk == false
#guard (parse ["--cold-row-threshold", "abc"] {}).isOk == false

def runTypedWide (o : Options) (front : Driver.Front) (baseSched : Schedule.CircuitSchedule)
    (closureBytes : ByteArray) (equationsBytes? : Option ByteArray)
    (groundCheckOk? : Option Bool := none)
    (certifiedBindingsAllowlistDigest? : Option String := none)
    (scheduleBlake3? : Option String := none) : IO UInt32 := do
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
    let some libraryMismatch ← worldGate o world | return 1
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
    unless (← enablesGate o compiled.bytes) do return 1
    writePackageAndPin path closureBytes equationsBytes? front.userNames 0 entry
      (o.args.getD []) compiled elapsed o.stats o.certifiedBuild o.constFold
      (rootAddr? := rootAddr?) (shapeOk? := shapeOk?) (shapeCanonOk? := shapeCanonOk?)
      (bigNatProofFragment := o.bigNatProofFragment) (groundCheckOk? := groundCheckOk?)
      (certifiedBindingsAllowlistDigest? := certifiedBindingsAllowlistDigest?)
      (libraryMismatch := libraryMismatch) (scheduleBlake3? := scheduleBlake3?) (checkedEnables := o.checkEnables)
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

#guard
  let sample : Ix.Cert.MultiStark.FixedTables.Source :=
    { tables := #[#[#[1, 2], #[3, 4]], #[#[5]]], maps := #[(0, 1)] }
  match Ix.Cert.MultiStark.FixedTables.Source.ofBytes (encodeFixedSource sample) with
  | some decoded => decoded.tables == sample.tables && decoded.maps == sample.maps
  | none => false

private def parsePinDigest32? (j : Lean.Json) (field : String) : Option ByteArray :=
  match j.getObjValAs? String field with
  | .ok hex =>
    match CertifiedBuild.parseHexDigest64 field hex with
    | .ok addr => some addr.hash
    | .error _ => none
  | .error _ => none

private def digestBytesToHex (b : ByteArray) : String :=
  if h : b.size = 32 then (Ixon.Address.mk b h).toHex
  else s!"<len={b.size}>"

/-- **`IX-3` Per-Artifact Theorem-Hypothesis Evaluator (`--verify-pin` / `verify-ixvm-pin`)**:
Loads the compiled `.ixa` package and `.pin.json` (plus optional `--vk-file` / `--vk-blake3`),
constructs the certified per-chip `ProgramBridge.CompiledCertOfPerChip` over the linked program
with `Driver.resolveCertifiedGroupsIO` + `l.prepared.exportExecutionFromInlined`, derives the
verifying key via `formalKeyOfCertPerChip`, evaluates EVERY per-artifact hypothesis of the shipped
per-chip `IxVM-C` theorems, prints `true`/`false` for each check, and returns exit code `0` iff
ALL checks pass. -/
def verifyIxvmPinIO (o : Options) (linked : Driver.TypedLinked)
    (sched : Schedule.CircuitSchedule) (pkgPath : String) : IO UInt32 := do
  let pinPath := o.pinJson.getD s!"{pkgPath}.pin.json"
  let packageBytes ← IO.FS.readBinFile pkgPath
  let pinText ← IO.FS.readFile pinPath
  let pinJson ← IO.ofExcept (Lean.Json.parse pinText)
  let pinnedPkgDigest? := parsePinDigest32? pinJson "package_blake3"
  let pinnedVkDigest? :=
    match o.vkBlake3 with
    | some a => some a.hash
    | none => parsePinDigest32? pinJson "vk_blake3"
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
  let pCfg : Ix.Cert.ProgramBridge.PerChipConfig := {
    config := sched.aiurConfig
    perChipDegreeBudget := true
    logBlowup := o.logBlowup
    extDegree := Aiur.Optimized.DegreeBudget.v6ExtDegree
    isZk := false
  }
  let source := linked.prepared.environment.source
  let specialized ← IO.ofExcept (Aiur.Generic.specializeWithKey ZMod.val source [entry])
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
    let actualPkgDigest := (Blake3.Pure.hash packageBytes).val
    let pkgDigestMatchesPin :=
      match pinnedPkgDigest? with
      | some d => actualPkgDigest.data == d.data
      | none => false
    let packageBytesPerChipOk :=
      Ix.Cert.ProgramBridge.checkCompiledIxVMPackageBytesPerChip pc ex packageBytes
    let rootChecksFields8Ok :=
      IxCCAiur.IxVM.CompiledChain.rootChecksFields8B pc.cert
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
    match Ix.Cert.ProgramBridge.formalKeyOfCertPerChip pc ex entryIdx with
    | .error err =>
      IO.println s!"entry_matches_linked: {entryMatchesLinked}"
      IO.println s!"package_bytes_per_chip_ok: {packageBytesPerChipOk}"
      IO.println s!"pkg_blake3_matches_pin: {pkgDigestMatchesPin}"
      IO.println s!"root_checks_fields8_ok: {rootChecksFields8Ok}"
      IO.println s!"h_depth_cap_ok: {hDepthCapOk}"
      IO.println s!"h_hfuel_ok: {hHfuelOk}"
      IO.println s!"formal_key_ok: false ({err})"
      IO.println "verify_ixvm_pin_all_ok: false"
      return 1
    | .ok key =>
      let vkBytesLean := CertiFri.P3.Wire.encodeKey key
      let vkBytes ←
        match o.vkFile with
        | some vkPath => IO.FS.readBinFile vkPath
        | none => pure vkBytesLean
      let leanVkDigest := (Blake3.Pure.hash vkBytesLean).val
      let actualVkDigest := (Blake3.Pure.hash vkBytes).val
      let vkDigestMatchesPin :=
        match pinnedVkDigest? with
        | some d => leanVkDigest.data == d.data && actualVkDigest.data == d.data
        | none => false
      let decodeKeyOk :=
        match CertiFri.P3.Wire.decodeKey vkBytes with
        | some decoded => (CertiFri.P3.Wire.encodeKey decoded).data == vkBytesLean.data
        | none => false
      let fixedSrc := Ix.Cert.MultiStark.FormalKey.fixedSourceOf ZMod.val bc
      let sourceBytes := encodeFixedSource fixedSrc
      let keyPinPerChipOk :=
        match pinnedPkgDigest?, pinnedVkDigest? with
        | some dp, some dv =>
          Ix.Cert.ProgramBridge.checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes
            sourceBytes dp dv
        | _, _ => false
      let toPinnedSystemOk := key.toPinnedSystem.isSome
      let pinnedKeyOk := Ix.Cert.MultiStark.Pinned.keyOk key
      let keyedBaseOk := Ix.Cert.MultiStark.Pinned.keyedBaseOk key
      let keyedPlainOk := Ix.Cert.MultiStark.Pinned.keyedPlainOk key
      let noFixedOkFalse := !Ix.Cert.MultiStark.Pinned.noFixedOk key
      let fixedTraceOkBool :=
        match key.toPinnedSystem with
        | some sys =>
          Ix.Cert.MultiStark.FixedTables.fixedTraceOkExec sys
            (Ix.Cert.MultiStark.FixedTables.fixedTrace sys fixedSrc.fixedTables)
        | none => false
      let logBlowupEq2 := key.params.logBlowup == 2
      let numQueriesGe128 := decide (128 ≤ key.params.numQueries)
      let queryPowBitsEq20 := key.params.queryPowBits == 20
      let allOk :=
        entryMatchesLinked &&
        pkgDigestMatchesPin &&
        vkDigestMatchesPin &&
        decodeKeyOk &&
        toPinnedSystemOk &&
        packageBytesPerChipOk &&
        keyPinPerChipOk &&
        rootChecksFields8Ok &&
        pinnedKeyOk &&
        keyedBaseOk &&
        keyedPlainOk &&
        noFixedOkFalse &&
        fixedTraceOkBool &&
        logBlowupEq2 &&
        numQueriesGe128 &&
        queryPowBitsEq20 &&
        hDepthCapOk &&
        hHfuelOk
      IO.println s!"actual_pkg_blake3: {digestBytesToHex actualPkgDigest}"
      IO.println s!"lean_vk_blake3: {digestBytesToHex leanVkDigest}"
      IO.println s!"entry_matches_linked: {entryMatchesLinked}"
      IO.println s!"formal_key_ok: true"
      IO.println s!"vk_blake3_matches_pin: {vkDigestMatchesPin}"
      IO.println s!"pkg_blake3_matches_pin: {pkgDigestMatchesPin}"
      IO.println s!"decode_key_ok: {decodeKeyOk}"
      IO.println s!"to_pinned_system_ok: {toPinnedSystemOk}"
      IO.println s!"package_bytes_per_chip_ok: {packageBytesPerChipOk}"
      IO.println s!"check_compiled_ixvm_key_pin_per_chip: {keyPinPerChipOk}"
      IO.println s!"root_checks_fields8_ok: {rootChecksFields8Ok}"
      IO.println s!"pinned_key_ok: {pinnedKeyOk}"
      IO.println s!"pinned_keyed_base_ok: {keyedBaseOk}"
      IO.println s!"pinned_keyed_plain_ok: {keyedPlainOk}"
      IO.println s!"pinned_no_fixed_ok_false: {noFixedOkFalse}"
      IO.println s!"fixed_trace_ok: {fixedTraceOkBool}"
      IO.println s!"log_blowup_eq_2: {logBlowupEq2}"
      IO.println s!"num_queries_ge_128: {numQueriesGe128}"
      IO.println s!"query_pow_bits_eq_20: {queryPowBitsEq20}"
      IO.println s!"h_depth_cap_ok: {hDepthCapOk}"
      IO.println s!"h_hfuel_ok: {hHfuelOk}"
      IO.println s!"verify_ixvm_pin_all_ok: {allOk}"
      return if allOk then 0 else 1

/-- Write `PATH.names.json`: the source constant of each FIR function, keyed by its Aiur chip
name (`fN`; join-point chips `jN_M` belong to `fN`). Functions without a source constant
(specialisations, wrappers, generated adapters) are omitted. -/
def writeFunNames (path : String) (front : Driver.Front) (fir : Fir.Program) : IO Unit := do
  let addrNames : Std.HashMap Ixon.Address String :=
    match IxCC.Src.AutoHints.extractNamedMap front.input.env with
    | .ok nmMap => nmMap.fold (init := {}) fun m nm a => m.insert a nm
    | .error _ => {}
  let rows : List (String × Lean.Json) := fir.funList.filterMap fun (fid, fd) => do
    let cid ← Driver.gkeySourceCId? fd.key
    let entry ← front.levels.src.entry? cid
    let nm ← addrNames[entry.addr]?
    pure (Lower.funName fid, Lean.Json.str nm)
  IO.FS.writeFile s!"{path}.names.json" (Lean.Json.mkObj rows).pretty

/-- Intrinsic prefixes a certified field-lowered recursive or envelope entry keeps for the field-lowering entry
gate to check (`checkNativeFieldBinding`, `checkB3MAllBindings`) instead of the allowlist. -/
def certifiedFieldKeepPrefixes : List String :=
  [ "field."
  , "blake3.compress"
  , "blake3.mmcs_compress"
  , "goldilocks.ext_add"
  , "goldilocks.ext_sub"
  , "goldilocks.ext_mul"
  , "goldilocks.to_u64_bytes"
  , "goldilocks.ro_fold2pt"
  , "goldilocks.ro_fold3pt" ]

def certifiedFieldKeepForOptions (o : Options) : List String :=
  let base :=
    if o.certifiedBuild && (o.recursiveEntry || o.isCertifiedAggr) &&
        (o.fieldLower || o.certifiedGuardedLimbs) then
      if o.fastGoldilocksLimbs then certifiedFieldKeepPrefixes
      else ["field.", "blake3.compress", "blake3.mmcs_compress"]
    else []
  if o.certifiedBuild && (o.aggrEntry? == some .envelopeSplitFixed || o.aggrEntry? == some .envelopeSplitFixed8) then
    base ++ ["fixed_ixvm."]
  else base

/-- Every kept binding must be applied. A scheduled address that a function of the closure
carries but no bound function does, or a `blake3.` intrinsic that the schedule names but no
function is bound to, is an error instead of being compiled as ordinary code. Addresses outside
the closure are not this program's bindings and are only counted. `fieldFns` are the
field-lowering bindings. On success: the applied bindings per intrinsic and the ignored count. -/
def keptBindingCheck (linked : Driver.TypedLinked) (front : Driver.Front)
    (baseSched : Schedule.CircuitSchedule) (fieldFns : List FieldLower.FieldBinding)
    (guarded : List Fir.FunId := []) :
    Except String (List (String × Nat) × Nat) :=
  let addrOf (fid : Fir.FunId) : Option Ixon.Address :=
    (linked.firWork.fun? fid).bind (Driver.funAddress? front.levels.src)
  let fieldFids := fieldFns.filterMap fun b => (b.fnName.drop 1).toNat?
  let boundAddrs := (linked.boundFunIds ++ fieldFids ++ guarded).filterMap addrOf
  let closureAddrs := linked.firWork.funList.filterMap fun (fid, _) => addrOf fid
  let keptPrefixes := certifiedFieldKeepPrefixes ++ ["fixed_ixvm."]
  let kept := baseSched.byAddress.filterMap fun (a, fs) =>
    match fs.intrinsic with
    | some nm => if keptPrefixes.any (nm.startsWith ·) then some (a, nm) else none
    | none => none
  let unbound := kept.filterMap fun (a, nm) =>
    if closureAddrs.contains a && !boundAddrs.contains a then some nm else none
  let unusedB3 := (kept.filter fun (_, nm) =>
      nm.startsWith "blake3." && !kept.any fun (a', nm') => nm' == nm && boundAddrs.contains a').map
    (·.2)
  if unbound.isEmpty && unusedB3.isEmpty then
    let applied := kept.filter fun (a, _) => boundAddrs.contains a
    let names := (applied.map (·.2)).eraseDups.toArray.qsort (· < ·) |>.toList
    let counts := names.map fun nm => (nm, (applied.filter (·.2 == nm)).length)
    .ok (counts, (kept.filter fun (a, _) => !closureAddrs.contains a).length)
  else .error s!"scheduled binding(s) not applied: in the closure but unbound {unbound.eraseDups}, \
    bound to no function {unusedB3.eraseDups}"

/-- Applied intrinsics and Blake3 witnesses checked for a structured entry. -/
def certifiedBindingsLine (rep : List (String × Nat) × Nat)
    (wits : List CertifiedBlake3MmcsBinding.B3WitM) : String :=
  let nU32 := (wits.filter fun | .compress (.u32 _) => true | _ => false).length
  let nField := (wits.filter fun | .compress (.field _) => true | _ => false).length
  let nMmcs := (wits.filter fun | .mmcs _ => true | _ => false).length
  s!"certified-bindings: applied \{{",".intercalate (rep.1.map fun (n, k) => s!"{n}={k}")}}, \
    ignored-out-of-closure {rep.2}, witnesses \{compress-u32={nU32},compress-field={nField},mmcs={nMmcs}}"

def runTyped (o : Options) (front : Driver.Front) (baseSched : Schedule.CircuitSchedule)
    (closureBytes : ByteArray) (equationsBytes? : Option ByteArray)
    (groundCheckOk? : Option Bool := none)
    (certifiedAllowlist : CertifiedBindings23.CertifiedBindingAllowlist := [])
    (certifiedBindingsAllowlistDigest? : Option String := none)
    (scheduleBlake3? : Option String := none) (keyCheck? : Option Tiling2Check := none) : IO UInt32 := do
  if o.paramsStreamEntry then
    IO.eprintln "ixcc-aiur: --params-stream-entry is retired in favor of the certified --params-entry ABI; pass --params-entry instead; no package written"
    return 1
  if [o.paramsEntry, o.recursiveEntry, o.aggrEntry?.isSome].count true > 1 then
    IO.eprintln "ixcc-aiur: choose one structured entry ABI (--params-entry, --recursive-entry, --aggr-*-entry)"
    return 2
  let aggregation := o.aggrEntry?.isSome
  let structured := o.recursiveEntry || aggregation
  if (o.aggrEntry? == some .envelopeSplitFixed || o.aggrEntry? == some .envelopeSplitFixed8) && o.ixvmTables?.isNone then
    IO.eprintln "ixcc-aiur: --aggr-split-fixed-entry requires --ixvm-tables FILE.json"
    return 2
  if let some code ← checkCertifiedPolicy o then
    return code
  let fixedTables? ← match o.ixvmTables? with
    | none => pure none
    | some path => some <$> FixedIxvmLink.FlatFixedTables.loadJsonFile path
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
      certifiedBindingsAllowlistDigest? scheduleBlake3?
  let fir := front.userFir
  let sched : Schedule.CircuitSchedule := {
    baseSched with
    autoInline := if o.noInline then false else baseSched.autoInline
    inlineMaxNodes := o.inlineMaxNodes.getD baseSched.inlineMaxNodes
    rangeCheck := if o.pairTable then .pairTable else baseSched.rangeCheck
  }
  let autoGroupProfile ← loadAutoGroupProfile o
  let profileRows := autoGroupProfile.rows?.getD {}
  -- Written before linking too, so that function ids in a failed build's diagnostics resolve.
  if let some path := o.out then writeFunNames path front fir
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
            (o.recursiveEntry && o.streamElim)
            fixedTables?
        else
          Driver.linkTypedWithEnv (some front.input.env) front.levels.src fir 0 sched
            o.inlineFuse o.partialEval o.fieldLower comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold o.partialEvalTargeted o.certifiedLink o.paramsEntry o.streamElim profileRows
      pure (linked, none, linked.firWork)
  let guardedPreFns? : Option (List Lower.Fn) :=
    if o.certifiedGuardedLimbs && o.fieldLower then
      let P := StructuredEntry.functionsOnly linked.firWork
      let tagged (op : String) (id : Fir.FunId) (f : Fir.Fun) :=
        (linked.resolvedSched.forFun id (Driver.funAddress? front.levels.src f)).intrinsic == some op
      let lpPre := linked.loweredPreFuse?.getD linked.lowered
      let lpG := GoldilocksLimbMul.lowerProgram P
        (fun id f => comp.fastGoldilocksLimbs && tagged "field.mul" id f) lpPre
        (fun id f => comp.fastGoldilocksAdd && tagged "field.add" id f)
        (fun op id f => comp.fastGoldilocksLimbs && tagged op id f)
      some lpG.program.functions
    else none
  let (linked, guardedBindings) ← if o.certifiedGuardedLimbs then
    match guardedPreFns? with
    | some fnsPre =>
      pure (linked, CertifiedGuardedBlake3.findSites front.levels.src linked fnsPre comp)
    | none =>
      IO.ofExcept (CertifiedGuardedBlake3.install front.levels.src linked comp 0)
    else pure (linked, [])
  let linked ← if o.blake3Narrow then IO.ofExcept (withBlake3Narrow linked) else pure linked
  let linked ← if o.blake3GCall then IO.ofExcept (withBlake3GCall linked) else pure linked
  if o.bigNatProofFragment then
    IO.println "big-nat: checked whole-program proof fragment"
  if o.fuelErase then
    let diagSuffix := if linked.fuelErase.diag.isEmpty then "" else s!" [{linked.fuelErase.diag}]"
    IO.println s!"fuel-erase: erased {linked.fuelErase.erasedCount} (peel {linked.fuelErase.peelCount}, \
      pass {linked.fuelErase.passCount}, exact2Pow39 {linked.fuelErase.exact2Pow39}, \
      extRejects {linked.fuelErase.extRejects.length}, memRejects {linked.fuelErase.memRejects.length}){diagSuffix}"
    if o.preset? == some "ixvm" && !CertifiedBuild.checkFuelEraseNoExtRejects linked then
      IO.eprintln s!"ixcc-aiur: --preset ixvm failed closed on FuelErase rejects (extRejects={linked.fuelErase.extRejects.length}: {linked.fuelErase.extRejects}, memRejects={linked.fuelErase.memRejects.length}: {linked.fuelErase.memRejects}); no package written"
      return 1
  unless linked.shapeDiag.isEmpty do
    IO.println s!"poly-shape: {linked.shapeDiag}"
  if o.requireEntryBounds && (linked.shapeDiag.splitOn EntryBounds.widenedMarker).length > 1 then
    IO.eprintln "ixcc-aiur: --require-entry-bounds: shape inference widened a seeded entry field (see poly-shape above); no package written"
    return 1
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
  let world := Driver.typedWorldReport linked
  IO.println s!"world: tables {world.tables}, library {world.library}, functions {world.functions}, \
    refuses changed bodies and a changed table {world.refuses}"
  unless world.failing.isEmpty do
    IO.println s!"world: lowered functions that differ from the prepared source: {world.failing}"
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
      h3PureVerify(firEq={cut.frontFirMatchesInputOk},rootVerify={cut.frontPureVerifyRootNameOk},cids={cut.frontPureVerifyCIdsFound},arity9={cut.frontPureVerifyArityOk},frontCtors={cut.frontPureVerifyCtorsOk},frontDesc={cut.frontPureVerifyDescOk},p4Ctors={cut.frontPureVerifyP4Ok}), \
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
        return 1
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
  if o.certifiedBuild && !o.paramsEntry then
    if let some expAddr := o.expectedRootAddress then
      unless CertifiedBuild.checkFrontPureVerifyRootAddress front 0 (some expAddr) do
        let actualHex := (front.levels.src.roots[0]?.map (fun p => p.1.toHex)).getD "<none>"
        IO.eprintln s!"ixcc-aiur: --certified-build (general) failed closed on --expected-root-address \
          (expected {expAddr.toHex}, got {actualHex}, inConsts={front.input.env.consts.contains expAddr}); no package written"
        return 1
  if o.certifiedBuild && (o.recursiveEntry || o.isCertifiedAggr) then
    -- Both entry ABIs produce a `CertifiedEntryLinked` / `CertifiedGuardedEntryLinked` witness over their public call.
    let envelope := o.aggrEntry? == some .envelope
    let split := o.aggrEntry? == some .envelopeSplit
    let splitFixed := o.aggrEntry? == some .envelopeSplitFixed
    let aggrCert := envelope || split || splitFixed
    let entry := if aggrCert then AggrStreamABI.Entry.envelope.publicName else o.entryName.getD ""
    let label := if splitFixed then "aggregation split fixed envelope"
      else if split then "aggregation split envelope"
      else if envelope then "aggregation envelope" else s!"recursive entry {entry}"
    let arity := if splitFixed then 10
      else if split then AggrStreamABI.envelopeSplitAbi.arity
      else if envelope then AggrStreamABI.envelopeAbi.arity
      else (CertifiedPassChain.recursiveAbi entry).arity
    unless Driver.firProgramEq front.levels.fir linked.fuelErase.program do
      IO.eprintln s!"ixcc-aiur: {label} source certificate requires an unchanged FIR after fuel erasure"
      return 1
    let declaredArity := front.levels.src.roots[0]?.bind fun (_, cid) =>
      Recheck.declaredParams front.levels.src cid
    unless declaredArity == some arity do
      IO.eprintln s!"ixcc-aiur: {label} source certificate requires {arity} declared parameters at root 0"
      return 1
    let ctors? := RecursiveFirInput.sourceCtors? front.input.env front.levels.src
    let opts : CertifiedPassChain.CertifiedBuildOptions :=
      { CertifiedPassChain.CertifiedBuildOptions.productionCertified (some entry) with
        constFold := o.constFold, constFoldChecked := o.constFold }
    let gateFor (abi : CertifiedPassChain.EntryAbi) (ctors : abi.SrcWit)
        (fixedTbl? : Option FixedIxvmLink.FlatFixedTables := none) :
        Except String (Option String) :=
      if o.certifiedGuardedLimbs && !o.fieldLower then do
        let rep ← keptBindingCheck linked front baseSched [] (guardedBindings.map Prod.fst)
        let wits := CertifiedBlake3MmcsBinding.findB3MAllWits linked linked.lowered.program.functions 64 1000000
        let guardedOpts := { opts with
          compression := { opts.compression with
            fastGoldilocksLimbs := o.fastGoldilocksLimbs
            fastGoldilocksAdd := o.fastGoldilocksAdd }
          guardedGlMulChecked := o.fastGoldilocksLimbs
          guardedGlAddChecked := o.fastGoldilocksAdd }
        match fixedTbl? with
        | some tbl =>
          let msg ← FixedIxvmLinkProof.checkFixedSplitCertified linked front guardedOpts
            o.fuelEraseMin tbl none none guardedBindings wits
          return some (certifiedBindingsLine rep wits ++ s!", {msg}")
        | none =>
          CertifiedGuardedBlake3.evaluate abi linked front 0 guardedOpts ctors o.fuelEraseMin guardedBindings wits
          return some (certifiedBindingsLine rep wits ++ s!", guarded Goldilocks sites={guardedBindings.map Prod.fst}")
      else if o.fieldLower && o.inlineFuse then
        -- `applyPostPrimOpts` field-lowers the pre-fusion functions unpruned, fuses and prunes
        -- to the root, and field-lowers again pruned to the root; the entry's attach step then
        -- appends `main0` and its readers. The second lowering is checked over the fused
        -- functions plus those appended ones, so its prune roots must keep them.
        let s := linked.prepared.environment.source
        let program := linked.lowered.program
        match front.levels.fir.exports[0]? with
        | none => .error "FIR export 0 is missing"
        | some rootId =>
          let entryRoot := Lower.funName rootId
          let fnsRun := guardedPreFns?.getD ((linked.loweredPreFuse?.getD linked.lowered).program.functions)
          let skip := match linked.aliasSpec? with | some sp => [sp.entry] | none => []
          -- Short closures may omit arithmetic helpers entirely. Replaying without constant
          -- helper folding then needs no contracts for them. The final check still compares
          -- the replayed program to the emitted program.
          let prePair := CertifiedEntryFused.checkConstHelpers s true fnsRun
          let preByte := CertifiedEntryFused.checkConstHelpers s false fnsRun
          let cfgPre : FieldLower.Config :=
            { ambientModulus := FieldLower.goldilocksModulus,
              bindings := Driver.resolveIntrinsicBindings front.levels.src linked.firWork
                linked.resolvedSched fnsRun,
              foldConstHelpers := prePair || preByte,
              pruneRoots := none }
          let fnsFL := FieldLower.lowerFieldOps cfgPre fnsRun
          -- `InlineFuse` is checked on the field-lowered functions completed by the standard
          -- definitions of the absent `UInt32` helpers; pruning to the root drops them again.
          let fnsAug := fnsFL ++ InlineFuseNonVac.missingStdU32Helpers fnsFL
          let fnsIF := InlineFuse.pruneUnreachable [entryRoot] (InlineFuse.optimizeFns fnsAug linked.profileRows)
          let ifNames := fnsIF.map (·.name)
          let appended := program.functions.filter (fun f => !ifNames.contains f.name)
          let fnsTop := fnsIF ++ appended
          let bPost := Driver.resolveIntrinsicBindings front.levels.src linked.firWork
            linked.resolvedSched fnsIF
          let chains : List CertifiedEntryFused.FusedChainExcept :=
            [true, false].flatMap fun usePair =>
              if cfgPre.foldConstHelpers && !(if usePair then prePair else preByte) then []
              else
                let postFold := CertifiedEntryFused.checkConstHelpers s usePair fnsTop
                [some (entryRoot :: appended.map (·.name)), none].map fun r =>
                  { fnsRun, cfgPre, roots := [entryRoot], usePair, skip, appended,
                    profileRows := linked.profileRows
                    cfgPost := {
                      ambientModulus := FieldLower.goldilocksModulus
                      bindings := bPost, foldConstHelpers := postFold, pruneRoots := r } }
          let topOk (c : CertifiedEntryFused.FusedChainExcept) : Bool :=
            CertifiedEntryPost.checkFieldLowerTopExcept c.skip s c.cfgPost fnsTop &&
            (!c.cfgPost.foldConstHelpers ||
              CertifiedEntryFused.checkConstHelpers s c.usePair fnsTop)
          let diag (c : CertifiedEntryFused.FusedChainExcept) : String :=
            let ptys := match fnsRun.find? (·.name == entryRoot) with
              | some f => f.params.map Prod.snd
              | none => []
            let fixedQ := (fnsFL.filter InlineFuseDriverBridge.isFixedHelperB).map
              (Lower.qualified ·.name)
            let missingHelpers := InlineFuseDriverBridge.u32HelperNames.filter
              (fun h => !fixedQ.contains (Lower.qualified h))
            let badFixed := (fnsFL.filter fun f => InlineFuseDriverBridge.isFixedHelperB f &&
              !InlineFuseDriverBridge.exprCallsBool
                (fun nm => !InlineFuseProof.isProgQName nm || fixedQ.contains nm)
                (Lower.qualifyExpr f.body)).map (·.name)
            let absentHelpers := InlineFuseDriverBridge.u32HelperNames.filter
              (fun h => !(fnsFL.map (·.name)).contains h)
            let extra := CertifiedEntryFused.fusedExtra s skip program.enums
            let signatureFailures (table : InlineFuseProof.ExtraSigs) :=
              let sigs := InlineFuseProof.fnSigsOfExt program.enums table fnsFL
              (fnsFL.filter (!InlineFuseProof.fnSideCondOk sigs program.enums ·)).map (·.name)
            let extFails := signatureFailures extra
            let refinedFails := signatureFailures (CertifiedEntryFused.blake3CompressInputs extra)
            s!"checks={CertifiedEntryFused.fusedChainAugChecks s program c rootId}, \
              sideCond={CertifiedBuild.diagnoseInlineFuseSideCond program.enums fnsFL}, \
              sideCondExt={InlineFuseProof.checkInlineFuseSideCondExt extra program.enums fnsFL} \
              (extra={extra.length}, fails {extFails.length}: {extFails.take 16}, \
                refined fails {refinedFails.length}: {refinedFails.take 16}), \
              emittedHelpersOk={InlineFuseProof.checkEmittedHelpersSelfContained s fnsFL}, \
              augAdded={(InlineFuseNonVac.missingStdU32Helpers fnsFL).map (·.name)}, \
              augHelpersOk={InlineFuseDriverBridge.checkHelpersSelfContained fnsAug}, \
              augSideCondExt={InlineFuseProof.checkInlineFuseSideCondExt extra program.enums fnsAug}, \
              callsClosedFL={CertifiedEntryFused.checkCallsClosed fnsFL}, \
              absentU32Helpers={absentHelpers}, notFixedU32Helpers={missingHelpers}, \
              fixedHelpersCallingProg={badFixed.take 12}, \
              rootParamsOrd={CertifiedEntryFused.rootParamsOrd program rootId ptys}, \
              ordParamsOk={RootValOk.ordParamsOk program.enums ptys}, \
              rootParams={repr ptys}, fused={fnsIF.length}, appended={appended.map (·.name)}, \
              final={program.functions.length}, candidates={chains.length}"
          match chains.find? topOk with
          | none =>
            let c0 : CertifiedEntryFused.FusedChainExcept :=
              { fnsRun, cfgPre, roots := [entryRoot], cfgPost := {}, usePair := true, skip,
                appended, profileRows := linked.profileRows }
            .error s!"no fused chain witness passes the final field lowering: \
              {diag (chains.headD c0)}"
          | some c =>
            if !CertifiedEntryFused.checkFusedChainAug s program c rootId then
              .error s!"fused chain witness fails: {diag c}"
            else
              let fieldFns := FieldLower.effectiveBindings c.cfgPre c.fnsRun ++
                FieldLower.effectiveBindings c.cfgPost c.fnsRun
              match keptBindingCheck linked front baseSched fieldFns (guardedBindings.map Prod.fst) with
              | .error e => .error e
              | .ok rep =>
              let wits := CertifiedBlake3MmcsBinding.findB3MAllWits linked c.fnsRun 64 1000000
              let gateOpts := if o.certifiedGuardedLimbs then
                { opts with
                  compression := { opts.compression with
                    fastGoldilocksLimbs := o.fastGoldilocksLimbs
                    fastGoldilocksAdd := o.fastGoldilocksAdd }
                  guardedGlMulChecked := o.fastGoldilocksLimbs
                  guardedGlAddChecked := o.fastGoldilocksAdd }
                else opts
              match fixedTbl? with
              | some tbl =>
                (FixedIxvmLinkProof.checkFixedSplitCertified linked front gateOpts
                  o.fuelEraseMin tbl (some c) none
                  (if o.certifiedGuardedLimbs then guardedBindings else []) wits).map fun msg =>
                  some (certifiedBindingsLine rep wits ++ s!", {msg}")
              | none =>
                if o.certifiedGuardedLimbs then
                  (CertifiedGuardedBlake3.evaluateFused abi linked front 0 gateOpts ctors
                    o.fuelEraseMin c guardedBindings wits).map fun _ =>
                    some (certifiedBindingsLine rep wits ++ s!", guarded Goldilocks sites={guardedBindings.map Prod.fst}")
                else
                  (CertifiedBlake3MmcsBinding.evaluateEntryFusedB3MAllChecks abi linked front 0 opts ctors
                    o.fuelEraseMin c wits).map fun _ =>
                    some (certifiedBindingsLine rep wits)
      else if o.fieldLower then
        -- The chain witness is searched among the configurations `applyPostPrimOpts` can
        -- have used; whichever is chosen, `checkFieldLowerChain` checks it against the source.
        let s := linked.prepared.environment.source
        -- Functions the entry appends after field lowering (`main0` and its input readers)
        -- belong to the chain's unlowered functions as well.
        let fnsPre := guardedPreFns?.getD ((linked.loweredPreFuse?.getD linked.lowered).program.functions)
        let preNames := fnsPre.map (·.name)
        let fnsRun := fnsPre ++
          linked.lowered.program.functions.filter (fun f => !preNames.contains f.name)
        let fb := Driver.resolveIntrinsicBindings front.levels.src linked.firWork
          linked.resolvedSched fnsRun
        -- The public alias wrapper calls `Prog::main0` and is masked out of the reference
        -- world; the `Prog` entry itself is `Lower.entryName 0`.
        let skip := match linked.aliasSpec? with | some sp => [sp.entry] | none => []
        let roots : List (Option (List String)) :=
          [some (linked.lowered.program.functions.map (·.name)), some [Lower.entryName 0], none]
        let chains : List CertifiedEntryFused.FieldLowerChain :=
          [true, false].flatMap fun usePair =>
            let fold := CertifiedEntryFused.checkConstHelpers s usePair fnsRun
            roots.map fun r =>
              { fnsRun, usePair, skip
                cfg := { ambientModulus := FieldLower.goldilocksModulus, bindings := fb,
                         foldConstHelpers := fold, pruneRoots := r } }
        match chains.find? (CertifiedEntryFused.checkFieldLowerChain s) with
        | none =>
          let c : CertifiedEntryFused.FieldLowerChain :=
            chains.headD { fnsRun, usePair := true, skip, cfg := {} }
          let lowered := FieldLower.lowerFieldOps c.cfg c.fnsRun
          let bs := FieldLower.effectiveBindings c.cfg c.fnsRun
          .error s!"no field-lowering chain witness passes: \
            top={CertifiedEntryPost.checkFieldLowerTopExcept c.skip s c.cfg c.fnsRun} \
            (skip={c.skip}, fieldsIsZero={FieldLower.checkFieldsIsZero s}, \
            skipNames={CertifiedEntryPost.checkSkipNames c.skip}, \
            libNoProgCallsExcept={InlineFuseDriverBridge.checkLibNoProgCallsExcept c.skip s}, \
            noCallsToSkip={InlineFuseDriverBridge.checkNoCallsTo c.skip s}, \
            noDollarCalls={InlineFuseDriverBridge.checkNoDollarCalls s}, \
            progNonGeneric={InlineFuseDriverBridge.checkProgNonGeneric s}, \
            noDollarMaps={InlineFuseDriverBridge.checkNoDollarMaps s}, \
            plain={c.fnsRun.all fun f => Lower.isPlainExpr f.body}, \
            nonNativeBindings={(bs.filter (!CertifiedEntryPost.checkNativeFieldBinding c.fnsRun ·)).map (·.fnName)}), \
            lowered={lowered.length}/{linked.lowered.program.functions.length}, \
            failingFns={((lowered.filter (!World.checkFunction s ·)).map (·.name)).take 12}, \
            onlyProg={CertifiedEntryPost.checkOnlyProgNames s (lowered.map (Lower.qualified ·.name))}, \
            unlowered={((s.program.functions.map (·.name)).filter fun nm =>
              InlineFuseProof.isProgQName nm && !(lowered.map (Lower.qualified ·.name)).contains nm).take 12}, \
            progMaps={((s.tables.maps.map (·.name)).filter InlineFuseProof.isProgQName).take 12}, \
            candidates={chains.length}"
        | some c =>
          let fieldFns := FieldLower.effectiveBindings c.cfg c.fnsRun
          match keptBindingCheck linked front baseSched fieldFns (guardedBindings.map Prod.fst) with
          | .error e => .error e
          | .ok rep =>
          let wits := CertifiedBlake3MmcsBinding.findB3MAllWits linked c.fnsRun 64 1000000
          let gateOpts := if o.certifiedGuardedLimbs then
            { opts with
              compression := { opts.compression with
                fastGoldilocksLimbs := o.fastGoldilocksLimbs
                fastGoldilocksAdd := o.fastGoldilocksAdd }
              guardedGlMulChecked := o.fastGoldilocksLimbs
              guardedGlAddChecked := o.fastGoldilocksAdd }
            else opts
          match fixedTbl? with
          | some tbl =>
            (FixedIxvmLinkProof.checkFixedSplitCertified linked front gateOpts
              o.fuelEraseMin tbl none (some c)
              (if o.certifiedGuardedLimbs then guardedBindings else []) wits).map fun msg =>
              some (certifiedBindingsLine rep wits ++ s!", {msg}")
          | none =>
            if o.certifiedGuardedLimbs then
              (CertifiedGuardedBlake3.evaluateFieldLower abi linked front 0 gateOpts ctors
                o.fuelEraseMin c guardedBindings wits).map fun _ =>
                some (certifiedBindingsLine rep wits ++ s!", guarded Goldilocks sites={guardedBindings.map Prod.fst}")
            else
              (CertifiedBlake3MmcsBinding.evaluateEntryFieldLowerB3MAllChecks abi
                linked front 0 opts ctors o.fuelEraseMin c wits).map fun _ =>
                some (certifiedBindingsLine rep wits)
      else
        match fixedTbl? with
        | some tbl =>
          let wits := CertifiedBlake3MmcsBinding.findB3MAllWits linked linked.lowered.program.functions 64 1000000
          (FixedIxvmLinkProof.checkFixedSplitCertified linked front opts
            o.fuelEraseMin tbl none none [] wits).map some
        | none =>
          (CertifiedEntryGate.evaluateEntryCertifiedChecks abi
            linked front 0 opts ctors o.fuelEraseMin linked.prepared.environment.source []).map
            fun _ => none
    let gate : Except String (Option String) := match ctors? with
      | none => .error "the source constructors Digest32Words.mk / ByteList.nil / ByteList.cons are missing"
      | some ctors =>
        if splitFixed then
          match fixedTables? with
          | some tbl => gateFor AggrStreamABI.envelopeSplitAbi ctors (some tbl)
          | none => .error "--aggr-split-fixed-entry requires --ixvm-tables"
        else if split then gateFor AggrStreamABI.envelopeSplitAbi ctors
        else if envelope then gateFor AggrStreamABI.envelopeAbi ctors
        else gateFor (CertifiedPassChain.recursiveAbi entry) ctors
    match gate with
    | .ok bindings? =>
      IO.println s!"entry-certified-checks: {label} gate passed \
        ({if o.fieldLower && o.inlineFuse then "fused, field-lowered"
          else if o.fieldLower then "field-lowered" else "unfused"}, \
        {if bindings?.isSome then "bindings checked" else "unbound"})"
      if let some line := bindings? then IO.println line
    | .error e =>
      if envelope && e.contains "entryAbi" then
        match AggrStreamABI.envelopeDiagnostics linked 0 with
        | .ok details | .error details => IO.eprintln s!"envelope ABI: {details}"
      IO.eprintln s!"ixcc-aiur: --certified-build ({label}) failed closed: {e}; no package written"
      return 1
  else if o.certifiedBuild && !o.paramsEntry then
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
      return 1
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
    let some libraryMismatch ← worldGate o world | return 1
    unless agree do
      IO.eprintln "ixcc-aiur: the evaluators do not agree on a value; no package written"
      return 1
    let groupPlan? ← loadGroupPlan? o.groupPlan
    let vecExplicit ← loadVectorizePlan? o.vectorizePlan
    if o.certifiedBuild then
      if let some (badChip, badLanes) := vecExplicit.find? fun (_, k) =>
          decide (k > Aiur.Optimized.Vectorize.maxVectorizedLanes) then
        IO.eprintln s!"ixcc-aiur: --certified-build forbids --vectorize-plan entry '{badChip}' with {badLanes} lanes (> {Aiur.Optimized.Vectorize.maxVectorizedLanes}); no package written"
        return 1
    let vecProfileRows ← loadVectorizeProfile? o.vecProfile
    let vecOpts : Driver.VectorizeOptions := {
      auto := o.autoVectorize
      slotMode := o.vecSlotMode
      maxNarrowMainWidth := o.vecMaxWidth
      maxLanes := o.vecMaxLanes
      maxTotalMainWidth := o.vecMaxTotalWidth
      maxSlotCount := o.vecMaxSlots
      minLogicalRows := o.vecMinRows
      aggrColOps := o.vecAggrColOps
      allowQuotientBump := o.vecAllowQ4
      ungroupNarrow := o.vecUngroupNarrow
      maxVectorized := o.vecMaxChips
      profileRows := vecProfileRows
      explicit := vecExplicit
    }
    let kind : CompiledCert.ArtifactKind := if o.execPackage then .execution else .program
    let start ← IO.monoMsNow
    let compiled ←
      if o.certifiedCompile || o.certifiedBuild then
        Driver.compileTypedPackageCertifiedIO linked sched kind (o.args.getD [])
          o.maxDegree o.logBlowup o.autoGroup o.autoGroupMaxMembers groupPlan? vecOpts
          o.autoGroupDense o.autoGroupColdRows o.autoGroupPolicy autoGroupProfile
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
    writeFunNames path front fir
    unless (← enablesGate o compiled.bytes) do return 1
    let tiling2Link? ← o.tiling2Check?.mapM fun files => do
      let some check := keyCheck? | throw <| IO.userError "missing tiling2 checker"
      check linked sched.aiurConfig o.logBlowup compiled files
    writePackageAndPin path closureBytes equationsBytes? front.userNames 0 linked.entry
      (o.args.getD []) compiled elapsed o.stats o.certifiedBuild o.constFold
      o.paramsEntry o.inlineFuse o.fuelEraseMin rootAddr? shapeOk? shapeCanonOk?
      (o.paramsStreamEntry || (linked.byteListElimFired && o.paramsEntry))
      o.recursiveEntry o.aggrEntry? o.bigNatProofFragment groundCheckOk?
      rowCapPin? bindSlope bindSlack ptrSlope ptrSlack romDepth u32D staticHfuelPin?
      (if o.certifiedBuild then some certifiedAllowlist.length else none)
      certifiedBindingsAllowlistDigest?
      (byteListElim := linked.byteListElimFired) (libraryMismatch := libraryMismatch)
      (scheduleBlake3? := scheduleBlake3?) (checkedEnables := o.checkEnables) (tiling2Link? := tiling2Link?)
    if let some vecPath := o.vecOut then
      let vecBytes ← IO.ofExcept (Aiur.Trace.encodeVectorizationEntries compiled.vectorizedSpecs)
      Aiur.Artifact.write vecPath vecBytes
      IO.println s!"vectorization: {vecPath}, {vecBytes.size} bytes, entries {compiled.vectorizedSpecs.length}"
    writeDemandAdvice path front linked.firWork linked.lowered.program.functions linked.entry compiled
  else if o.stats then
    let start ← IO.monoMsNow
    let chips ← IO.ofExcept (Driver.typedChipStats linked sched o.degreeBudget o.logBlowup)
    printChipStats chips ((← IO.monoMsNow) - start)
  return 0

def run (o : Options) (keyCheck? : Option Tiling2Check := none) : IO UInt32 := do
  if o.tiling2Check?.isSome && keyCheck?.isNone then
    IO.eprintln "--check-tiling2 requires the ixcc-aiur-check-hop executable"
    return 2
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
  if (o.fastGoldilocksLimbs || o.fastGoldilocksAdd) && ((!o.fieldLower && !o.certifiedGuardedLimbs) || o.field != .goldilocks || o.emulateGoldilocks) then
    IO.eprintln "ixcc-aiur: limb arithmetic requires native Goldilocks with --field-lower or the unfused certified guarded entry"
    return 2
  let bytes ← IO.FS.readBinFile closure
  let embedded? ←
    if o.embeddedMeta then IO.ofExcept (IxonSchedule.fromIxeBytesFast bytes)
    else pure none
  let (rawSched?, embeddedSchedLoaded, scheduleBlake3?) :
      Option Schedule.CircuitSchedule × Bool × Option String ← match o.schedule with
    | some schedPath =>
      let schedBytes ← IO.FS.readBinFile schedPath
      let some text := String.fromUTF8? schedBytes
        | IO.eprintln s!"ixcc-aiur: --schedule '{schedPath}' is not valid UTF-8; no package written"
          return 1
      let s ← IO.ofExcept (ScheduleJson.fromJsonString text)
      -- Intrinsic bindings of an accepted sidecar are authenticated below by the allowlist check.
      if o.certifiedBuild && !CertifiedBindings23.checkCertifiedScheduleSidecarShape s then
        let diags := CertifiedBindings23.diagnoseCertifiedScheduleSidecarShape s
        IO.eprintln s!"ixcc-aiur: --certified-build rejects --schedule '{schedPath}' \
          (permitted: global grouping/budget settings and address-keyed inline/group/intrinsic/splitFastpath \
          directives with empty byFun and default aiurConfig; violations: {", ".intercalate diags}); \
          no package written"
        return 1
      pure (some s, false, some (Driver.blake3Hex schedBytes))
    | none =>
      match embedded? with
      | some (embSched, _) => pure (some embSched, true, none)
      | none => pure (none, false, none)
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
  let certifiedFieldKeep := certifiedFieldKeepForOptions o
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
      let ci := if certifiedFieldKeep.isEmpty then
          Driver.certifiedFrontInputs rawSched? rawFrontOpts o.dropIntrinsics o.frontNoInline
        else
          Driver.certifiedFrontInputsKeeping certifiedFieldKeep rawSched? rawFrontOpts o.dropIntrinsics
            o.frontNoInline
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
  -- `field.` bindings kept for a certified field-lowered recursive entry are checked by the
  -- field-lowering entry gate (`checkNativeFieldBinding`), not by the allowlist.
  let allowSched := (Driver.dropIntrinsics certifiedFieldKeep baseSched).1
  if o.certifiedBuild && !CertifiedBindings23.checkScheduleBindingsAllowlist allowSched certifiedAllowlist then
    let offenders := CertifiedBindings23.unauthenticatedScheduleBindings allowSched certifiedAllowlist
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
  let (ovBytes?, ovJson?) ← match o.equationOverrides with
    | none => pure (none, none)
    | some ovPath => do
      let raw ← IO.FS.readBinFile ovPath
      let txt ← IO.ofExcept <|
        match String.fromUTF8? raw with
        | some s => .ok s
        | none => .error s!"equation overrides file is not valid UTF-8: {ovPath}"
      let j ← IO.ofExcept (Lean.Json.parse txt)
      pure (some raw, some j)
  if ovJson?.isSome && (!embeddedGuesses.isEmpty || o.groundedFront) then
    IO.eprintln "ixcc-aiur: --equation-overrides cannot be combined with embedded guesses or --grounded-front"
    return 1
  let start ← IO.monoMsNow
  let front ← if !embeddedGuesses.isEmpty then
      IO.ofExcept (Driver.frontAutoWithGuesses bytes embeddedGuesses.toArray o.root.toList limits
        noInlineAddrs frontOpts)
    else if o.groundedFront then
      IO.ofExcept (Driver.frontAutoGrounded bytes o.root.toList limits noInlineAddrs frontOpts)
    else if let some ovJson := ovJson? then
      IO.ofExcept (Driver.frontAutoCertifiedWithOverrides bytes ovJson o.root.toList limits
        noInlineAddrs frontOpts)
    else if o.certifiedWordPrimsOnly then
      IO.ofExcept (Driver.frontAutoCertified bytes o.root.toList limits noInlineAddrs frontOpts)
    else
      IO.ofExcept (Driver.frontAuto bytes o.root.toList limits noInlineAddrs frontOpts)
  let equationsBytes? : Option ByteArray := ovBytes?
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
      let gcStart ← IO.monoMsNow
      match CertifiedBuild.groundCheckFront front with
      | .ok (targetAddr, abi) =>
        IO.println s!"ground-check: ok (arity {abi.arity}, result {formatGroundResTy abi.result}, target {targetAddr.toHex}, {(← IO.monoMsNow) - gcStart} ms)"
        pure (some true)
      | .error reason =>
        if o.recursiveEntry || o.isCertifiedAggr then
          IO.println s!"ground-check: skipped ({reason}; pass --grounded-front to require grounding)"
          pure (some false)
        else
          IO.eprintln s!"ixcc-aiur: ground-check failed closed (IxCC.Correct.groundCheck: {reason}; a certified general build requires grounding; pass --uncertified to build without it); no package written"
          return 1
    else
      pure none
  if o.typed || o.certifiedBuild || o.enableGuesses || o.partialEval || o.fieldLower ||
     o.field != .goldilocks || o.compression.hasNonDefault then
    return ← runTyped o front baseSched bytes equationsBytes? groundCheckOk? certifiedAllowlist allowlistDigest?
      scheduleBlake3? keyCheck?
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
    let some libraryMismatch ← worldGate o world | return 1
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
    unless (← enablesGate o compiled.bytes) do return 1
    writePackageAndPin path bytes equationsBytes? front.userNames 0 linked.entry
      (o.args.getD []) compiled elapsed o.stats o.certifiedBuild o.constFold
      (rootAddr? := rootAddr?) (shapeOk? := shapeOk?) (shapeCanonOk? := shapeCanonOk?)
      (groundCheckOk? := groundCheckOk?)
      (certifiedBindingsAllowlistDigest? := allowlistDigest?)
      (libraryMismatch := libraryMismatch) (scheduleBlake3? := scheduleBlake3?) (checkedEnables := o.checkEnables)
  else if o.stats then
    let start ← IO.monoMsNow
    let chips ← IO.ofExcept (Driver.chipStats linked {} o.degreeBudget o.logBlowup)
    printChipStats chips ((← IO.monoMsNow) - start)
  return 0

private def parseSummary (argv : List String) :
    Option (Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool) :=
  match parse argv {} with
  | .ok o =>
    some (o.certifiedBuild, o.paramsEntry, o.constFold, o.inlineFuse,
      o.assertOk, o.certifiedWordPrimsOnly, o.paramsStreamEntry,
      (certifiedPolicyError? o).isSome)
  | .error _ => none

-- Compile-time CLI policy checks (`B-5` & `H-1`).
#guard parseSummary ["a.ixe"] == some (true, false, false, false, false, true, false, false)
#guard parseSummary ["a.ixe", "--certified-build", "--no-params-entry"] ==
    some (true, false, false, false, false, true, false, false)
#guard parseSummary ["a.ixe", "--certified-build", "--no-params-entry", "--const-fold"] ==
    some (true, false, true, false, false, true, false, true)
#guard parseSummary ["a.ixe", "--certified-build", "--no-params-entry", "--inline-fuse"] ==
    some (true, false, false, true, false, true, false, true)
#guard parseSummary ["a.ixe", "--aggr-envelope-entry", "--certified-build", "--field-lower",
    "--inline-fuse"] == some (true, false, false, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--certified-build", "--aggr-envelope-entry", "--inline-fuse"] ==
    some (true, false, false, true, false, true, false, true)
#guard parseSummary ["a.ixe", "--preset", "ixvm"] ==
    some (true, true, true, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--certified-build", "--preset", "ixvm"] ==
    some (true, true, true, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--no-const-fold"] ==
    some (true, true, false, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--no-inline-fuse"] ==
    some (true, true, true, false, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--uncertified"] ==
    some (false, false, true, true, true, false, false, false)
#guard parseSummary ["a.ixe", "--uncertified", "--preset", "ixvm"] ==
    some (false, false, true, true, true, false, false, false)
#guard parseSummary ["a.ixe", "--uncertified"] ==
    some (false, false, false, false, false, false, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--const-fold"] ==
    some (true, true, true, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--const-fold", "--certified-build"] ==
    some (true, true, true, false, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--inline-fuse"] ==
    some (true, true, true, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--fuel-erase-min", "100"] ==
    some (true, true, true, true, false, true, false, true)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--goldilocks-limb-add"] ==
    some (true, true, true, true, false, true, false, true)
#guard parseSummary ["a.ixe", "--params-stream-entry"] ==
    some (true, false, false, false, false, true, true, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--fuel-erase-min", toString (2 ^ 55)] ==
    some (true, true, true, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--row-cap", toString (2 ^ 39)] ==
    some (true, true, true, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--row-cap", toString (2 ^ 39 + 1)] ==
    some (true, true, true, true, false, true, false, true)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--row-cap", "0"] ==
    some (true, true, true, true, false, true, false, true)
#guard match parse ["a.ixe", "--preset", "ixvm"] {} with
  | .ok o => o.autoGroup && o.autoGroupPolicy == .balanced && o.inlineFuse == true && o.rowCap == none
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm", "--fuel-erase-min", toString (2 ^ 61)] {} with
  | .ok o => o.autoGroup && o.autoGroupPolicy == .balanced && o.inlineFuse == true && o.rowCap == some (2 ^ 37)
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm", "--row-cap", toString (2 ^ 39)] {} with
  | .ok o => o.rowCap == some (2 ^ 39)
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm", "--no-inline-fuse"] {} with
  | .ok o => o.inlineFuse == false && o.streamElim == false && o.rowCap == none
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm"] {} with
  | .ok o => o.streamElim == true && (certifiedPolicyError? o).isNone
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm", "--no-stream-elim"] {} with
  | .ok o => o.streamElim == false && o.inlineFuse == true && (certifiedPolicyError? o).isNone
  | .error _ => false
#guard match parse ["a.ixe", "--certified-build", "--stream-elim"] {} with
  | .ok o => o.streamElim == true && (certifiedPolicyError? o).isSome
  | .error _ => false
#guard match parse ["a.ixe", "--certified-build", "--no-params-entry", "--stream-elim"] {} with
  | .ok o => o.streamElim == true && (certifiedPolicyError? o).isSome
  | .error _ => false

private def parseFuelEraseMin (argv : List String) : Option Nat :=
  match parse argv {} with
  | .ok o => some o.fuelEraseMin
  | .error _ => none

-- Compile-time `fuelEraseMin` default checks (`--preset ixvm` → `2^62 - 1`, general certified → `2^55`).
#guard parseFuelEraseMin ["a.ixe", "--preset", "ixvm"] == some (2 ^ 62 - 1)
#guard parseFuelEraseMin ["a.ixe", "--certified-build", "--preset", "ixvm"] == some (2 ^ 62 - 1)
#guard parseFuelEraseMin ["a.ixe", "--preset", "ixvm", "--certified-build"] == some (2 ^ 62 - 1)
#guard parseFuelEraseMin ["a.ixe", "--certified-build", "--no-params-entry"] == some (2 ^ 55)
#guard parseFuelEraseMin ["a.ixe"] == some (2 ^ 55)
#guard parseFuelEraseMin ["a.ixe", "--certified-build"] == some (2 ^ 55)
#guard parseFuelEraseMin ["a.ixe", "--preset", "ixvm", "--fuel-erase-min", toString (2 ^ 55)] ==
    some (2 ^ 55)
#guard parseFuelEraseMin ["a.ixe", "--preset", "ixvm", "--uncertified"] ==
    some FuelErase.depthRowBound
#guard parseFuelEraseMin ["a.ixe", "--uncertified", "--preset", "ixvm"] ==
    some FuelErase.depthRowBound
#guard parseFuelEraseMin ["a.ixe", "--uncertified"] == some FuelErase.depthRowBound

-- Compile-time `--certified-bindings-allowlist-digest` CLI policy checks.
private def testAllowlistDigestHex : String :=
  (Ixon.Address.blake3Pure "allowlist-cli-test".toUTF8).toHex

#guard parseSummary ["a.ixe", "--preset", "ixvm",
    "--certified-bindings-allowlist", "allowlist.json",
    "--certified-bindings-allowlist-digest", testAllowlistDigestHex] ==
    some (true, true, true, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm",
    "--certified-bindings-allowlist-digest", testAllowlistDigestHex] ==
    some (true, true, true, true, false, true, false, true)
#guard (parse ["a.ixe", "--certified-bindings-allowlist-digest", "not-64-hex"] {}).isOk == false

-- Compile-time `--expected-root-address` CLI parsing & policy checks (Wave 18 Finding 47).
#guard match parse ["a.ixe", "--preset", "ixvm",
    "--expected-root-address", CertifiedBuild.canonicalIxvmVerifyRootAddressHex] {} with
  | .ok o =>
    o.expectedRootAddress == some CertifiedBuild.canonicalIxvmVerifyRootAddress &&
    (certifiedPolicyError? o).isNone
  | .error _ => false
#guard match parse ["a.ixe", "--certified-build", "--no-params-entry",
    "--expected-root-address", CertifiedBuild.canonicalIxvmVerifyRootAddressHex] {} with
  | .ok o =>
    o.expectedRootAddress == some CertifiedBuild.canonicalIxvmVerifyRootAddress &&
    (certifiedPolicyError? o).isNone
  | .error _ => false
#guard (parse ["a.ixe", "--expected-root-address", "not-64-hex"] {}).isOk == false
#guard (parse ["a.ixe", "--expected-root-address", String.ofList (List.replicate 63 'a')] {}).isOk == false
#guard (parse ["a.ixe", "--expected-root-address", String.ofList (List.replicate 64 'g')] {}).isOk == false

-- General & preset `--certified-build` reject `--assert-ok`, non-default
-- `--entry-name`, `--bignat-proof-fragment`, and `--emulate-goldilocks`.
#guard parseSummary ["a.ixe", "--assert-ok"] ==
    some (true, false, false, false, true, true, false, true)
#guard parseSummary ["a.ixe", "--certified-build", "--no-params-entry", "--assert-ok"] ==
    some (true, false, false, false, true, true, false, true)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--assert-ok"] ==
    some (true, true, true, true, true, true, false, true)
#guard parseSummary ["a.ixe", "--entry-name", "Foo::bar"] ==
    some (true, false, false, false, false, true, false, true)
#guard parseSummary ["a.ixe", "--entry-name", "IxVM::verify_claim"] ==
    some (true, false, false, false, false, true, false, true)
#guard parseSummary ["a.ixe", "--entry-name", "Prog::main0"] ==
    some (true, false, false, false, false, true, false, false)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--entry-name", "Foo::bar"] ==
    some (true, true, true, true, false, true, false, true)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--entry-name", "IxVM::verify_claim"] ==
    some (true, true, true, true, false, true, false, false)
#guard parseSummary ["a.ixe", "--bignat-proof-fragment"] ==
    some (true, false, false, false, false, true, false, true)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--bignat-proof-fragment"] ==
    some (true, true, true, true, false, true, false, true)
#guard parseSummary ["a.ixe", "--emulate-goldilocks"] ==
    some (true, false, false, false, false, true, false, true)
#guard parseSummary ["a.ixe", "--preset", "ixvm", "--emulate-goldilocks"] ==
    some (true, true, true, true, false, true, false, true)
#guard parseSummary ["a.ixe", "--uncertified", "--assert-ok", "--entry-name", "Foo::bar",
    "--bignat-proof-fragment", "--emulate-goldilocks"] ==
    some (false, false, false, false, true, false, false, false)

-- Certified horizontal vectorization policy (`vecMaxLanes <= 16`) & `--vec-aggr-col-ops`.
#guard match parse ["a.ixe", "--preset", "ixvm", "--auto-vectorize"] {} with
  | .ok o => o.autoVectorize && o.vecMaxLanes == 4 && (certifiedPolicyError? o).isNone
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm", "--auto-vectorize",
    "--vec-max-lanes", "16", "--vec-aggr-col-ops", "12000000"] {} with
  | .ok o => o.autoVectorize && o.vecMaxLanes == 16 && o.vecAggrColOps == 12000000 &&
      (certifiedPolicyError? o).isNone
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm", "--auto-vectorize",
    "--vec-max-lanes", "32"] {} with
  | .ok o => o.vecMaxLanes == 32 && (certifiedPolicyError? o).isSome
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm", "--vectorize-plan", "plan.json",
    "--vec-max-lanes", "8"] {} with
  | .ok o => o.vectorizePlan == some "plan.json" && (certifiedPolicyError? o).isNone
  | .error _ => false
#guard match parse ["a.ixe", "--preset", "ixvm", "--vectorize-plan", "plan.json",
    "--vec-max-lanes", "32"] {} with
  | .ok o => (certifiedPolicyError? o).isSome
  | .error _ => false
#guard match parse ["a.ixe", "--uncertified", "--auto-vectorize",
    "--vec-max-lanes", "32"] {} with
  | .ok o => o.vecMaxLanes == 32 && (certifiedPolicyError? o).isNone
  | .error _ => false
#guard (parse ["--vec-aggr-col-ops", "abc"] {}).isOk == false

-- Compile-time `--verify-pin` / `verify-ixvm-pin` CLI parsing & policy checks (`IX-3`).
#guard match parse ["verify-ixvm-pin", "a.ixe", "--verify-pin", "ixvm-c.ixa",
    "--pin-json", "ixvm-c.pin.json", "--vk-file", "ixvm-c.vk",
    "--vk-blake3", testAllowlistDigestHex] {} with
  | .ok o =>
    o.preset? == some "ixvm" &&
    o.certifiedBuild == true &&
    o.paramsEntry == true &&
    o.inlineFuse == true &&
    o.streamElim == true &&
    o.constFold == true &&
    o.verifyPin == some "ixvm-c.ixa" &&
    o.pinJson == some "ixvm-c.pin.json" &&
    o.vkFile == some "ixvm-c.vk" &&
    o.vkBlake3.isSome &&
    (certifiedPolicyError? o).isNone
  | .error _ => false
#guard (parse ["a.ixe", "--vk-blake3", "not-64-hex"] {}).isOk == false

def runCli (argv : List String) (keyCheck? : Option Tiling2Check := none) : IO UInt32 := do
  match IxCC.AiurBackend.Main.parse argv {} with
  | .ok o => run o keyCheck?
  | .error e =>
    IO.eprintln s!"ixcc-aiur: {e}"
    IO.eprintln IxCC.AiurBackend.Main.usage
    return 2

end IxCC.AiurBackend.Main
