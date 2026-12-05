import IxCCAiur.Driver
import IxCCAiur.ScheduleJson
import IxCCAiur.IxonSchedule

/-! # `ixcc-aiur`

```text
ixcc-aiur CLOSURE.ixe EQUATIONS.json [--root NAME] [--args N,N,…] [-o PACKAGE.ixa] [--stats]
```

Takes one root of a closure through the front half (`Recheck.runFir`), the
lowering and Formal Aiur's preparation; evaluates the world check on the
prepared source (`World.checkWorld`, the hypothesis of the theorems in
`IxCCAiur.Claim`); evaluates the root on the `Nat` arguments at Fir and on
Aiur's evaluator; and, when the check holds and the two observations agree,
writes the execution package for that invocation (`Driver.package`).
`--stats` prints the compiled chips. With several roots, `--root` selects
one; the entry is export 0 of what is selected.

It proves nothing itself: the package goes to the Rust host
(`cargo run --release -p aiur --features parallel --example ixcc_prove`). -/

open IxCC IxCC.AiurBackend

namespace IxCC.AiurBackend.Main

structure Options where
  closure : Option String := none
  equations : Option String := none
  root : Option String := none
  args : Option (List Nat) := none
  out : Option String := none
  adviceOut : Option String := none
  execPackage : Bool := false
  typed : Bool := false
  inlineFuse : Bool := false
  partialEval : Bool := false
  partialEvalTargeted : Bool := false
  fieldLower : Bool := false
  fastGoldilocksLimbs : Bool := false
  fastGoldilocksAdd : Bool := false
  bigNatProofFragment : Bool := false
  recursiveEntry : Bool := false
  aggrEntry? : Option AggrStreamABI.Entry := none
  paramsEntry : Bool := false
  field : Driver.FieldTarget := .goldilocks
  degreeBudget : Bool := false
  logBlowup : Nat := 2
  enableGuesses : Bool := false
  skipAiurEval : Bool := false
  skipShapeCheck : Bool := false
  autoGroup : Bool := false
  autoGroupMaxMembers : Nat := 24
  autoGroupPolicy : Driver.AutoGroupPolicy := .conservative
  autoGroupPolicyExplicit : Bool := false
  profileRows : Option String := none
  hotRowThreshold : Nat := 256
  coldRowThreshold : Nat := 64
  groupPlan : Option String := none
  schedule : Option String := none
  noInline : Bool := false
  frontNoInline : Option Bool := none
  pairTable : Bool := false
  stats : Bool := false
  entryName : Option String := none
  assertOk : Bool := false
  emulateGoldilocks : Bool := false
  linkBlake3 : Bool := false
  witnessIO : Bool := false
  maxIxeBytes : Nat := Driver.defaultMaxIxeBytes
  maxBackWork : Nat := 1 <<< 36
  anfInlineSize : Option Nat := none
  anfInlineRounds : Option Nat := none
  anfMaxSpecs : Option Nat := none
  fuelErase : Bool := true
  fuelEraseMin : Nat := FuelErase.depthRowBound
  deadFieldErase : Bool := true
  constFold : Bool := true
  embeddedMeta : Bool := true
  certifiedCompile : Bool := false
  maxDegree : Option Nat := none
  dropIntrinsics : List String := []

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
  "usage: ixcc-aiur CLOSURE.ixe [--equations EQUATIONS.json | EQUATIONS.json] \
[--preset ixvm] [--root NAME|ADDR|NAME=ADDR] [--args N,N,...] [-o PACKAGE.ixa] [--advice-out ADVICE.ixa] \
[--exec] [--typed] [--inline-fuse] [--partial-eval] [--partial-eval-targeted] [--no-partial-eval] [--field-lower] [--goldilocks-limb-fast] [--goldilocks-limb-add] [--bignat-proof-fragment] \
[--field goldilocks|bn254|bls12-381] [--degree-budget] [--log-blowup N] \
[--enable-guesses] [--skip-aiur-eval] [--skip-shape-check] [--auto-group] [--auto-group-max-members N] [--auto-group-policy conservative|balanced|shrink] [--profile-rows PROFILE.json] [--hot-row-threshold N] [--cold-row-threshold N] [--group-plan PLAN.json] [--schedule SCHEDULE.json] \
[--entry-name NAME] [--assert-ok] [--emulate-goldilocks] [--link-blake3] [--witness-io] \
[--max-ixe-bytes N] [--max-back-work N] [--anf-inline-size N] [--anf-inline-rounds N] [--anf-max-specs N] \
[--no-fuel-erase] [--fuel-erase-min N] [--no-dead-field-erase] [--no-const-fold] [--no-embedded-meta] [--no-inline] [--front-noinline] [--no-front-noinline] [--pair-table] [--stats] \
[--certified-compile] [--params-entry | --recursive-entry | --aggr-envelope-entry | --aggr-range-entry | --aggr-wrap-entry ixvm|aggregate | --aggr-pair-entry (flat|tree)-(ixvm|aggr)-(ixvm|aggr)] [--max-degree N] [--drop-intrinsics PREFIX,PREFIX,...]"

/-- Apply a named CLI option preset.
- `ixvm`: standard compiled-`IxVM` flags (`--typed --inline-fuse --degree-budget
  --log-blowup 2 --link-blake3 --witness-io --entry-name IxVM::verify_claim
  --assert-ok --front-noinline`), preserving any explicit `--entry-name` /
  `--front-noinline` / `--no-front-noinline` / `--log-blowup` overrides.
  Callers pass `--skip-shape-check` explicitly when skipping the `SrcShape`
  diagnostic on large witness-IO closures. -/
def applyPreset (name : String) (o : Options) : Except String Options :=
  match name with
  | "ixvm" =>
    .ok {
      o with
      typed := true
      inlineFuse := true
      degreeBudget := true
      linkBlake3 := true
      witnessIO := true
      entryName := o.entryName.orElse (fun _ => some "IxVM::verify_claim")
      assertOk := true
      frontNoInline := o.frontNoInline.orElse (fun _ => some true)
    }
  | _ => .error s!"unknown --preset '{name}' (expected ixvm)"

def parseNats (s : String) : Except String (List Nat) :=
  (s.splitOn ",").filter (· != "") |>.mapM fun w =>
    match w.toNat? with
    | some n => .ok n
    | none => .error s!"not a natural number: {w}"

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
  | [], o => .ok o
  | "--preset" :: name :: rest, o => do parse rest (← applyPreset name o)
  | "--equations" :: path :: rest, o => parse rest { o with equations := some path }
  | "--root" :: name :: rest, o => parse rest { o with root := some name }
  | "--args" :: ns :: rest, o => do parse rest { o with args := some (← parseNats ns) }
  | "-o" :: path :: rest, o => parse rest { o with out := some path }
  | "--advice-out" :: path :: rest, o => parse rest { o with adviceOut := some path }
  | "--exec" :: rest, o => parse rest { o with execPackage := true }
  | "--typed" :: rest, o => parse rest { o with typed := true }
  | "--inline-fuse" :: rest, o => parse rest { o with inlineFuse := true }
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
    parse rest { o with aggrEntry? := some entry, typed := true, witnessIO := true }
  | "--aggr-range-entry" :: rest, o => do
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some .rangeLeaf, typed := true, witnessIO := true }
  | "--aggr-envelope-entry" :: rest, o => do
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some .envelope, typed := true, witnessIO := true }
  | "--aggr-pair-entry" :: kind :: rest, o => do
    let entry ← match parsePairEntry? kind with
      | some e => pure e
      | none => throw "--aggr-pair-entry expects (flat|tree)-(ixvm|aggr)-(ixvm|aggr)"
    if o.aggrEntry?.isSome then throw "choose one aggregation entry"
    parse rest { o with aggrEntry? := some entry, typed := true, witnessIO := true }
  | "--recursive-entry" :: rest, o =>
    parse rest { o with recursiveEntry := true, typed := true, witnessIO := true }
  | "--params-entry" :: rest, o =>
    parse rest { o with paramsEntry := true, typed := true, witnessIO := true }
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
  | "--auto-group" :: rest, o => parse rest { o with autoGroup := true }
  | "--auto-group-max-members" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n =>
      if n < 2 then .error "--auto-group-max-members must be >= 2"
      else parse rest { o with autoGroup := true, autoGroupMaxMembers := n }
    | none => .error s!"invalid --auto-group-max-members '{nStr}' (expected natural number >= 2)"
  | "--auto-group-policy" :: pol :: rest, o =>
    match Driver.AutoGroupPolicy.ofString? pol with
    | some p => parse rest { o with autoGroup := true, autoGroupPolicy := p, autoGroupPolicyExplicit := true }
    | none => .error s!"invalid --auto-group-policy '{pol}' (expected conservative, balanced, or shrink)"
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
  | "--group-plan" :: path :: rest, o => parse rest { o with groupPlan := some path }
  | "--schedule" :: path :: rest, o => parse rest { o with schedule := some path }
  | "--no-inline" :: rest, o => parse rest { o with noInline := true }
  | "--front-noinline" :: rest, o => parse rest { o with frontNoInline := some true }
  | "--no-front-noinline" :: rest, o => parse rest { o with frontNoInline := some false }
  | "--pair-table" :: rest, o => parse rest { o with pairTable := true }
  | "--stats" :: rest, o => parse rest { o with stats := true }
  | "--entry-name" :: name :: rest, o => parse rest { o with entryName := some name }
  | "--assert-ok" :: rest, o => parse rest { o with assertOk := true }
  | "--emulate-goldilocks" :: rest, o => parse rest { o with emulateGoldilocks := true }
  | "--link-blake3" :: rest, o => parse rest { o with linkBlake3 := true }
  | "--witness-io" :: rest, o => parse rest { o with witnessIO := true }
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
  | "--no-fuel-erase" :: rest, o => parse rest { o with fuelErase := false }
  | "--fuel-erase-min" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with fuelEraseMin := n }
    | none => .error s!"invalid --fuel-erase-min '{nStr}' (expected natural number)"
  | "--no-dead-field-erase" :: rest, o => parse rest { o with deadFieldErase := false }
  | "--no-const-fold" :: rest, o => parse rest { o with constFold := false }
  | "--no-embedded-meta" :: rest, o => parse rest { o with embeddedMeta := false }
  | "--certified-compile" :: rest, o => parse rest { o with certifiedCompile := true }
  | "--max-degree" :: nStr :: rest, o =>
    match nStr.toNat? with
    | some n => parse rest { o with maxDegree := some n }
    | none => .error s!"invalid --max-degree '{nStr}' (expected natural number)"
  | "--drop-intrinsics" :: ps :: rest, o =>
    parse rest { o with dropIntrinsics := (ps.splitOn ",").filter (· != "") }
  | arg :: rest, o =>
    if arg.startsWith "-" then .error s!"unknown option {arg}"
    else if o.closure.isNone then parse rest { o with closure := some arg }
    else if o.equations.isNone then parse rest { o with equations := some arg }
    else .error s!"unexpected argument {arg}"

def showObs : Option Sem.Obs → String
  | some o => reprStr o
  | none => "none"

def printChipStats (chips : List (String × Nat × Nat × Nat)) (ms : Nat) : IO Unit := do
  IO.println s!"chips: {chips.length} ({ms} ms)"
  for (name, columns, sends, memory) in chips do
    IO.println s!"chip {name}: columns {columns}, calls {sends}, memory {memory}"

def writePackageAndPin (path : String) (closureBytes : ByteArray)
    (equationsBytes? : Option ByteArray) (roots : List String) (exportIdx : Nat)
    (entry : String) (args : List Nat) (compiled : Driver.Compiled)
    (compileMs : Nat) (showStats : Bool) (paramsEntry : Bool := false) (recursiveEntry : Bool := false)
    (aggrEntry? : Option AggrStreamABI.Entry := none) (bigNatProofFragment : Bool := false) : IO Unit := do
  if showStats then
    printChipStats compiled.chips compileMs
  Aiur.Artifact.write path compiled.bytes
  let grpStr := if compiled.groupCount > 0 then s!", groups {compiled.groupCount}" else ""
  IO.println s!"package: {path}, {compiled.bytes.size} bytes, kind {compiled.kind.label}, \
    format v{compiled.artifactFormatVersion}, maxDegree {compiled.chosenMaxDegree}, \
    chips {compiled.chips.length}{grpStr}, blake3 {compiled.digest} ({compileMs} ms)"
  let pinStart ← IO.monoMsNow
  let pin := Driver.pinJson closureBytes equationsBytes? roots exportIdx entry args compiled
  let pin := if paramsEntry then pin.setObjVal! "params_entry" true else pin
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
  IO.println s!"pin: {pinPath}, program {compiled.programBytes.size} bytes, \
    program_blake3 {compiled.programDigest}, package_blake3 {compiled.digest} \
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

def loadAutoGroupProfile (o : Options) : IO Driver.AutoGroupProfile := do
  match o.profileRows with
  | some pPath =>
    let text ← IO.FS.readFile pPath
    let rows ← IO.ofExcept (Driver.parseProfileRowsJson text)
    IO.println s!"profile-rows: loaded {rows.size} chip row counts from {pPath} \
      (hot>={o.hotRowThreshold}, cold>={o.coldRowThreshold})"
    pure { rows? := some rows, hotRowThreshold := o.hotRowThreshold, coldRowThreshold := o.coldRowThreshold }
  | none =>
    pure { rows? := none, hotRowThreshold := o.hotRowThreshold, coldRowThreshold := o.coldRowThreshold }

#guard
  match parse ["--profile-rows", "prof.json"] {} with
  | .ok o => o.autoGroup && o.autoGroupPolicy == .balanced && o.profileRows == some "prof.json"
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
    (closureBytes : ByteArray) (equationsBytes? : Option ByteArray) : IO UInt32 := do
  let fir := front.levels.fir
  let sched : Schedule.CircuitSchedule := {
    baseSched with
    autoInline := if o.noInline then false else baseSched.autoInline
    rangeCheck := if o.pairTable then .pairTable else baseSched.rangeCheck
  }
  let start ← IO.monoMsNow
  let comp := o.compression
  let (lowered, advice?, shapeAccepted, entry, exportRep, resolvedGroups, aliasSpec?, feRes, deadFields, splitArms, bigNatPlan, firWork, shapeDiag) ←
    if o.enableGuesses then
      let res ← IO.ofExcept (Driver.linkTypedWithGuesses front.levels.src fir 0 sched
        o.inlineFuse o.partialEval o.fieldLower o.field comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold o.partialEvalTargeted)
      let chs := res.manifest.channels.map (·.channel)
      IO.println s!"guesses: rewritten {res.resolved.length} ({chs}), skipped {res.skipped.length}"
      for (cid, reason) in res.skipped do
        IO.println s!"guesses: skipped cid={cid}: {reason}"
      pure (res.linked.lowered, res.advice, res.linked.shapeAccepted, res.linked.entry,
        res.linked.exportRep, res.linked.resolvedGroups, res.linked.aliasSpec?,
        res.linked.fuelErase, res.linked.deadFieldsErased, res.linked.splitFastpathArms,
        res.linked.bigNatPlan, res.foldedFir, res.linked.shapeDiag)
    else
      let res ← IO.ofExcept (Driver.lowerTyped front.levels.src fir 0 sched
        o.inlineFuse o.partialEval o.fieldLower o.field comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold o.partialEvalTargeted)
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
  if o.skipShapeCheck then
    IO.println "shape: skipped (--skip-shape-check)"
  else
    IO.println s!"shape: {Driver.shapeCheck front.levels arity} \
      (root 0 at {arity} Nat arguments; where true the claim has no stuck-source disjunct)"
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
    let groupPlan? ← loadGroupPlan? o.groupPlan
    let autoGroupProfile ← loadAutoGroupProfile o
    let kind : CompiledCert.ArtifactKind := if o.execPackage then .execution else .program
    let start ← IO.monoMsNow
    let compiled ← IO.ofExcept (Driver.compileTypedForField o.field lowered 0 sched resolvedGroups
      kind (o.args.getD []) o.degreeBudget o.logBlowup comp aliasSpec?
      o.autoGroup o.autoGroupMaxMembers groupPlan? o.autoGroupPolicy autoGroupProfile)
    let elapsed := (← IO.monoMsNow) - start
    if o.degreeBudget then
      IO.println s!"degree-budget: logBlowup {o.logBlowup}, chosen maxDegree {compiled.chosenMaxDegree}"
    writePackageAndPin path closureBytes equationsBytes? front.input.names 0 entry
      (o.args.getD []) compiled elapsed o.stats (bigNatProofFragment := o.bigNatProofFragment)
  else if o.stats then
    let start ← IO.monoMsNow
    let (chips, chosenMaxDeg) ← IO.ofExcept (Driver.typedChipStatsForField o.field lowered 0 sched
      o.degreeBudget o.logBlowup comp aliasSpec?)
    let elapsed := (← IO.monoMsNow) - start
    if o.degreeBudget then
      IO.println s!"degree-budget: logBlowup {o.logBlowup}, chosen maxDegree {chosenMaxDeg}"
    printChipStats chips elapsed
  return 0

def runTyped (o : Options) (front : Driver.Front) (baseSched : Schedule.CircuitSchedule)
    (closureBytes : ByteArray) (equationsBytes? : Option ByteArray) : IO UInt32 := do
  if [o.paramsEntry, o.recursiveEntry, o.aggrEntry?.isSome].count true > 1 then
    IO.eprintln "ixcc-aiur: choose one structured entry ABI"
    return 2
  let aggregation := o.aggrEntry?.isSome
  let structured := o.recursiveEntry || o.paramsEntry || aggregation
  if structured && (o.field.isWide || o.enableGuesses) then
    IO.eprintln "ixcc-aiur: structured entries require the regular Goldilocks typed path"
    return 2
  if structured && (o.args.isSome || o.execPackage) then
    IO.eprintln "ixcc-aiur: structured entries build a program with witness channels; --args and --exec require a flat input"
    return 2
  if o.field.isWide then
    return ← runTypedWide o front baseSched closureBytes equationsBytes?
  let fir := front.levels.fir
  let sched : Schedule.CircuitSchedule := {
    baseSched with
    autoInline := if o.noInline then false else baseSched.autoInline
    rangeCheck := if o.pairTable then .pairTable else baseSched.rangeCheck
  }
  let start ← IO.monoMsNow
  let comp := o.compression
  let (linked, advice?, firWork) ←
    if o.enableGuesses then
      let res ← Driver.linkTypedWithGuessesIO front.levels.src fir 0 sched
        o.inlineFuse o.partialEval o.fieldLower .goldilocks comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold o.partialEvalTargeted
      let chs := res.manifest.channels.map (·.channel)
      IO.println s!"guesses: rewritten {res.resolved.length} ({chs}), skipped {res.skipped.length}"
      for (cid, reason) in res.skipped do
        IO.println s!"guesses: skipped cid={cid}: {reason}"
      pure (res.linked, res.advice, res.foldedFir)
    else
      let linked ← IO.ofExcept (Driver.linkTyped front.levels.src fir 0 sched
        o.inlineFuse o.partialEval o.fieldLower comp o.fuelErase o.fuelEraseMin o.deadFieldErase o.constFold
        o.partialEvalTargeted (if o.paramsEntry then some front.input.env else none)
        (if o.recursiveEntry then some front.input.env else none)
        (if aggregation then some front.input.env else none) (o.aggrEntry?.getD .rangeLeaf))
      pure (linked, none, linked.firWork)
  if o.bigNatProofFragment then
    IO.println "big-nat: checked whole-program proof fragment"
  if o.fuelErase then
    let diagSuffix := if linked.fuelErase.diag.isEmpty then "" else s!" [{linked.fuelErase.diag}]"
    IO.println s!"fuel-erase: erased {linked.fuelErase.erasedCount} (peel {linked.fuelErase.peelCount}, \
      pass {linked.fuelErase.passCount}, exact2Pow39 {linked.fuelErase.exact2Pow39}){diagSuffix}"
  unless linked.shapeDiag.isEmpty do
    IO.println s!"poly-shape: {linked.shapeDiag}"
  if linked.deadFieldsErased > 0 then
    IO.println s!"dead-field-erase: erased {linked.deadFieldsErased} fields"
  if linked.splitFastpathArms > 0 then
    IO.println s!"split-fastpath: outlined {linked.splitFastpathArms} cold arms"
  unless linked.bigNatPlan.isEmpty do
    let bigFuns := linked.bigNatPlan.bigVars.fold (init := ({} : Std.HashSet Nat)) fun s (fid, _) => s.insert fid
    IO.println s!"big-nat: upgraded {linked.bigNatPlan.bigVars.size} vars across {bigFuns.size} fns, \
      {linked.bigNatPlan.bigRets.size} rets, {linked.bigNatPlan.bigDataFields.size} data fields"
  let ptrEqWraps := (linked.lowered.program.functions.filter (·.name.endsWith "_slow")).length
  if ptrEqWraps > 0 then
    IO.println s!"ptr-eq: wrapped {ptrEqWraps} reflexive equality functions"
  let nonInlCount := (linked.lowered.program.functions.filter (!·.isInline)).length
  let peLabel := if o.partialEval then (if o.partialEvalTargeted then "targeted" else "true") else "false"
  IO.println s!"lowered (typed, field {o.field.label}, inline-fuse {o.inlineFuse}, \
    partial-eval {peLabel}, field-lower {o.fieldLower}, guesses {o.enableGuesses}, \
    assert-ok {o.assertOk}, emulate-gl {o.emulateGoldilocks}, blake3 {o.linkBlake3}, \
    witness-io {o.witnessIO}, tier {reprStr linked.lowered.tier}, \
    fir-shapes {linked.shapeAccepted}, ret {reprStr linked.exportRep}): \
    {linked.lowered.program.functions.length} functions ({nonInlCount} non-inline), \
    entry {linked.entry} ({(← IO.monoMsNow) - start} ms)"
  let world := Driver.typedWorldReport linked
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
  if let some entry := o.aggrEntry? then
    IO.println s!"shape: checked {entry.publicName} source signature and FIR certificate, two public digests and {entry.slots.length} private byte streams"
  else if o.recursiveEntry then
    IO.println "shape: checked recursive source signature and FIR certificate; two public digests and three private byte streams"
  else if o.paramsEntry then
    IO.println "shape: checked FIR layout for VerifyParams and eight public UInt32 words; checked prepared entry and readers"
  else if o.skipShapeCheck then
    IO.println "shape: skipped (--skip-shape-check)"
  else
    IO.println s!"shape: {Driver.shapeCheck front.levels arity} \
      (root 0 at {arity} Nat arguments; where true the claim has no stuck-source disjunct)"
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
    let groupPlan? ← loadGroupPlan? o.groupPlan
    let autoGroupProfile ← loadAutoGroupProfile o
    let kind : CompiledCert.ArtifactKind := if o.execPackage then .execution else .program
    let start ← IO.monoMsNow
    let compiled ←
      if o.certifiedCompile then
        Driver.compileTypedPackageCertifiedIO linked sched kind (o.args.getD [])
          o.maxDegree o.logBlowup o.autoGroup o.autoGroupMaxMembers groupPlan? o.autoGroupPolicy
          autoGroupProfile
      else
        Driver.compileTypedPackageIO linked sched kind (o.args.getD [])
          o.degreeBudget o.logBlowup o.autoGroup o.autoGroupMaxMembers groupPlan? o.autoGroupPolicy
          autoGroupProfile
    let elapsed := (← IO.monoMsNow) - start
    if o.degreeBudget then
      IO.println s!"degree-budget: logBlowup {o.logBlowup}, chosen maxDegree {compiled.chosenMaxDegree}"
    writePackageAndPin path closureBytes equationsBytes? front.input.names 0 linked.entry
      (o.args.getD []) compiled elapsed o.stats o.paramsEntry o.recursiveEntry o.aggrEntry? o.bigNatProofFragment
    writeDemandAdvice path front linked.firWork linked.lowered.program.functions linked.entry compiled
  else if o.stats then
    let start ← IO.monoMsNow
    let chips ← IO.ofExcept (Driver.typedChipStats linked sched o.degreeBudget o.logBlowup)
    printChipStats chips ((← IO.monoMsNow) - start)
  return 0

def run (o : Options) : IO UInt32 := do
  let some closure := o.closure
    | IO.eprintln usage; return 2
  if (o.fastGoldilocksLimbs || o.fastGoldilocksAdd) && (!o.fieldLower || o.field != .goldilocks || o.emulateGoldilocks) then
    IO.eprintln "ixcc-aiur: limb arithmetic requires native Goldilocks and --field-lower"
    return 2
  let bytes ← IO.FS.readBinFile closure
  let embedded? ←
    if o.embeddedMeta then IO.ofExcept (IxonSchedule.fromIxeBytesFast bytes)
    else pure none
  let (baseSched, embeddedSchedLoaded) ← match o.schedule with
    | some schedPath =>
      let text ← IO.FS.readFile schedPath
      let s ← IO.ofExcept (ScheduleJson.fromJsonString text)
      pure (s, false)
    | none =>
      match embedded? with
      | some (embSched, _) => pure (embSched, true)
      | none => pure (({} : Schedule.CircuitSchedule), false)
  let (baseSched, droppedIntrinsics) := Driver.dropIntrinsics o.dropIntrinsics baseSched
  unless o.dropIntrinsics.isEmpty do
    IO.println s!"drop-intrinsics: removed {droppedIntrinsics.length} binding(s) with prefix \
      {o.dropIntrinsics}: {droppedIntrinsics}"
  let embeddedGuesses : List Src.Proposal := match embedded? with
    | some (_, gs) => gs
    | none => []
  let o : Options := { o with enableGuesses := o.enableGuesses || !embeddedGuesses.isEmpty }
  if embeddedSchedLoaded || !embeddedGuesses.isEmpty then
    IO.println s!"ixon-meta: auto-loaded §7 binary metadata (byAddress {baseSched.byAddress.length}, \
      byFun {baseSched.byFun.length}, groups {baseSched.groups.length}, guesses {embeddedGuesses.length})"
  let hasScheduledIntrinsic :=
    baseSched.byAddress.any fun (_, fs) => fs.intrinsic.isSome
  let intrNoInline :=
    if o.fieldLower || o.emulateGoldilocks || o.linkBlake3 || o.witnessIO || hasScheduledIntrinsic then
      Driver.intrinsicAddresses baseSched
    else []
  let useFrontNoInline := o.frontNoInline.getD embeddedSchedLoaded
  let noInlineAddrs :=
    (intrNoInline ++
      (if useFrontNoInline then Driver.noInlineAddresses baseSched else [])).eraseDups
  let frontOpts : Driver.FrontOptions := {
    maxIxeBytes := o.maxIxeBytes
    maxBackWork := o.maxBackWork
    inlineAddrs := Driver.inlineAddresses baseSched
    anfInlineSize := o.anfInlineSize
    anfInlineRounds := o.anfInlineRounds
    anfMaxSpecs := o.anfMaxSpecs
    bigNatProofFragment := o.bigNatProofFragment
  }
  let limits := Driver.admissionLimitsFor o.maxIxeBytes
  let start ← IO.monoMsNow
  let (front, equationsBytes?) ← match o.equations with
    | some eqPath =>
      let text ← IO.FS.readFile eqPath
      let json ← IO.ofExcept (Src.Hints.checkJsonText text >>= fun () => Lean.Json.parse text)
      let f ← if o.enableGuesses then
        IO.ofExcept (Driver.frontWithGuesses bytes json o.root.toList limits noInlineAddrs frontOpts
          embeddedGuesses.toArray)
      else
        IO.ofExcept (Driver.front bytes json o.root.toList noInlineAddrs limits frontOpts)
      pure (f, some text.toUTF8)
    | none =>
      let f ← if !embeddedGuesses.isEmpty then
        IO.ofExcept (Driver.frontAutoWithGuesses bytes embeddedGuesses.toArray o.root.toList limits
          noInlineAddrs frontOpts)
      else
        IO.ofExcept (Driver.frontAuto bytes o.root.toList limits noInlineAddrs frontOpts)
      pure (f, none)
  let fir := front.levels.fir
  IO.println s!"front: roots {front.input.names}, fir functions {fir.funList.length}, \
    constructors {fir.ctors.length}, exports {fir.exports.length} ({(← IO.monoMsNow) - start} ms)"
  if o.typed || o.enableGuesses || o.partialEval || o.fieldLower ||
     o.field != .goldilocks || o.compression.hasNonDefault then
    return ← runTyped o front baseSched bytes equationsBytes?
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
  if o.skipShapeCheck then
    IO.println "shape: skipped (--skip-shape-check)"
  else
    IO.println s!"shape: {Driver.shapeCheck front.levels arity} \
      (root 0 at {arity} Nat arguments; where true the claim has no stuck-source disjunct)"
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
    writePackageAndPin path bytes equationsBytes? front.input.names 0 linked.entry
      (o.args.getD []) compiled elapsed o.stats
  else if o.stats then
    let start ← IO.monoMsNow
    let chips ← IO.ofExcept (Driver.chipStats linked {} o.degreeBudget o.logBlowup)
    printChipStats chips ((← IO.monoMsNow) - start)
  return 0

end IxCC.AiurBackend.Main

def main (argv : List String) : IO UInt32 := do
  match IxCC.AiurBackend.Main.parse argv {} with
  | .ok o => IxCC.AiurBackend.Main.run o
  | .error e =>
    IO.eprintln s!"ixcc-aiur: {e}"
    IO.eprintln IxCC.AiurBackend.Main.usage
    return 2
