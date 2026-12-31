module
public import Cli
public import Ix.Address.Admission
public import Ix.AssumptionTree
public import Ix.ClaimContext
public import Ix.Cli.TableAdmission
public import Ix.Cli.BatchVerifier
public import Ix.DynamicLink.Codec
public import Ix.Cert.MultiStark.StarkKey

/-! # The claims `ix verify` and `ix compress` accept by default

A verified proof establishes its claim only as far as a theorem states it, and a
claim can be conditional or state something other than typing. For the default
certified compiled IxVM (`IxVM-C`), `IxCCAiur.IxVM.CompiledEndToEnd`,
`Refine.EndToEnd.CompiledIxVMAggrE2E`, `Refine.EndToEnd.CompiledIxVMOuterE2E`,
`Refine.EndToEnd.ConstructiveMultiHopE2E`, and `Refine.EndToEnd.CompiledIxVMDlcOuterE2E` cover
direct, aggregated, and shrunk outer proofs; for the isolated independent-TCB
Aiur-authored IxVM-A (`--backend ixvm-a`), `IxVM.Refinement.Endpoint.circuitComposed`
states `check` and `checkEnv` claims for IxVM circuit runs (not yet linked to STARK
verifier acceptance) with no user axioms, no assumed leaves, and no literal class,
each together with an accepted `binding` claim for the same role table (`statement`
prints what each route gives). These commands accept the typing claims `check` and
`checkEnv`, and by default refuse one

- that names another specification set than this build's. No flag accepts it:
  the circuit pins the digest, so a mismatch means that this build and the
  artifact the proof was made with disagree;
- relative to a role binding other than the default role table (unless discharged
  by a verified `--binding-proof` or accepted under `--allow-custom-binding`), or
  to a literal class (`--allow-custom-binding`);
- that depends on axioms beyond the standard three (`--allow-axioms`);
- that assumes its role binding meets the specifications instead of validating
  it, where no binding proof discharges that (`--allow-assumed-binding`);
- that is conditional on typing assumptions, the assumed leaves another proof
  must discharge (`--allow-assumptions`).

Every other kind of claim is refused unless its own flag accepts it:
`--allow-eval-claim` (no normal-form guarantee), `--allow-reveal-claim`,
`--allow-contains-claim` and
`--allow-binding-claim` (a binding claim names a specification set too, which
must be this build's). A command given a binding proof for the purpose
(`ix verify --binding-proof`) checks that proof's claim itself and needs no flag.

A `catalog` claim is refused on every path but one, as a conjunction of member
claims whose conditions it does not show: `ix verify --aggregate --ixc`
recomputes the claim from the catalog's manifest and pieces and admits each
member under the rules above (`Ix.Cli.CatalogAggregate.verifyCatalog`).

Dynamic-linking claims (`--dynamic-claim`) are also refused by default: Tier-1
`DynamicLinkStatement` (`0xE8 0x0D`) requires an explicit
`--allow-dynamic-circuit <vk>:<entry>:<nin>:<nout>` allowlist entry, and Mode-3a
`LinkedClaim` (validators `12`/`13`) requires a separate
`--allow-linked-circuit` entry pinning the full equality-bridge tuple.

For a claim under a role table other than the default one, `admit` runs the
kernel's executable admission (`Ix.Cli.TableAdmission`) for diagnostics only (when
`--allow-custom-binding` is not passed); it does NOT relax the `customBinding` test
of `refusal`. A non-default role table requires either a verified `--binding-proof`
or `--allow-custom-binding`, and in every case its role-table bytes must pass
`checkPinnedLiteralRolesPure` (`admitPinnedRoles` at `.committed`, or
`.trustAnchors` under `--allow-custom-literal-support`). No theorem connects kernel
table admission to the table validity `circuitComposed` takes from a `binding` claim
(`IxVM.consistent`, which takes it as a premise, is an unproved reduction), and the
report says so.

`statement` says what an admitted claim states, for the verifier's report: its
kind, its subject, the theorem that covers it or that none does, and its
conditions, each with what discharges it or the flag that accepted it open. -/

public section

namespace Ix.Cli.ClaimPolicy

/-- Explicit allowlist entry for a Tier-1 standalone `DynamicLinkStatement` (`0xE8 0x0D`).
VK-wide wildcards and unpinned I/O arities are forbidden: `vkDigest`, exact `entryIdx`,
`numInputs` (`nin`), and `numOutputs` (`nout`) must all be pinned. -/
structure AllowedDynamicCircuit where
  vkDigest : Address
  entryIdx : UInt64
  numInputs : UInt32
  numOutputs : UInt32
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Explicit allowlist entry for a Mode-3a (`LinkedClaim`, validators `12`/`13`) equality-bridge
accelerator circuit. Separate from Tier-1 `AllowedDynamicCircuit`: Mode 3a requires
`codec = ixonAddrPair` and pins the full `(vkDigest, entryIdx, codec, targetConst, certConst, evalType)`
tuple so a non-equality Tier-1 circuit or mismatched bridge/type can never discharge an `EvalAssumption`. -/
structure AllowedLinkedCircuit where
  vkDigest : Address
  entryIdx : UInt64
  codec : Ix.DynamicLink.CodecTag := .ixonAddrPair
  targetConst : Address
  certConst : Address
  evalType : Address
  deriving BEq, Repr, Inhabited, DecidableEq

/-- Which claims a command accepts beyond the unconditional typing claims under
the default role table. -/
structure Policy where
  /-- `--allow-eval-claim`: accept an `eval` claim without a normal-form guarantee. -/
  eval : Bool := false
  customBinding : Bool := false
  /-- `--allow-custom-literal-support`: accept a custom role table whose pinned literal-support
  roles (`Role.pinnedToReference`) differ from the default role table (keeping `True` and
  `True.intro` pinned, matching `ixck check --allow-custom-literal-support`, IX-7). -/
  customLiteralSupport : Bool := false
  axioms : Bool := false
  assumedBinding : Bool := false
  assumptions : Bool := false
  reveal : Bool := false
  contains : Bool := false
  binding : Bool := false
  /-- `--allow-elab-claim`: accept standalone frontend elaboration claims (`ElabClaim`). -/
  elabClaim : Bool := false
  /-- Allowlisted Tier-1 external circuits (`<vkDigest>:<entryIdx>:<nin>:<nout>`; no VK wildcard
  or unpinned I/O arity). Authorizes standalone `DynamicLinkStatement` (`0xE8 0x0D`) claims ONLY —
  NEVER Mode-3a `LinkedClaim` (validators `12`/`13`). -/
  allowedDynamicCircuits : Array AllowedDynamicCircuit := #[]
  /-- Allowlisted Mode-3a equality-bridge circuits pinning
  `(vkDigest, entryIdx, codec = ixonAddrPair, targetConst, certConst, evalType)`.
  Empty by default: every validator `12`/`13` (`LinkedClaim`) proof or non-empty
  `linkedCircuits` root is refused unless explicitly allowlisted via
  `--allow-linked-circuit`. -/
  allowedLinkedCircuits : Array AllowedLinkedCircuit := #[]
  deriving Repr, Inhabited

/-- Parse one `--allow-dynamic-circuit` allowlist specifier for Tier-1 `DynamicLinkStatement`:
strictly `<64-hex-vk-digest>:<entry-idx>:<nin>:<nout>`. VK-wide `<vk-hex>` wildcards and
unpinned I/O arities (`<vk-hex>:<entry-idx>`) are rejected. -/
def parseAllowedDynamicCircuit (spec : String) : Except String AllowedDynamicCircuit := do
  let parts := spec.splitOn ":"
  match parts with
  | [_vkHex] =>
    throw s!"--allow-dynamic-circuit: VK-wide wildcard is forbidden; expected <vk-hex>:<entry-idx>:<nin>:<nout>, got '{spec}'"
  | [_vkHex, _idxStr] =>
    throw s!"--allow-dynamic-circuit: unpinned I/O arity is forbidden; expected <vk-hex>:<entry-idx>:<nin>:<nout>, got '{spec}'"
  | [vkHex, idxStr, ninStr, noutStr] =>
    let some vkDigest := Address.fromString vkHex
      | throw s!"--allow-dynamic-circuit: invalid 64-hex VK digest '{vkHex}'"
    let some idx := idxStr.toNat?
      | throw s!"--allow-dynamic-circuit: invalid entry index '{idxStr}'"
    if idx ≥ UInt64.size then
      throw s!"--allow-dynamic-circuit: entry index '{idxStr}' exceeds u64"
    let some nin := ninStr.toNat?
      | throw s!"--allow-dynamic-circuit: invalid input arity '{ninStr}'"
    if nin ≥ UInt32.size then
      throw s!"--allow-dynamic-circuit: input arity '{ninStr}' exceeds u32"
    let some nout := noutStr.toNat?
      | throw s!"--allow-dynamic-circuit: invalid output arity '{noutStr}'"
    if nout ≥ UInt32.size then
      throw s!"--allow-dynamic-circuit: output arity '{noutStr}' exceeds u32"
    pure {
      vkDigest
      entryIdx := UInt64.ofNat idx
      numInputs := UInt32.ofNat nin
      numOutputs := UInt32.ofNat nout
    }
  | _ =>
    throw s!"--allow-dynamic-circuit: expected <vk-hex>:<entry-idx>:<nin>:<nout>, got '{spec}'"

/-- Parse all `--allow-dynamic-circuit` flag values, failing closed on any malformed entry. -/
def parseAllowedDynamicCircuits (specs : Array String) :
    Except String (Array AllowedDynamicCircuit) :=
  specs.mapM parseAllowedDynamicCircuit

/-- Parse one `--allow-linked-circuit` allowlist specifier for Mode-3a `LinkedClaim` (validators `12`/`13`).
Accepts `<vk-hex>:<entry-idx>:<target-hex>:<cert-hex>:<eval-type-hex>` (pinning `codec = ixonAddrPair`)
or `<vk-hex>:<entry-idx>:<codec>:<target-hex>:<cert-hex>:<eval-type-hex>` where `<codec>` must be
`1` or `ixonAddrPair`. Rejects VK wildcards, unpinned `(vk, entry)` pairs, and non-`ixonAddrPair` codecs. -/
def parseAllowedLinkedCircuit (spec : String) : Except String AllowedLinkedCircuit := do
  let parts := spec.splitOn ":"
  let (vkHex, idxStr, targetHex, certHex, evalTypeHex) ← match parts with
    | [vkHex, idxStr, targetHex, certHex, evalTypeHex] =>
      pure (vkHex, idxStr, targetHex, certHex, evalTypeHex)
    | [vkHex, idxStr, codecStr, targetHex, certHex, evalTypeHex] =>
      if codecStr == "1" || codecStr == "ixonAddrPair" then
        pure (vkHex, idxStr, targetHex, certHex, evalTypeHex)
      else
        throw s!"--allow-linked-circuit: Mode 3a requires codec '1' or 'ixonAddrPair', got '{codecStr}'"
    | _ =>
      throw s!"--allow-linked-circuit: expected <vk-hex>:<entry-idx>:<target-hex>:<cert-hex>:<eval-type-hex> \
        (or with explicit :ixonAddrPair: codec), got '{spec}'"
  let some vkDigest := Address.fromString vkHex
    | throw s!"--allow-linked-circuit: invalid 64-hex VK digest '{vkHex}'"
  let some idx := idxStr.toNat?
    | throw s!"--allow-linked-circuit: invalid entry index '{idxStr}'"
  if idx ≥ UInt64.size then
    throw s!"--allow-linked-circuit: entry index '{idxStr}' exceeds u64"
  let some targetConst := Address.fromString targetHex
    | throw s!"--allow-linked-circuit: invalid 64-hex targetConst '{targetHex}'"
  let some certConst := Address.fromString certHex
    | throw s!"--allow-linked-circuit: invalid 64-hex certConst '{certHex}'"
  let some evalType := Address.fromString evalTypeHex
    | throw s!"--allow-linked-circuit: invalid 64-hex evalType '{evalTypeHex}'"
  pure {
    vkDigest
    entryIdx := UInt64.ofNat idx
    codec := .ixonAddrPair
    targetConst
    certConst
    evalType
  }

/-- Parse all `--allow-linked-circuit` flag values, failing closed on any malformed entry. -/
def parseAllowedLinkedCircuits (specs : Array String) :
    Except String (Array AllowedLinkedCircuit) :=
  specs.mapM parseAllowedLinkedCircuit

/-- Whether `pol` explicitly allowlists `(vkDigest, entryIdx, numInputs, numOutputs)` for Tier-1
`DynamicLinkStatement`, pinning the input/output arity split. -/
@[expose] def Policy.allowsDynamicCircuit (pol : Policy) (vkDigest : Address) (entryIdx : UInt64)
    (numInputs numOutputs : Nat) : Bool :=
  pol.allowedDynamicCircuits.any fun a =>
    a.vkDigest == vkDigest && a.entryIdx == entryIdx &&
    a.numInputs.toNat == numInputs && a.numOutputs.toNat == numOutputs

/-- Whether `pol` explicitly allowlists a Mode-3a `LinkedCircuitEntry`, pinning the full
`(vkDigest, entryIdx, codec = ixonAddrPair, targetConst, certConst, evalType)` tuple. -/
def Policy.allowsLinkedEntry (pol : Policy) (entry : Ix.DynamicLink.LinkedCircuitEntry) : Bool :=
  entry.codec == .ixonAddrPair &&
  pol.allowedLinkedCircuits.any fun a =>
    a.vkDigest == entry.vkDigest &&
    a.entryIdx == entry.entryIdx &&
    a.codec == .ixonAddrPair &&
    a.targetConst == entry.targetConst &&
    a.certConst == entry.certConst &&
    a.evalType == entry.evalType

/-- Checked policy parsing from CLI flags (fails closed on invalid `--allow-dynamic-circuit`
or `--allow-linked-circuit`). -/
def ofParsedChecked (p : Cli.Parsed) : Except String Policy := do
  let rawDyn := (p.flag? "allow-dynamic-circuit").map (·.as! (Array String)) |>.getD #[]
  let allowedDynamicCircuits ← parseAllowedDynamicCircuits rawDyn
  let rawLinked := (p.flag? "allow-linked-circuit").map (·.as! (Array String)) |>.getD #[]
  let allowedLinkedCircuits ← parseAllowedLinkedCircuits rawLinked
  pure {
    eval := p.hasFlag "allow-eval-claim"
    customBinding := p.hasFlag "allow-custom-binding"
    customLiteralSupport := p.hasFlag "allow-custom-literal-support"
    axioms := p.hasFlag "allow-axioms"
    assumedBinding := p.hasFlag "allow-assumed-binding"
    assumptions := p.hasFlag "allow-assumptions"
    reveal := p.hasFlag "allow-reveal-claim"
    contains := p.hasFlag "allow-contains-claim"
    binding := p.hasFlag "allow-binding-claim"
    elabClaim := p.hasFlag "allow-elab-claim"
    allowedDynamicCircuits
    allowedLinkedCircuits
  }

/-- A typing claim's assumptions (assumed leaves). -/
@[expose] def assumptionsOf : Ix.Claim → Option Address
  | .eval _ _ _ a | .check _ _ a | .checkEnv _ _ a => a
  | _ => none

/-- The claim's kind, as `ix claim` names it. -/
def kind : Ix.Claim → String
  | .eval .. => "eval"
  | .check .. => "check"
  | .checkEnv .. => "check-env"
  | .reveal .. => "reveal"
  | .contains .. => "contains"
  | .catalog .. => "catalog"
  | .binding .. => "binding"
  | .compile .. => "compile"
  | .elab .. => "elab"

/-- The specification set a claim names: a typing claim's context's, or a binding
claim's. -/
@[expose] def specOf? : Ix.Claim → Option Address
  | .binding spec _ => some spec
  | c => c.context?.map (·.spec)

/-- The refusal of a claim kind that `allowed` does not accept, naming its flag. -/
@[expose] def kindFlagged (allowed : Bool) (what flag : String) : Option String :=
  if allowed then none else some s!"the claim is {what}; pass --{flag} to accept it"

/-- Why `pol` refuses a claim for its kind, if it does: typing claims never, a
catalog always, any other kind unless its flag accepts it. -/
@[expose] def kindRefusal (pol : Policy) : Ix.Claim → Option String
  | .eval .. | .check .. | .checkEnv .. => none
  | .catalog members => some s!"the claim is a catalog (members {members}), a conjunction \
      of member claims whose conditions it does not show; verify it with --aggregate --ixc \
      CATALOG, which recomputes it from the catalog's manifest and admits each member"
  | .reveal .. =>
    kindFlagged pol.reveal "a reveal claim, which states no typing" "allow-reveal-claim"
  | .contains .. =>
    kindFlagged pol.contains "a contains claim, which states no typing" "allow-contains-claim"
  | .binding .. =>
    kindFlagged pol.binding "a binding claim, which states no typing" "allow-binding-claim"
  | .compile .. => some "the claim is a compile claim (IxCC), which states no typing; verify it \
      with the IxCC certificate checker"
  | .elab ec =>
    if ec.fullCompiler then
      some "the claim is a host-only fullCompiler elab claim (FLAG_FULL_COMPILER = 0x10), \
        which is not proved by any certified frontend circuit"
    else
      kindFlagged pol.elabClaim
        "an elaboration claim (ElabClaim), which states frontend parsing/elaboration rather than kernel typing"
        "allow-elab-claim"

/-- Why `pol` refuses `claim`, if it does. `bindingDischarged`: a binding proof
for the claim's own role table was verified with it, which discharges both an
assumed binding and a custom role table (never a literal class);
`assumptionsDischarged`: the proofs verified with it own every assumed leaf (a
whole shard partition); `tableAdmitted`: whether the kernel's executable
admission accepted the claim's role table (reported for diagnostics only; it
does NOT relax `--allow-custom-binding`). -/
@[expose] def refusal (pol : Policy) (claim : Ix.Claim) (bindingDischarged : Bool := false)
    (assumptionsDischarged : Bool := false) (tableAdmitted : Bool := false) :
    Except String (Option String) := do
  let _ := tableAdmitted
  let spec ← Ix.SpecDigest.specDigest
  if let some named := specOf? claim then
    if named != spec then
      return some s!"the claim names the specification set {named}, not this build's {spec}; \
        this build and the artifact the proof was made with disagree"
  if let .eval .. := claim then
    if !pol.eval then
      return some "an eval claim has no proved normal-form guarantee. Pass --allow-eval-claim to accept it"
  let some ctx := Ix.Claim.context? claim | return kindRefusal pol claim
  let default ← Ix.Kernel.Reader.defaultTableAddress
  if !pol.customBinding && !(bindingDischarged && !ctx.literalClass) &&
      (ctx.literalClass || ctx.binding != default) then
    if ctx.literalClass then
      return some s!"the claim is relative to the literal class {ctx.binding}, not the default \
        role table {default}; pass --allow-custom-binding to accept it"
    else
      return some s!"the claim is relative to the role binding {ctx.binding}, not the default \
        role table {default}; verify a binding proof for it (--binding-proof) or pass \
        --allow-custom-binding to accept it"
  if !pol.axioms then
    if let some ax := ctx.axioms then
      return some s!"the claim depends on the user axioms {ax}; pass --allow-axioms to accept it"
  if !pol.assumedBinding && ctx.bindingAssumed && !(bindingDischarged && !ctx.literalClass) then
    return some s!"the claim assumes its role binding {ctx.binding} meets the specifications; \
      verify a binding proof with it, or pass --allow-assumed-binding to accept it"
  if !pol.assumptions && !assumptionsDischarged then
    if let some root := assumptionsOf claim then
      return some s!"the claim is conditional on the typing assumptions {root}; \
        pass --allow-assumptions to accept it"
  return none

/-- The specification-set condition: `named`, against this build's `spec`. -/
def specLine (spec named : Address) : String :=
  s!"specification set: {named}{if named == spec then ", this build's" else ", not this build's"}"

/-- How a verified proof reaches its claim, for the report's `theorem` line: a handwritten
IxVM proof (`IxVM::verify_claim`), a compiled IxVM proof (`--ixvm-compiled`, certified or
explicitly opted-out uncertified), an aggregation root (`MultiStark::ix_aggr`, handwritten or
compiled IxVM), or a compressed or shrunk proof of an aggregation root (handwritten or compiled
IxVM). -/
inductive Route where
  | direct
  | compiledDirect (certified : Bool := true)
  | compiledFrontend (certified : Bool := true) (program : String := "frontend-ixon-lite")
  | aggregate (fixedIxvmVk : Bool := false)
  | compressed (devKeysOuter : Bool := false) (devSrs : Bool := false)
      (fixedIxvmVk : Bool := false)
  | compiledAggregated (uncertified : Bool := false) (fixedIxvmVk : Bool := false)
  | compiledCompressed (uncertified : Bool := false) (zk : Bool := false)
      (fixedIxvmVk : Bool := false) (devKeysOuter : Bool := false)
  deriving BEq, Repr, Inhabited

/-- Whether `route` is a direct single-claim IxVM proof (handwritten or compiled). -/
def Route.isDirect : Route → Bool
  | .direct | .compiledDirect _ | .compiledFrontend _ _ => true
  | .aggregate _ | .compressed _ _ _ | .compiledAggregated _ _ | .compiledCompressed _ _ _ _ => false

/-- A typing claim's conditions under `ctx`, each with what discharges it where
the claim is verified, or the flag that accepts it open. `spec` is this build's
specification digest, `default` the default role table's address; the rest as
`refusal`'s arguments. -/
def typingConditions (spec default : Address) (ctx : Ix.ClaimContext)
    (assumptions : Option Address) (bindingDischarged assumptionsDischarged tableAdmitted : Bool)
    (route : Route := .direct) (unestablished? : Option String := none) : List String :=
  let unestNote := match unestablished? with
    | some why => s!"; kernel table admission not established: {why}"
    | none => ""
  let table :=
    if ctx.literalClass then
      s!"role table: any with the literal class {ctx.binding} (open; accepted under \
        --allow-custom-binding)"
    else if ctx.binding == default then s!"role table: {ctx.binding}, the default role table"
    else if bindingDischarged then
      if tableAdmitted then
        s!"role table: {ctx.binding}, admitted by the kernel's executable admission and discharged \
          by the verified binding proof for this table (not the default role table {default})"
      else
        s!"role table: {ctx.binding}, discharged by the verified binding proof for this table \
          (not the default role table {default}{unestNote})"
    else if tableAdmitted then s!"role table: {ctx.binding}, admitted by the kernel's executable \
      admission here (not the default role table {default}; no theorem connects that admission to \
      the table's validity under IxVM; accepted under --allow-custom-binding)"
    else s!"role table: {ctx.binding}, not admitted here (open; accepted under \
      --allow-custom-binding) (not the default role table {default}{unestNote})"
  let axioms := match ctx.axioms with
    | none => "axioms: the standard three only (propext, Classical.choice, Quot.sound)"
    | some ax => s!"axioms: the standard three and the user axioms {ax} (open; accepted under \
        --allow-axioms)"
  let binding :=
    if !ctx.bindingAssumed then
      if !route.isDirect then "role binding: not assumed by the root claim; validated by the \
        proofs under it (lazily, as far as each check uses the table, or by a binding proof the \
        aggregation verified)"
      else if bindingDischarged then "role binding: validated lazily by this proof (only the roles \
        its check uses); the table's validity is established by the binding proof verified with it"
      else "role binding: validated lazily by this proof (only the roles its check uses); the \
        table's validity is established only by a binding proof for it, which this run did not verify"
    else if bindingDischarged then
      "role binding: assumed to meet the specifications, discharged by the verified binding proof \
        for this table"
    else "role binding: assumed to meet the specifications (open; accepted under \
      --allow-assumed-binding)"
  let leaves := match assumptions with
    | none => "typing assumptions: none"
    | some root =>
      if assumptionsDischarged then
        s!"typing assumptions: the leaves under {root}, owned by the partition verified with it"
      else s!"typing assumptions: the leaves under {root} (open; accepted under \
        --allow-assumptions)"
  [specLine spec ctx.spec, table, axioms, binding, leaves]

/-- Whether `mode` is `BatchVerifier.Mode.lean` (fails closed for `.rust` and `.internal`,
both of which rely on the Rust verifier alone). -/
@[expose] def isLeanVerifier : BatchVerifier.Mode → Bool
  | .lean => true
  | _ => false

/-- Theorem line emitted whenever `verifierMode` is not `BatchVerifier.Mode.lean`. -/
@[expose] def nonLeanVerifierTheoremLine : String :=
  "theorem: none" ++ "; a Rust verifier alone accepted this proof; no Lean soundness theorem covers it"

/-- What the theorem covering a typing claim gives, or that none covers it, for
the report. `bindingDischarged`: a binding proof for the claim's own table was
verified with it; `route`: how the proof reaches the claim (handwritten IxVM,
certified or uncertified compiled IxVM, handwritten/compiled aggregation, or
compressed/shrunk outer proof, including `--dev-keys` outer attribution).
Handwritten direct runs report `theorem: none` while noting
`IxVM.Refinement.Endpoint.circuitComposed` (which does not yet link STARK acceptance
to IxVM circuit runs);
certified compiled IxVM runs cite `IxCCAiur.IxVM.CompiledEndToEnd` /
`IxCCAiur.IxVM.CompiledDriverBridge` / `Refine.EndToEnd.StreamDriverFixedE2E` (direct),
`Refine.EndToEnd.CompiledIxVMAggrE2E` / `Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E` /
`Refine.EndToEnd.StreamDriverFixedRootedE2E` (aggregated), and
`Refine.EndToEnd.CompiledIxVMOuterE2E` / `Refine.EndToEnd.StreamDriverFixedRootedE2E` +
historical `OuterCompact.outerVerify{_zk,}_sound*` alongside active 0.6.0 Pure `v7` / Option D2
`CertiWHIR v2` (`F9 04`/`F9 05`) capstones under `theorem: none`.
All theorem statements concern models in set theory, not
typing by Lean's kernel; these results do not establish normal forms for `eval`, user axioms,
undischarged assumed leaves or bindings, literal classes, uncertified compiled
artifacts, unpinned `--dev-keys` outer shrinker keys, or known-trapdoor
`--dev-srs` development setups. -/
@[expose] def theoremLine (claim : Ix.Claim) (bindingDischarged tableAdmitted : Bool) (route : Route)
    (verifierMode : BatchVerifier.Mode := .lean)
    (defaultTable? : Option Address := none) : Option String :=
  if !isLeanVerifier verifierMode then
    some nonLeanVerifierTheoremLine
  else
  let isCustomUnbound (ctx : Ix.ClaimContext) : Bool :=
    match defaultTable? with
    | some defTbl => !ctx.literalClass && ctx.binding != defTbl && !bindingDischarged
    | none => false
  let compiledTypingScope (certified : Bool) (ctx : Ix.ClaimContext) (asm : Option Address) : String :=
    if !certified then
      "theorem: none; verified against an UNCERTIFIED compiled IxVM artifact \
        (--allow-uncertified-ixvm); IxCCAiur.IxVM.CompiledEndToEnd covers only certified \
        --params-entry builds (certified_build=true, certified_artifact=true, params_entry=true, \
        fuel_erase_min>=2^55, static_hfuel_ok=true)"
    else if ctx.axioms.isSome || ctx.literalClass then
      "theorem: none; IxCCAiur.IxVM.CompiledEndToEnd / CompiledChain consider model \
        existence only for check and check-env claims with no user axioms and no literal class"
    else if ctx.bindingAssumed && !bindingDischarged then
      "theorem: none; claim assumes its role binding meets the specifications \
        (bindingAssumed=true, accepted only under --allow-assumed-binding without \
        --binding-proof); no compiled-IxVM soundness theorem covers an undischarged \
        assumed-binding claim"
    else if asm.isSome then
      "theorem: none; IxCCAiur.IxVM.CompiledChain requires ShardedLeafContract (an open assumption \
        on assumed leaves), a closed partition, and the linked program and clock checks"
    else if bindingDischarged then
      s!"theorem: none; standalone ix verify does not replay the offline linked program and \
        translation checks (checked in CI on the pinned artifact via verify-ixvm-pin, \
        CheckIxvmFirDriver.lean, and VerifyIxvmTranslateClosure.sh). Related results: \
        IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked \
        and Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked \
        (zero-hBound checkLinked + CompiledVerifyBridge + CompiledChain + ModulesArtifact + \
        CertiFRI ~123b classical byte-ROM, per-chip shipped IxVM-C build), with the compiled-IxVM \
        binding proof for role table {ctx.binding} verified in this run, state (for historical \
        Protocol v6 Fp^3 + BLAKE3 keys, ixvmClaimLength=10; active 0.6.0 runtime uses Pure \
        Protocol v7 F9 00/F9 02 Fp^5 + BLAKE2b-512 verified by V7PureVerifier / \
        verifyV7Envelope_qrom128_capstone): a hash collision, or the role table is valid and \
        the claimed constants' non-empty environment has a model in every set theory. They state \
        no typing by Lean's kernel"
    else
      s!"theorem: none; standalone ix verify does not replay the offline linked program and \
        translation checks (checked in CI on the pinned artifact via verify-ixvm-pin, \
        CheckIxvmFirDriver.lean, and VerifyIxvmTranslateClosure.sh). Related results: \
        IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_fields16_withCap_fused_stream_perChip_of_checkLinked \
        and Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_single_run_vset_full_bits_124_pinned_of_checkLinked \
        (zero-hBound checkLinked + CompiledVerifyBridge + CompiledChain + CertiFRI ~124b \
        classical byte-ROM, per-chip shipped IxVM-C build) concern a single certified compiled \
        IxVM run (historical Protocol v6 Fp^3 + BLAKE3 key, ixvmClaimLength=10; active 0.6.0 \
        runtime executes Pure Protocol v7 F9 00/F9 02 Fp^5 + BLAKE2b-512 via V7PureVerifier / \
        verifyV7Envelope_qrom128_capstone), stating a hash collision or a non-empty environment \
        with a model in every set theory under Ix's kernel rules. Full two-run role-table validity \
        (compiled_ixvm_certified_two_run_soundness_withCap_fused_fromExport_perChip / \
        Refine.EndToEnd.StreamDriverFixedE2E.compiled_ixvm_driver_two_run_vset_full_bits_123_pinned_of_checkLinked, \
        ~123b classical byte-ROM) additionally requires an accepted binding proof for role table \
        {ctx.binding}, which this run did not verify (ix verify --binding-proof)" ++
      (if tableAdmitted then "; the kernel's admission of the table is not such a proof" else "") ++
      "; they state no typing by Lean's kernel"
  let compiledAggrScope (isCheckEnv compressed uncertified zk fixedIxvmVk devKeysOuter : Bool)
      (ctx : Ix.ClaimContext) (asm : Option Address) : String :=
    let aggrBridge :=
      if fixedIxvmVk then
        "Ix.Cert.Aggr.MultiStarkAggrPcd + Ix.Cert.Aggr.FixedIxvmKey (--fixed-ixvm-vk)"
      else
        "Ix.Cert.Aggr.MultiStarkAggrPcd"
    let theoremName :=
      if compressed then
        if zk then
          if fixedIxvmVk then
            "Refine.EndToEnd.CompiledIxVMOuterE2E (compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip; single-final-proof, 1-hop wide compiled-trace-v1 shrinker (`--hops 1`): Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip; multi-hop relativized PCD: MultiStarkAggrPcd.multiHopShrink_relativized_pcd; 19-shape fixed-key rooted outer capstones: Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted / Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted; historical retired v6: Refine.EndToEnd.CompiledIxVMAggrE2E + Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7 / Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7)"
          else
            "Refine.EndToEnd.CompiledIxVMOuterE2E (compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip; single-final-proof, 1-hop wide compiled-trace-v1 shrinker (`--hops 1`): Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_zk_pinnedVk_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip; multi-hop relativized PCD: MultiStarkAggrPcd.multiHopShrink_relativized_pcd; historical retired v6: Refine.EndToEnd.CompiledIxVMAggrE2E + Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_bits_123_7 / Ix.Cert.MultiStark.OuterCompact.outerVerify_zk_sound_pinnedVk_bits_123_7)"
        else if fixedIxvmVk then
          "Refine.EndToEnd.CompiledIxVMOuterE2E (compiled_ixvm_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip; single-final-proof, 1-hop wide compiled-trace-v1 shrinker (`--hops 1`): Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip; multi-hop relativized PCD: MultiStarkAggrPcd.multiHopShrink_relativized_pcd; 19-shape fixed-key rooted outer capstones: Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_outer_aggr_of_known_target_pinned_of_checkLinked_rooted / Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_outer_aggr_of_known_target_rooted; historical retired v6: Refine.EndToEnd.CompiledIxVMAggrE2E + Ix.Cert.MultiStark.OuterCompact.outerVerify_sound)"
        else
          "Refine.EndToEnd.CompiledIxVMOuterE2E (compiled_ixvm_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_withCap_fused_stream_fromExport_perChip; single-final-proof, 1-hop wide compiled-trace-v1 shrinker (`--hops 1`): Refine.EndToEnd.CompiledIxVMOuterExtract.compiled_ixvm_outer_compact_extract_handwritten_aggr_sharded_topoOrdered_vset_e2e_withCap_fused_stream_fromExport_perChip; multi-hop relativized PCD: MultiStarkAggrPcd.multiHopShrink_relativized_pcd; historical retired v6: Refine.EndToEnd.CompiledIxVMAggrE2E + Ix.Cert.MultiStark.OuterCompact.outerVerify_sound)"
      else
        if fixedIxvmVk then
          "Refine.EndToEnd.CompiledIxVMAggrE2E (compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip; 19-shape fixed-key rooted capstones: Refine.EndToEnd.StreamDriverFixedRootedE2E.fixed_aggr_vset_of_treeClosed_pinned_of_checkLinked_rooted / Refine.EndToEnd.CompiledIxVMFixedAggrRootedE2E.fixed_aggr_vset_of_treeClosed_rooted)"
        else
          "Refine.EndToEnd.CompiledIxVMAggrE2E (compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_withCap_fused_stream_fromExport_perChip)"
    if compressed && devKeysOuter then
      if uncertified then
        s!"theorem: none; WARNING: unpinned --dev-keys outer shrinker key (and UNCERTIFIED \
          compiled IxVM artifact), which is outside the proved theorem envelope; {theoremName} \
          covers only pinned shrinker keys in tools/formal-aiur.keys and certified \
          --params-entry builds"
      else
        s!"theorem: none; WARNING: unpinned --dev-keys outer shrinker key (outer verifying key is \
          not checked against tools/formal-aiur.keys and is outside the proved theorem envelope); \
          {theoremName} covers only pinned shrinker keys"
    else if uncertified then
      s!"theorem: none; WARNING: verified against an UNCERTIFIED compiled IxVM artifact \
        (--allow-uncertified-ixvm or unpinned --dev-keys), which is outside the proved theorem \
        envelope; {theoremName} covers only certified --params-entry builds with authoritative \
        pins (certified_build=true, certified_artifact=true, params_entry=true, \
        fuel_erase_min>=2^55, static_hfuel_ok=true)"
    else if !isCheckEnv then
      "theorem: none; compiled-IxVM aggregation and outer-STARK soundness theorems cover closed \
        CheckEnv roots only, not single-constant check claims"
    else if ctx.axioms.isSome || ctx.literalClass then
      s!"theorem: none; {theoremName} considers compiled-IxVM aggregation soundness \
        only for check-env claims with no user axioms and no literal class"
    else if isCustomUnbound ctx then
      s!"theorem: none; custom role table {ctx.binding} (not the default role table) was accepted \
        under --allow-custom-binding without a verified binding proof"
    else if ctx.bindingAssumed then
      s!"theorem: none; {theoremName} covers only claims whose role binding was validated or \
        discharged (bindingAssumed=true is accepted only under --allow-assumed-binding)"
    else if asm.isSome then
      s!"theorem: none; {theoremName} considers compiled-IxVM aggregation soundness \
        only for closed check-env roots with no undischarged typing assumptions"
    else
      let stage := if compressed then
        if zk then
          " (active 0.6.0 runtime: hiding Option D2 CertiWHIR v2 F9 05 / Pure v7-zk F9 02 via verifyBoundWhirV2_zk_qrom128_hvzk_capstone; historical retired Protocol v6-zk OuterCompact citations below)"
        else
          " (active 0.6.0 runtime: transparent Option D2 CertiWHIR v2 F9 04 / Pure v7 F9 00 via verifyBoundWhirV2_transparent_qrom128_capstone; historical retired Protocol v6 OuterCompact citations below)"
        else " (active 0.6.0 runtime: Pure Protocol v7 F9 00/F9 02/IXV7AG0, 21 shapes 0..20)"
      s!"theorem: none; conditional aggregation results{stage}: {theoremName} over {aggrBridge}. \
        They require checkLinked, the clock bounds, WellFounded Dep, and a \
        supported leaf and shard layout (or an observed TreeClosed witness tree under StaticPolicy \
        on the 19-shape fixed-key route). Relativized R24 PCD theorems \
        (MultiStarkAggrPcd.{if fixedIxvmVk then "fixed_ixvm_aggr" else "handwritten_aggr"}_relativized_pcd_bits_123 / \
        multiHopShrink_relativized_pcd) take an open Relativized R hypothesis in the \
        relativized-ROM model (while Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed \
        covers oracle-gated v6 circuits under OracleGateStructExtract). \
        A root proof alone does not supply an accepted witness tree"
  let typingScope (isCheckEnv : Bool) (ctx : Ix.ClaimContext) (asm : Option Address) : String :=
    match route with
    | .compiledDirect certified => compiledTypingScope certified ctx asm
    | .compiledFrontend _ prog =>
      s!"theorem: none; {prog} is a frontend elaboration circuit and cannot verify typing claims"
    | .compiledAggregated uncertified fixedIxvmVk =>
        compiledAggrScope isCheckEnv false uncertified false fixedIxvmVk false ctx asm
    | .compiledCompressed uncertified zk fixedIxvmVk devKeysOuter =>
        compiledAggrScope isCheckEnv true uncertified zk fixedIxvmVk devKeysOuter ctx asm
    | .compressed _ true _ =>
      "theorem: none (development-only --dev-srs setup with known trapdoor; not production-secure, \
        outside the proved theorem envelope)"
    | .compressed true false _ =>
      "theorem: none; WARNING: unpinned --dev-keys outer shrinker key (outer verifying key is not \
        checked against tools/formal-aiur.keys and is outside the proved theorem envelope)"
    | .aggregate fixedIxvmVk | .compressed false false fixedIxvmVk =>
      if !isCheckEnv then
        "theorem: none; aggregation soundness theorems cover closed CheckEnv roots only, not \
          single-constant check claims"
      else if ctx.axioms.isSome || ctx.literalClass then
        "theorem: none; aggregation soundness considers only closed CheckEnv roots with \
          no user axioms and no literal class"
      else if isCustomUnbound ctx then
        s!"theorem: none; custom role table {ctx.binding} (not the default role table) was accepted \
          under --allow-custom-binding without a verified binding proof"
      else if ctx.bindingAssumed then
        "theorem: none; aggregation soundness covers only CheckEnv roots whose role binding was \
          validated or discharged (bindingAssumed=true is accepted only under \
          --allow-assumed-binding)"
      else if asm.isSome then
        "theorem: none; aggregation soundness covers only closed CheckEnv roots with no \
          undischarged typing assumptions"
      else
        let pcdCitation :=
          if fixedIxvmVk then
            "Ix.Cert.Aggr.MultiStarkAggrPcd.fixed_ixvm_aggr_parametric_pcd_depth_bits_123 \
              over Ix.Cert.Aggr.FixedIxvmKey (--aggr-mode fixed)"
          else
            "Ix.Cert.Aggr.RecursionPcdDepth.ix_aggregation_consumer_sound_pcd_depth"
        let isCompressed := match route with
          | .compressed false false _ => true
          | _ => false
        "theorem: none; root acceptance alone does not supply an accepted witness tree. \
          Ix.Cert.Aggr.aggregated_root_checkEnv_sound proves CheckEnv soundness over an accepted 19-shape \
          aggregation tree under the dependency acyclicity assumption (WellFounded Dep), paired \
          with " ++ pcdCitation ++ " (relativized R24 PCD theorems \
          MultiStarkAggrPcd.fixed_ixvm_aggr_relativized_pcd_bits_123 / \
          handwritten_aggr_relativized_pcd_bits_123 / outerShrink_relativized_pcd take an open \
          Relativized R hypothesis in the relativized-ROM model, while \
          Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
          oracle-gated v6 circuits under OracleGateStructExtract); \
          IxVM.Refinement.Endpoint.circuitComposed covers each leaf IxVM circuit run (not STARK \
          acceptance) paired with a binding \
          proof (Shape 18 Mode 2 equality-reflection roots use distinct validators 14/15 and cannot \
          produce a standard validator 3/4/5 root)" ++
        (if isCompressed then
          "; a compressed/shrunk proof wraps the aggregation root through an outer STARK or legacy \
            pairing layer whose end-to-end byte-level composition with the aggregation proof is \
            stated separately"
        else "")
    | .direct =>
      if ctx.axioms.isSome || asm.isSome || ctx.literalClass then
        "theorem: none" ++ "; IxVM.Refinement.Endpoint.circuitComposed states only check and check-env \
          claims with no user axioms, no typing assumptions and no literal class. \
          IxVM.Refinement.Endpoint.circuitShardedComposed requires a closed, ordered partition \
          and NoBlockAssumedRef (no direct use of an assumed mutual block as a constant)"
      else if bindingDischarged then
        "theorem: none" ++ s!" (underlying circuit-run theorem \
          IxVM.Refinement.Endpoint.circuitComposed does not yet link STARK acceptance); with the \
          binding proof for role table {ctx.binding} verified in this run, it states of IxVM \
          circuit runs accepting the two claims: a BLAKE3 collision, or the table is valid and the \
          claimed constants' environment, each constant as its record declares it, has a model in \
          every set theory. It states no typing by Lean's kernel"
      else
        s!"theorem: none; IxVM.Refinement.Endpoint.circuitComposed applies to circuit runs only with \
          an accepted binding claim for role table {ctx.binding}, which this run did not verify \
          (ix verify --binding-proof)" ++
        (if tableAdmitted then "; the kernel's admission of the table is not such a proof" else "") ++
        ". With one, it states of the two IxVM circuit runs: a BLAKE3 collision, or the table is \
          valid and the claimed constants' environment has a model in every set theory; it states \
          no typing by Lean's kernel"
  match claim with
  | .eval .. => some "theorem: none; --allow-eval-claim gives no normal-form guarantee. \
      IxVM.Refinement.Endpoint.circuitComposed_eval_sound proves definitional equality for \
      handwritten circuit runs with a second binding run"
  | .check ctx _ asm => some (typingScope false ctx asm)
  | .checkEnv ctx _ asm => some (typingScope true ctx asm)
  | .binding _ table =>
    match route with
    | .compiledDirect true =>
      some s!"theorem: none; this run does not replay the linked program and translation checks. Related result: \
        IxCCAiur.IxVM.CompiledDriverBridge.compiled_ixvm_driver_two_run_soundness_withCap_fused_stream_perChip_of_checkLinked \
        (CompiledVerifyBridge + CompiledChain + CertiFRI ~123b classical byte-ROM, per-chip \
        shipped IxVM-C build) pairs this compiled-IxVM binding proof for role table {table} with \
        an accepted check or check-env proof under the same table"
    | .compiledDirect false =>
      some "theorem: none; verified against an UNCERTIFIED compiled IxVM artifact \
        (--allow-uncertified-ixvm)"
    | _ => some "theorem: none; a standalone binding claim does not establish typing"
  | .elab _ =>
    match route with
    | .compiledFrontend true prog =>
      some s!"theorem: none; standalone ix verify does not replay the offline linked program and \
        translation checks (checked offline on the pinned {prog} artifact via CheckFrontendFir \
        and VerifyIxvmTranslateClosure.sh --mode frontend). Related results: \
        Refine.EndToEnd.FrontendLinkGateSound.frontend_link_gate_parse_single_run, \
        frontend_link_gate_elab_stx_single_run, frontend_link_gate_elab_single_run, \
        frontend_link_gate_elab_ixon_lite_single_run, and \
        frontend_link_gate_elab_ixon_lite_bits_124 (per-chip shipped {prog} build, ~124b \
        classical byte-ROM) state (for historical Protocol v6 Fp^3 + BLAKE3 frontend keys, \
        ixvmClaimLength=10; active 0.6.0 runtime uses Pure Protocol v7 Fp^5 + BLAKE2b-512): a hash \
        collision or the pure frontend verifier accepts the committed ElabClaim bytes. They state \
        no kernel typing (pair with a check-env proof for end-to-end source-to-model certification)"
    | .compiledFrontend false prog =>
      some s!"theorem: none; verified against an UNCERTIFIED frontend artifact ({prog}, \
        --allow-uncertified-ixvm / --dev-keys)"
    | _ => some "theorem: none; an elab claim must be verified against a certified frontend circuit"
  | _ => some "theorem: none; no end-to-end theorem for this verification route"

/-- Whether `theoremLine` names a theorem for `claim` on `route`: its line then begins
`theorem: <name>`, and otherwise `theorem: none`. `--require-theorem` decides by this function
of the claim, the route and the verifier, not by searching the printed statement.

Always returns `false` when `verifierMode != .lean` (so both `.rust` and `.internal` are treated
as unproved Rust-only verifiers). Currently returns `false` on every route, including the
handwritten direct route (`.direct`) paired with a binding proof, because the underlying
circuit-run theorem `IxVM.Refinement.Endpoint.circuitComposed` does not yet link STARK acceptance
to IxVM circuit runs. `Tests/Ix/FormalEntryPin.lean` checks that this function and `theoremLine`
agree on every route. -/
@[expose] def theoremApplies (claim : Ix.Claim) (bindingDischarged : Bool) (route : Route)
    (verifierMode : BatchVerifier.Mode := .lean) : Bool :=
  let _ := (claim, bindingDischarged, route)
  if !isLeanVerifier verifierMode then false
  else false

/-- What `claim` states, for the verifier's report: its kind, its subject, the
theorem that covers it (`theoremLine`) and its conditions, as indented lines.
The arguments are `refusal`'s, and `route` how the proof reaches the claim. -/
@[expose] def statement (claim : Ix.Claim) (bindingDischarged : Bool := false)
    (assumptionsDischarged : Bool := false) (tableAdmitted : Bool := false)
    (route : Route := .direct) (unestablished? : Option String := none)
    (verifierMode : BatchVerifier.Mode := .lean) : Except String String := do
  let spec ← Ix.SpecDigest.specDigest
  let default ← Ix.Kernel.Reader.defaultTableAddress
  let typing (ctx : Ix.ClaimContext) (asm : Option Address) : List String :=
    typingConditions spec default ctx asm bindingDischarged assumptionsDischarged tableAdmitted route unestablished?
  -- A typing claim states typing under Ix's kernel rules, not Lean's kernel.
  let ixRules := "under Ix's kernel rules, which include equality reflection (a proved \
    equation is a conversion), not Lean's kernel"
  let parts : String × String × List String := match claim with
    | .eval ctx i o asm =>
      (s!"the input and output constants type-check {ixRules}, and IxVM reports the evaluation \
          result without a normal-form guarantee",
        s!"the constant {i}, evaluating to the constant {o}", typing ctx asm)
    | .check ctx c asm => (s!"a constant type-checks {ixRules}", s!"the constant {c}", typing ctx asm)
    | .checkEnv ctx r asm =>
      (s!"every constant of an environment type-checks {ixRules}",
        s!"the constants of the canonical tree with root {r}", typing ctx asm)
    | .reveal comm info binders =>
      ("fields of a committed constant",
        s!"the constant committed as {comm}: {repr info}, binders {binders}",
        ["none; the claim states no typing"])
    | .contains tree c =>
      ("membership in a merkle tree", s!"the leaf {c} of the tree with root {tree}",
        ["none; the claim states no typing"])
    | .catalog members =>
      ("every member claim holds",
        s!"the member claims of the canonical tree with root {members}",
        ["each member's own, which the claim does not show"])
    | .binding named table =>
      ("a role table binds every role, each bound constant meeting its specification",
        s!"the role table {table}", [specLine spec named])
    | .compile cc =>
      ("a constant compiles to an x86-64 ELF64 object",
        s!"{cc.target} in env {cc.env} (role table {cc.roleTable}, policy {cc.policy}, \
          arity {cc.abiArity}) -> ELF {cc.elfHash}",
        ["none; the claim states no typing"])
    | .elab ec =>
      ("frontend parsing/elaboration binds source text to output",
        s!"kind={repr ec.kind}, source={ec.sourceAddr}, output={ec.outputAddr}, \
          seedPrelude={ec.seedPrelude}, syntax={ec.syntaxAddr}, exports={ec.exportsAddr}",
        ["none; the claim states frontend elaboration, not kernel typing"])
  let (what, subject, conditions) := parts
  let scope := (theoremLine claim bindingDischarged tableAdmitted route verifierMode (some default)).toList
  let head := [s!"kind: {kind claim} ({what})", s!"subject: {subject}"] ++ scope ++ ["conditions:"]
  return "\n".intercalate (head.map ("  " ++ ·) ++ conditions.map ("    " ++ ·))

/-- Resolve canonical role-table bytes for a non-default binding `ctx.binding` from the supplied
environments (`--ixe`, `--binding-env`, catalog pieces) or, failing that, from the content-addressed
store (verifying `Address.blake3 bytes == ctx.binding`). -/
def resolveRoleTableBytes (ctx : Ix.ClaimContext) (envs : List Ixon.Env) : IO (Option ByteArray) := do
  if let some bytes := envs.findSome? fun env =>
      env.roleBinding.bind fun rb => if rb.address == ctx.binding then some rb.bytes else none then
    return some bytes
  try
    let bytes ← StoreIO.toIO (Store.read ctx.binding)
    if Address.blake3 bytes == ctx.binding then
      return some bytes
    return none
  catch _ => return none

/-- Format the outcome of `Ix.Kernel.Admission.admitPinnedRoles` for a non-default concrete role
table `binding` against `default`, emitting the opt-in warning when `customLiteralSupport` is
`true` and rejecting any moved pinned role with a diagnostic naming the role. -/
@[expose] def checkPinnedRolesResult (customLiteralSupport : Bool) (binding default : Address)
    (res : Except Ix.Kernel.Admission.Error Unit) : Except String (List String) :=
  match res with
  | .ok () =>
    if customLiteralSupport then
      .ok [s!"warning: --allow-custom-literal-support: accepting custom literal-support \
        bindings in role table {binding} (not the default role table {default}); string and \
        character literals are checked by type only, not pinned to Lean's standard library"]
    else
      .ok []
  | .error e =>
    if customLiteralSupport then
      .error s!"custom role table {binding} (not the default role \
        table {default}) moves a trust-anchor role ({e})"
    else
      .error s!"custom role table {binding} (not the default role \
        table {default}) moves a pinned literal-support role ({e}); pass \
        --allow-custom-literal-support to accept custom literal-support bindings (matching ixck)"

/-- Continue pinned-role verification after `Ix.Kernel.Admission.admitBinding` has authenticated
and decoded a non-default concrete role table `binding`. Enforces `.trustAnchors` when
`customLiteralSupport` is `true` and `.committed` otherwise. -/
@[expose] def checkPinnedBindingResult (customLiteralSupport : Bool) (binding default : Address)
    (res : Except Ix.Kernel.Admission.BindingError Ix.Kernel.RoleTable) :
    Except String (List String) :=
  match res with
  | .error e =>
    let errMsg := toString (Ix.Kernel.Admission.Error.binding e)
    .error s!"custom role table {binding} (not the default role \
      table {default}) failed role-table decoding ({errMsg})"
  | .ok table =>
    checkPinnedRolesResult customLiteralSupport binding default
      (Ix.Kernel.Admission.admitPinnedRoles
        (if customLiteralSupport then .trustAnchors else .committed) table)

/-- Pure, total check of pinned literal-support and trust-anchor roles
(`Ix.Kernel.Admission.admitPinnedRoles`) on a non-default concrete role table (`IX-7`).
`pol.customBinding` never bypasses this check (`--allow-custom-binding` relaxes only
`ctx.binding == default`). When `pol.customLiteralSupport` is `false`, requires role-table bytes
and `.committed` pinning (failing closed if bytes are unavailable or any pinned role moved); when
`pol.customLiteralSupport` is `true`, still requires role-table bytes (failing closed when
`bytes? = none` so `True` and `True.intro` cannot be skipped) and enforces `.trustAnchors`,
returning the opt-in warning to emit on stderr. -/
@[expose] def checkPinnedLiteralRolesPure (pol : Policy) (default : Address)
    (ctx : Ix.ClaimContext) (bytes? : Option ByteArray) : Except String (List String) :=
  if ctx.literalClass || ctx.binding == default then
    .ok []
  else
    match bytes? with
    | none =>
      if pol.customLiteralSupport then
        .error s!"custom role table {ctx.binding} (not the default role \
          table {default}) requires role-table bytes to verify trust-anchor roles \
          (True/True.intro) even with --allow-custom-literal-support; supply \
          --binding-env FILE.ixe (or --ixe FILE.ixe)"
      else
        .error s!"custom role table {ctx.binding} (not the default role \
          table {default}) requires role-table bytes to verify pinned literal-support roles; \
          supply --binding-env FILE.ixe (or --ixe FILE.ixe)"
    | some bytes =>
      checkPinnedBindingResult pol.customLiteralSupport ctx.binding default
        (Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨ctx.binding, bytes⟩)

/-- Check pinned literal-support roles (`checkPinnedLiteralRolesPure`) on a non-default concrete
role table (`IX-7`), resolving the role-table bytes from `envs` or the content-addressed store.
`pol.customBinding` never bypasses this check, and missing role-table bytes fail closed even when
`pol.customLiteralSupport` is `true` so `True` and `True.intro` remain pinned. -/
def checkPinnedLiteralRoles (pol : Policy) (default : Address) (ctx : Ix.ClaimContext)
    (envs : List Ixon.Env) : IO Unit := do
  if ctx.literalClass || ctx.binding == default then return ()
  let bytes? ← resolveRoleTableBytes ctx envs
  match checkPinnedLiteralRolesPure pol default ctx bytes? with
  | .ok warnings =>
    for w in warnings do IO.eprintln w
  | .error msg =>
    throw <| IO.userError s!"refused: {msg}"

/-- Pure inputs to `admitPure` gathered from the parsed CLI flags, environment lookup, and active
verifier mode. -/
structure AdmitCtx where
  policy : Policy := {}
  claim : Ix.Claim
  bindingProof : Option Address := none
  assumptionsDischarged : Bool := false
  /-- Diagnostic only (from `TableAdmission.standing`); does not relax `--allow-custom-binding`. -/
  tableAdmitted : Bool := false
  /-- Diagnostic explanation when kernel table admission is not established. -/
  unestablished? : Option String := none
  /-- Resolved role-table bytes for a non-default concrete binding, when available. -/
  roleTableBytes? : Option ByteArray := none
  route : Route := .direct
  verifierMode : BatchVerifier.Mode := .lean
  requireTheorem : Bool := false
  deriving Inhabited

/-- Result of an accepted pure claim-admission check (`admitPure`). -/
structure Admitted where
  statement : String
  bindingDischarged : Bool
  theoremApplies : Bool
  warnings : List String := []
  deriving BEq, Repr, Inhabited

/-- Whether a verified binding proof for `bindingProof` discharges `claim`'s role binding
(never a literal class). -/
@[expose] def isBindingDischarged (claim : Ix.Claim) (bindingProof : Option Address) : Bool :=
  match Ix.Claim.context? claim, bindingProof with
  | some ctx, some table => !ctx.literalClass && ctx.binding == table
  | _, _ => false

/-- Pure, total claim-admission decision (zero `IO`, zero `partial`, zero `unsafe`).
Evaluates `refusal`, enforces `checkPinnedLiteralRolesPure` for every non-default concrete role
table (never bypassed by `--allow-custom-binding`, and failing closed when `roleTableBytes? = none`
even under `--allow-custom-literal-support`), renders `statement` under `ctx.verifierMode`, and
enforces `ctx.requireTheorem`. Policy rejections carry the `"refused: "` prefix. -/
@[expose] def admitPure (ctx : AdmitCtx) : Except String Admitted := do
  let bindingDischarged := isBindingDischarged ctx.claim ctx.bindingProof
  if let some why ← refusal ctx.policy ctx.claim bindingDischarged
      ctx.assumptionsDischarged ctx.tableAdmitted then
    let detail := match ctx.unestablished? with
      | some reason => s!" (the kernel's admission of the table is not established: {reason})"
      | none => ""
    throw s!"refused: {why}{detail}"
  let default ← Ix.Kernel.Reader.defaultTableAddress
  let warnings ← match Ix.Claim.context? ctx.claim with
    | some cctx =>
      match checkPinnedLiteralRolesPure ctx.policy default cctx ctx.roleTableBytes? with
      | .ok ws => pure ws
      | .error msg => throw s!"refused: {msg}"
    | none => pure []
  let stmt ← statement ctx.claim bindingDischarged ctx.assumptionsDischarged ctx.tableAdmitted
    ctx.route ctx.unestablished? ctx.verifierMode
  let covered := theoremApplies ctx.claim bindingDischarged ctx.route ctx.verifierMode
  if ctx.requireTheorem && !covered then
    throw "refused: --require-theorem requires a proved soundness theorem covering this verification route"
  return {
    statement := stmt
    bindingDischarged
    theoremApplies := covered
    warnings
  }

/-- Assemble the pure `AdmitCtx` for `claim` from CLI flags, role-table standing,
and the active batch verifier mode without running `admitPure` yet. Callers that
pass the resulting context into a pure verdict (such as `PartitionVerdict`) share
the exact same `AdmitCtx` passed to `admitPure`. -/
def buildAdmitCtx (p : Cli.Parsed) (claim : Ix.Claim) (bindingProof : Option Address := none)
    (assumptionsDischarged : Bool := false) (envs : IO (List Ixon.Env) := pure [])
    (route : Route := .direct) (vcfg : BatchVerifier.Config := {}) : IO AdmitCtx := do
  let pol ← IO.ofExcept (ofParsedChecked p)
  let default ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let mut tableAdmitted := false
  let mut unestablished : Option String := none
  let mut roleTableBytes? : Option ByteArray := none
  if let some ctx := Ix.Claim.context? claim then
    if !ctx.literalClass && ctx.binding != default then
      let es ← TableAdmission.withSupplied p envs
      unless pol.customBinding do
        match ← TableAdmission.standing ctx (pure es) vcfg.hooks.tableChecker? with
        | .default => pure ()
        | .admitted recorded =>
          tableAdmitted := true
          IO.eprintln s!"role table {ctx.binding}: admitted by the kernel\
            {if recorded then " (recorded by an earlier run)" else ""}"
        | .unestablished why => unestablished := some why
      roleTableBytes? ← resolveRoleTableBytes ctx es
  return {
    policy := pol
    claim
    bindingProof
    assumptionsDischarged
    tableAdmitted
    unestablished? := unestablished
    roleTableBytes?
    route
    verifierMode := vcfg.mode
    requireTheorem := p.hasFlag "require-theorem"
  }

/-- Refuse `claim` (an error) unless the command line's policy admits it, and
return what it states (`statement`), to print once its proof verifies. A claim
under a role table other than the default one requires either a verified
`binding` proof for that table (`bindingProof`) or `--allow-custom-binding`; in
every case, pinned literal-support roles are checked against the default role
table (`checkPinnedLiteralRolesPure`, `IX-7`), with `--allow-custom-literal-support`
relaxing only the literal-support roles while still requiring role-table bytes and
keeping `True`/`True.intro` pinned. Delegates the admission decision directly to
`admitPure`. -/
def admit (p : Cli.Parsed) (claim : Ix.Claim) (bindingProof : Option Address := none)
    (assumptionsDischarged : Bool := false) (envs : IO (List Ixon.Env) := pure [])
    (route : Route := .direct) (vcfg : BatchVerifier.Config := {}) : IO String := do
  let ctx ← buildAdmitCtx p claim bindingProof assumptionsDischarged envs route vcfg
  let adm ← IO.ofExcept (admitPure ctx)
  for w in adm.warnings do
    IO.eprintln w
  return adm.statement

/-! ## Dynamic Circuit Linking (`EvalAssumedClaim` / `LinkedClaim` / `DynamicLinkStatement`) Policy -/

/-- Always refuse a Tier-2 `EvalAssumedClaim` (validators `10`/`11`): undischarged
`evalAssumptions` must be discharged before verification. -/
def refusalEvalAssumedClaim (claim : Ix.DynamicLink.EvalAssumedClaim) : String :=
  s!"the claim retains undischarged eval assumptions {claim.evalAssumptions} \
    (validator {claim.validator}); discharge all eval assumptions before verification"

/-- Always refuse an intermediate Mode-2 partial eval-assumed claim (validators `16`/`17`, F46):
undischarged `evalAssumptions` must be discharged before verification, and validators `16`/`17`
cannot be accepted as terminal claims or promoted into Mode-3a `LinkedClaim` (`12`/`13`). -/
def refusalEvalMode2PartialClaim (claim : Ix.DynamicLink.EvalAssumedClaim) : String :=
  s!"the claim is a partial Shape 18 Mode 2 equality-reflection claim retaining undischarged \
    eval assumptions {claim.evalAssumptions} (validator {claim.mode2PartialValidator}); \
    discharge all eval assumptions before verification"

/-- Why `pol` refuses a Shape 18 Mode 2 `EvalDischargedClaim` (validators `14`/`15`), if it does.
Mode 2 roots use equality reflection (rewriting along proved `@Eq` equations) and carry distinct
validators `14`/`15` so they can never alias direct `InScopeTyping` claims (`3`/`4`). They are
refused by default unless `--allow-eval-claim` is passed AND the underlying `(ctx, assumptions)`
passes standard `ClaimPolicy` checks. -/
def refusalEvalDischargedClaim (pol : Policy) (claim : Ix.DynamicLink.EvalDischargedClaim)
    (bindingDischarged : Bool := false) (assumptionsDischarged : Bool := false)
    (tableAdmitted : Bool := false) : Except String (Option String) := do
  let spec ← Ix.SpecDigest.specDigest
  if claim.ctx.spec != spec then
    return some s!"the claim names the specification set {claim.ctx.spec}, not this build's {spec}; \
      this build and the artifact the proof was made with disagree"
  if !pol.eval then
    return some s!"the claim is a Shape 18 Mode 2 equality-reflection root (validator {claim.validator}), \
      which no theorem covers (distinct from direct typing validators 3/4); pass --allow-eval-claim to accept it"
  let stdClaim : Ix.Claim := match claim.kind with
    | .check const => .check claim.ctx const claim.assumptions
    | .checkEnv root => .checkEnv claim.ctx root claim.assumptions
  refusal pol stdClaim bindingDischarged assumptionsDischarged tableAdmitted

/-- Pure-Lean, zero-FFI Protocol `v7` Multi-STARK external verifying-key validator
(`Ix.Cert.MultiStark.StarkKey.validateExternalDynamicVkV7`, replacing retired `v6`). Enforces
layout 8 (`Fp^5`), `CDHZ25` floor, canonical `vkDigest64`, topological DAG, derived
`max_constraint_degree`, blowup budget, `quotientFits`, `lookup_prefix_len`, `Stage2` isolation,
preprocessed trailer, `!systemHasForbiddenMemseg`, `!systemHasUnsegmentedRom`, and
`!systemHasDynamicVkUnsafeWeight`, returning the 64-byte `B2M16` content `Address`. -/
def validateExternalVkBytesPure (bytes : ByteArray) : Except String Address := do
  let digest ← Ix.Cert.MultiStark.StarkKey.validateExternalDynamicVkV7 bytes
  if digest.size != 64 then
    throw s!"vk: unexpected B2M16 digest length {digest.size} (expected 64)"
  pure ⟨digest⟩

/-- The Rust key decoder's validation of Pure Protocol `v7` (layout 8, `Fp^5`) external
verifying-key bytes, returning the 64-byte `B2M16` content digest of `bytes`. -/
@[extern "rs_stark_key_validate_v7"]
opaque validateExternalVkBytesRust (bytes : @& ByteArray) : IO ByteArray

/-- Validate raw Pure Protocol `v7` Multi-STARK external verifying key bytes before admitting a
dynamic-link or Mode-3a linked-circuit claim: the pure-Lean validator
(`validateExternalVkBytesPure`) and the Rust key validator (`validateExternalVkBytesRust`) must
both accept the bytes and agree on their 64-byte `B2M16` digest. -/
def validateExternalVkBytes (bytes : ByteArray) : IO Address := do
  let addr ← IO.ofExcept (validateExternalVkBytesPure bytes)
  let digest ← validateExternalVkBytesRust bytes
  unless digest == addr.hash do
    throw (IO.userError s!"vk: the Lean and Rust key validators disagree on the B2M16 digest \
      ({addr} vs {Address.mk digest})")
  pure addr

/-- Check that every allowlisted Tier-1 `DynamicLinkStatement` entry whose `vkDigest` matches
`vkAddr` has a total public I/O arity `2 + nin + nout` present in the decoded external Pure `v7`
key's CALL lookups for that entry. Every matching literal CALL must have this width. -/
def checkExternalVkDynamicArities (vkBytes : ByteArray) (vkAddr : Address)
    (allowed : Array AllowedDynamicCircuit) : Except String Unit := do
  let matching := allowed.filter (·.vkDigest == vkAddr)
  if matching.isEmpty then return ()
  let sys ← Ix.Cert.MultiStark.StarkKey.decodeRawV7 vkBytes (allowZk := false)
  for entry in matching do
    let expectedWidth := 2 + entry.numInputs.toNat + entry.numOutputs.toNat
    if entry.entryIdx >= Ix.Cert.MultiStark.StarkKey.GOLDILOCKS_P then
      throw s!"external VK {vkAddr}: entry {entry.entryIdx} is not a canonical field element"
    let mut found := false
    for c in sys.circuits do
      for lk in c.lookups do
        let some channel := lk.args[0]? | continue
        let some idx := lk.args[1]? | continue
        unless c.nodes[channel]? == some (.const 1) &&
            c.nodes[idx]? == some (.const entry.entryIdx) do continue
        unless lk.args.size == expectedWidth do
          throw s!"external VK {vkAddr}: entry {entry.entryIdx} requires CALL width {expectedWidth}, \
            found {lk.args.size}"
        found := true
    unless found do
      throw s!"external VK {vkAddr}: no literal CALL lookup for entry {entry.entryIdx}"

/-- Validate raw Pure Protocol `v7` Multi-STARK external verifying key bytes according to the active
verification mode: when `pureOnly = true` (the `--aggr-vk` zero-FFI pure-Lean path), runs ONLY
`validateExternalVkBytesPure` with zero Rust FFI; otherwise runs `validateExternalVkBytes`
(Lean + Rust cross-check). -/
def validateExternalVkBytesForMode (bytes : ByteArray) (pureOnly : Bool) : IO Address :=
  if pureOnly then IO.ofExcept (validateExternalVkBytesPure bytes)
  else validateExternalVkBytes bytes

/-- Why `pol` refuses a validator `12`/`13` `LinkedClaim` (`linkedCircuits ≠ none`), if it does.
Refused by default (`pol.allowedLinkedCircuits.isEmpty`) — even when `--allow-dynamic-circuit` is
set for Tier-1 `DynamicLinkStatement`s — unless:
1. `claim.evalAssumptions = none` (all eval assumptions discharged),
2. `entries = some es` supplies the exact canonical `LinkedCircuitEntry` preimages whose
   sorted canonical Merkle root equals `claim.linkedCircuits`,
3. every entry `e ∈ es` binds `(e.spec, e.binding) == (claim.ctx.spec, claim.ctx.binding)`,
   uses `e.codec = .ixonAddrPair`, AND matches a Mode-3a `--allow-linked-circuit` entry pinning
   the full `(vkDigest, entryIdx, codec = ixonAddrPair, targetConst, certConst, evalType)` tuple,
4. when `validatedVkDigests = some vks` (always enforced by `ix verify --dynamic-claim`),
   `e.vkDigest ∈ vks` proves the raw external VK bytes passed `validateExternalVkBytes` on the host,
   and
5. the underlying `(claim.ctx, claim.assumptions)` passes standard `ClaimPolicy` checks. -/
def refusalLinkedClaim (pol : Policy) (claim : Ix.DynamicLink.LinkedClaim)
    (entries : Option (Array Ix.DynamicLink.LinkedCircuitEntry) := none)
    (bindingDischarged : Bool := false) (assumptionsDischarged : Bool := false)
    (tableAdmitted : Bool := false)
    (validatedVkDigests : Option (Array Address) := none) : Except String (Option String) := do
  let spec ← Ix.SpecDigest.specDigest
  if claim.ctx.spec != spec then
    return some s!"the claim names the specification set {claim.ctx.spec}, not this build's {spec}; \
      this build and the artifact the proof was made with disagree"
  if let some evRoot := claim.evalAssumptions then
    return some s!"the linked claim retains undischarged eval assumptions {evRoot} \
      (validator {claim.validator}); discharge all eval assumptions before verification"
  if pol.allowedLinkedCircuits.isEmpty then
    return some s!"the claim depends on dynamically linked external circuits \
      (linkedCircuits root {claim.linkedCircuits}, validator {claim.validator}); \
      pass --allow-linked-circuit <vk>:<entry>:<target>:<cert>:<eval-type> to explicitly allowlist every linked circuit"
  let some es := entries
    | return some s!"the claim depends on dynamically linked external circuits \
        (linkedCircuits root {claim.linkedCircuits}, validator {claim.validator}), \
        but no LinkedCircuitEntry preimages were supplied to audit against the allowlist"
  let some canonTree := Ix.AssumptionTree.canonical (es.map (·.address))
    | return some s!"the linked claim {claim.linkedCircuits} has an empty linked-circuit entry list"
  if canonTree.root != claim.linkedCircuits then
    return some s!"supplied LinkedCircuitEntry preimages hash to canonical root {canonTree.root}, \
      not the claim's committed linkedCircuits root {claim.linkedCircuits}"
  for entry in es do
    if entry.spec != claim.ctx.spec || entry.binding != claim.ctx.binding then
      return some s!"linked circuit ({entry.vkDigest}:{entry.entryIdx}, cert {entry.certConst}) \
        binds (spec={entry.spec}, binding={entry.binding}), which differs from the claim's \
        (spec={claim.ctx.spec}, binding={claim.ctx.binding})"
    if entry.codec != .ixonAddrPair then
      return some s!"linked circuit ({entry.vkDigest}:{entry.entryIdx}, cert {entry.certConst}) \
        uses codec {repr entry.codec}, but Mode 3a requires ixonAddrPair (1)"
    unless pol.allowsLinkedEntry entry do
      return some s!"linked circuit ({entry.vkDigest}:{entry.entryIdx}, target {entry.targetConst}, \
        cert {entry.certConst}, evalType {entry.evalType}) is not allowlisted; \
        audit the external verifying key out-of-band before passing \
        --allow-linked-circuit <vk>:<entry>:<target>:<cert>:<eval-type>"
    if let some vks := validatedVkDigests then
      unless vks.contains entry.vkDigest do
        return some s!"linked circuit ({entry.vkDigest}:{entry.entryIdx}) has no host-validated \
          Pure Protocol v7 verifying key; supply its raw .vk bytes via --dynamic-vk <path-or-addr> \
          so the host validates structure and security floor before admission"
  let stdClaim : Ix.Claim := match claim.kind with
    | .check const => .check claim.ctx const claim.assumptions
    | .checkEnv root => .checkEnv claim.ctx root claim.assumptions
  refusal pol stdClaim bindingDischarged assumptionsDischarged tableAdmitted

/-- Why `pol` refuses a standalone Tier 1 `DynamicLinkStatement` (`0xE8 0x0D`), if it does.
Refused by default unless exact `(stmt.circuit.vkDigest, stmt.circuit.entryIdx, stmt.pubInputs.size, stmt.pubOutputs.size)`
is allowlisted via `--allow-dynamic-circuit`, when `validatedVkDigests = some vks` the VK digest
was backed by host-validated bytes (`validateExternalVkBytes`), and when bridged:
- `bridge.spec` equals this build's spec,
- `bridge.binding` is the default role table, discharged by a verified binding proof
  (`bindingDischarged`), or accepted via `--allow-custom-binding` (kernel `tableAdmitted`
  alone does NOT relax `--allow-custom-binding`), and
- codec-specific public I/O arities hold (`ixonAddrPair`: `8 + 8`, `ixonAddrSingle`: `8 + 0`;
  `rawWords` carries no fixed codec arity and is pinned solely by `<vk>:<entry>:<nin>:<nout>`
  and `checkExternalVkDynamicArities`; `.custom` codec tags are refused fail-closed because
  `--allow-dynamic-circuit` does not pin a custom codec contract). -/
@[expose] def refusalDynamicLinkStatement (pol : Policy) (stmt : Ix.DynamicLink.DynamicLinkStatement)
    (tableAdmitted : Bool := false)
    (validatedVkDigests : Option (Array Address) := none)
    (bindingDischarged : Bool := false) :
    Except String (Option String) := do
  let _ := tableAdmitted
  if let some b := stmt.bridge? then
    let spec ← Ix.SpecDigest.specDigest
    if b.spec != spec then
      return some s!"the dynamic-link bridge names specification set {b.spec}, not this build's {spec}"
    let default ← Ix.Kernel.Reader.defaultTableAddress
    if !pol.customBinding && !bindingDischarged && b.binding != default then
      return some s!"the dynamic-link bridge is relative to role binding {b.binding}, \
        not the default role table {default}; verify a binding proof for it or pass \
        --allow-custom-binding to accept it"
    match b.codec with
    | .ixonAddrPair =>
      if stmt.pubInputs.size != 8 || stmt.pubOutputs.size != 8 then
        return some s!"the dynamic-link bridge uses codec ixonAddrPair (1), which requires \
          8 pubInputs and 8 pubOutputs (got {stmt.pubInputs.size} and {stmt.pubOutputs.size})"
    | .ixonAddrSingle =>
      if stmt.pubInputs.size != 8 || stmt.pubOutputs.size != 0 then
        return some s!"the dynamic-link bridge uses codec ixonAddrSingle (2), which requires \
          8 pubInputs and 0 pubOutputs (got {stmt.pubInputs.size} and {stmt.pubOutputs.size})"
    | .rawWords =>
      -- Raw Goldilocks words carry no codec-fixed arity; the `(nin, nout)` split is pinned below
      -- by `pol.allowsDynamicCircuit` (`--allow-dynamic-circuit <vk>:<entry>:<nin>:<nout>`) and
      -- matched to the external VK's literal `CALL` lookups by `checkExternalVkDynamicArities`.
      pure ()
    | .custom id _ =>
      return some s!"the dynamic-link bridge uses unrecognized custom codec tag {id}; \
        only rawWords (0), ixonAddrPair (1), and ixonAddrSingle (2) are accepted because \
        --allow-dynamic-circuit pins only <vk>:<entry>:<nin>:<nout> without a custom codec contract"
  unless pol.allowsDynamicCircuit stmt.circuit.vkDigest stmt.circuit.entryIdx
      stmt.pubInputs.size stmt.pubOutputs.size do
    return some s!"the dynamic-link statement uses external circuit \
      ({stmt.circuit.vkDigest}:{stmt.circuit.entryIdx} with {stmt.pubInputs.size} inputs, \
      {stmt.pubOutputs.size} outputs) which is not allowlisted; \
      audit the external verifying key out-of-band before passing \
      --allow-dynamic-circuit <vk>:<entry>:<nin>:<nout>"
  if let some vks := validatedVkDigests then
    unless vks.contains stmt.circuit.vkDigest do
      return some s!"the dynamic-link statement uses external circuit \
        ({stmt.circuit.vkDigest}:{stmt.circuit.entryIdx}) without a host-validated Pure Protocol v7 \
        verifying key; supply its raw .vk bytes via --dynamic-vk <path-or-addr> so the host \
        validates structure and security floor before admission"
  return none

/-- Uniform policy check over raw claim bytes covering standard `Ix.Claim` (validators `0, 3, 4, 5`),
`EvalDischargedClaim` (validators `14`/`15`), `LinkedClaim` (validators `12`/`13`),
`EvalAssumedClaim` (validators `10`/`11`), Mode-2 partial `EvalAssumedClaim` (validators `16`/`17`),
and Tier 1 `DynamicLinkStatement` (`0xE8 0x0D`).
Refuses validator `14`/`15` Mode-2 equality-reflection roots unless `--allow-eval-claim` is set,
unconditionally refuses intermediate validators `10`/`11`/`16`/`17` (open `evalAssumptions`),
and refuses any non-empty `linkedCircuits` / validator `12`/`13` claim by default unless explicitly
allowlisted via `--allow-linked-circuit`. -/
def refusalDynamicBytes (pol : Policy) (bytes : ByteArray)
    (linkedEntries : Option (Array Ix.DynamicLink.LinkedCircuitEntry) := none)
    (bindingDischarged : Bool := false) (assumptionsDischarged : Bool := false)
    (tableAdmitted : Bool := false)
    (validatedVkDigests : Option (Array Address) := none) : Except String (Option String) := do
  match Ix.Claim.de bytes with
  | .ok c => refusal pol c bindingDischarged assumptionsDischarged tableAdmitted
  | .error claimErr =>
    match Ix.DynamicLink.deEvalDischargedClaim bytes with
    | .ok dc =>
      refusalEvalDischargedClaim pol dc bindingDischarged assumptionsDischarged tableAdmitted
    | .error _ =>
      match Ix.DynamicLink.deLinkedClaim bytes with
      | .ok lc =>
        refusalLinkedClaim pol lc linkedEntries bindingDischarged assumptionsDischarged
          tableAdmitted validatedVkDigests
      | .error _ =>
        match Ix.DynamicLink.deEvalAssumedClaim bytes with
        | .ok ec => pure (some (refusalEvalAssumedClaim ec))
        | .error _ =>
          match Ix.DynamicLink.deEvalMode2PartialClaim bytes with
          | .ok ec => pure (some (refusalEvalMode2PartialClaim ec))
          | .error _ =>
            match Ix.DynamicLink.deDynamicLink bytes with
            | .ok dl =>
              refusalDynamicLinkStatement pol dl tableAdmitted validatedVkDigests bindingDischarged
            | .error _ => throw claimErr

/-- Render the human-readable statement (including honest `theorem:` attribution) for raw
dynamic-claim bytes covering standard `Ix.Claim`, Shape-18 Mode 2 `EvalDischargedClaim`
(validators `14`/`15`), Shape-18 Mode 3a `LinkedClaim` (validators `12`/`13`), and Tier-1
Shape-17 `DynamicLinkStatement` (`0xE8 0x0D`). -/
def statementDynamicBytes (bytes : ByteArray)
    (bindingDischarged : Bool := false) (assumptionsDischarged : Bool := false)
    (tableAdmitted : Bool := false) (route : Route := .aggregate)
    (verifierMode : BatchVerifier.Mode := .lean) : Except String String := do
  let spec ← Ix.SpecDigest.specDigest
  let default ← Ix.Kernel.Reader.defaultTableAddress
  let ixRules := "under Ix's kernel rules, which include equality reflection (a proved \
    equation is a conversion), not Lean's kernel"
  let routeUncertified := match route with
    | .compiledDirect false => true
    | .compiledAggregated true _ => true
    | .compiledCompressed true _ _ _ => true
    | .compiledCompressed _ _ _ true => true
    | .compressed true _ _ => true
    | .compressed _ true _ => true
    | _ => false
  match Ix.Claim.de bytes with
  | .ok c => statement c bindingDischarged assumptionsDischarged tableAdmitted route none verifierMode
  | .error _ =>
    match Ix.DynamicLink.deEvalDischargedClaim bytes with
    | .ok dc =>
      let (kindName, what, subject) := match dc.kind with
        | .check const => ("check", s!"a constant type-checks {ixRules}", s!"the constant {const}")
        | .checkEnv root =>
          ("check-env", s!"every constant of an environment type-checks {ixRules}",
            s!"the constants of the canonical tree with root {root}")
      let conds :=
        typingConditions spec default dc.ctx dc.assumptions bindingDischarged
          assumptionsDischarged tableAdmitted route ++
        [s!"eval discharge: Shape 18 Mode 2 equality reflection (validator {dc.validator}; \
          accepted under --allow-eval-claim)"]
      let thm :=
        if !isLeanVerifier verifierMode then nonLeanVerifierTheoremLine
        else s!"theorem: none; Shape 18 Mode 2 equality-reflection roots (validator {dc.validator}) \
          rewrite along proved @Eq equations and are covered by no soundness theorem (distinct \
          from direct typing validators 3/4); accepted only under --allow-eval-claim"
      let head := [s!"kind: {kindName} ({what})", s!"subject: {subject}", thm, "conditions:"]
      return "\n".intercalate (head.map ("  " ++ ·) ++ conds.map ("    " ++ ·))
    | .error _ =>
      match Ix.DynamicLink.deLinkedClaim bytes with
      | .ok lc =>
        let (kindName, what, subject) := match lc.kind with
          | .check const => ("check", s!"a constant type-checks {ixRules}", s!"the constant {const}")
          | .checkEnv root =>
            ("check-env", s!"every constant of an environment type-checks {ixRules}",
              s!"the constants of the canonical tree with root {root}")
        let conds :=
          typingConditions spec default lc.ctx lc.assumptions bindingDischarged
            assumptionsDischarged tableAdmitted route ++
          [s!"linked circuits: {lc.linkedCircuits} (validator {lc.validator}; explicitly allowlisted)"]
        let isCheckEnv := match lc.kind with
          | .checkEnv _ => true
          | .check _ => false
        let thm :=
          if !isLeanVerifier verifierMode then
            nonLeanVerifierTheoremLine
          else if routeUncertified then
            "theorem: none; verification ran with an uncertified or unpinned compiled IxVM \
              artifact or --dev-keys outer keys (not production-secure)"
          else if lc.evalAssumptions.isSome then
            s!"theorem: none; Shape 18 Mode 3a linked claim (validator {lc.validator}) retains \
              undischarged eval assumptions"
          else if !isCheckEnv then
            s!"theorem: none; Mode-3a theorem attribution covers closed linked CheckEnv roots \
              only, not single-constant linked check claims (validator {lc.validator})"
          else if lc.ctx.axioms.isSome || lc.ctx.literalClass || lc.ctx.bindingAssumed ||
              lc.assumptions.isSome then
            "theorem: none; Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound \
              (and Refine.EndToEnd.CompiledIxVMAggrE2E / Refine.EndToEnd.CompiledIxVMDlcOuterE2E) cover only \
              closed Mode-3a linked check-env roots with no user axioms, no literal class, no open \
              assumed binding, and no undischarged typing assumptions"
          else
            s!"theorem: none; the CLI does not reconstruct the witness tree or prove the external \
              specification. Compiled leaves also require checkLinked and clock checks. Ix.Cert.Aggr.aggregated_root_linked_checkEnv_sound \
              (and Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip \
              / compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_withCap_fused_stream_fromExport_perChip / \
              Refine.EndToEnd.CompiledIxVMOuterE2E / Refine.EndToEnd.CompiledIxVMOuterExtract for compiled IxVM / outer STARK) proves Shape-18 \
              Mode-3a linked-circuit soundness (validator {lc.validator}, linkedCircuits \
              {lc.linkedCircuits}) under WellFounded Dep, relativized R24 PCD (taking an open \
              Relativized R hypothesis in the relativized-ROM model; \
              Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
              oracle-gated v6 circuits under OracleGateStructExtract), and out-of-band \
              TraceRelation/EvalSound premises for each allowlisted --allow-linked-circuit \
              external VK validated via --dynamic-vk (distinct from unlinked validator 3/4/5 \
              aggregated_root_checkEnv_sound)"
        let head := [s!"kind: {kindName} ({what})", s!"subject: {subject}", thm, "conditions:"]
        return "\n".intercalate (head.map ("  " ++ ·) ++ conds.map ("    " ++ ·))
      | .error _ =>
        match Ix.DynamicLink.deDynamicLink bytes with
        | .ok dl =>
          let bridgeDesc := match dl.bridge? with
            | none => "none"
            | some b => s!"spec={b.spec}, binding={b.binding}, target={b.targetConst}, codec={repr b.codec}, cert={b.certConst}"
          let thm :=
            if !isLeanVerifier verifierMode then
              nonLeanVerifierTheoremLine
            else if routeUncertified then
              "theorem: none; verification ran with an uncertified or unpinned compiled IxVM \
                artifact or --dev-keys outer keys (not production-secure)"
            else
              "theorem: none; the CLI does not reconstruct the witness tree or prove the external \
              specification. Compiled leaves also require checkLinked and clock checks. Ix.Cert.Aggr.aggregated_root_dynamicLink_sound \
                (and Refine.EndToEnd.CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip \
                / compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_withCap_fused_stream_fromExport_perChip / \
                Refine.EndToEnd.CompiledIxVMOuterE2E / Refine.EndToEnd.CompiledIxVMOuterExtract for compiled IxVM / outer STARK) proves Shape-17 \
                DynamicLink aggregation soundness (EvalSound -> R x y / PropSound -> P x) under \
                WellFounded Dep, relativized R24 PCD (taking an open Relativized R hypothesis \
                in the relativized-ROM model; \
                Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed covers \
                oracle-gated v6 circuits under OracleGateStructExtract), and out-of-band TraceRelation + \
                EvalSound/PropSound specification for the allowlisted --allow-dynamic-circuit \
                external VK validated via --dynamic-vk"
          return s!"  kind: dynamic-link (external Multi-STARK circuit execution)\n  \
            subject: {dl.circuit.vkDigest}:{dl.circuit.entryIdx} ({dl.pubInputs.size} inputs, {dl.pubOutputs.size} outputs)\n  \
            {thm}\n  \
            conditions:\n    bridge: {bridgeDesc}\n    allowlist: explicitly allowlisted\n    \
            the operator specifies the input/output split and external circuit semantics"
        | .error err => throw s!"unrecognized dynamic claim bytes: {err}"

/-- CLI-facing admission over raw claim bytes covering standard `Ix.Claim`, Mode-2
`EvalDischargedClaim` (validators `14`/`15`), Mode-3a `LinkedClaim` (validators `12`/`13`),
`EvalAssumedClaim` (validators `10`/`11`), and Tier-1 `DynamicLinkStatement` (`0xE8 0x0D`).
Enforces `ofParsedChecked`, diagnostic kernel `TableAdmission.standing` for custom role tables,
`refusalDynamicBytes`, and `checkPinnedLiteralRoles` for every non-default concrete role table,
returning a human-readable statement (with the active `BatchVerifier.Mode` propagated cleanly into
`statementDynamicBytes` so no duplicate `theorem:` line is emitted) or throwing
`IO.userError "refused: ..."` on refusal. -/
def admitDynamicBytes (p : Cli.Parsed) (bytes : ByteArray)
    (linkedEntries : Option (Array Ix.DynamicLink.LinkedCircuitEntry) := none)
    (bindingDischarged : Bool := false) (assumptionsDischarged : Bool := false)
    (envs : IO (List Ixon.Env) := pure [])
    (validatedVkDigests : Option (Array Address) := none)
    (route : Route := .aggregate) (vcfg : BatchVerifier.Config := {}) : IO String := do
  let pol ← IO.ofExcept (ofParsedChecked p)
  let default ← IO.ofExcept Ix.Kernel.Reader.defaultTableAddress
  let ctx? : Option Ix.ClaimContext :=
    match Ix.Claim.de bytes with
    | .ok c => Ix.Claim.context? c
    | .error _ =>
      match Ix.DynamicLink.deEvalDischargedClaim bytes with
      | .ok dc => some dc.ctx
      | .error _ =>
        match Ix.DynamicLink.deLinkedClaim bytes with
        | .ok lc => some lc.ctx
        | .error _ =>
          match Ix.DynamicLink.deDynamicLink bytes with
          | .ok dl => dl.bridge?.map fun b =>
              { spec := b.spec, binding := b.binding, axioms := none, bindingAssumed := false }
          | .error _ => none
  let mut tableAdmitted := false
  let mut unestablished : Option String := none
  let mut suppliedEnvs? : Option (List Ixon.Env) := none
  if let some ctx := ctx? then
    if !ctx.literalClass && ctx.binding != default then
      let es ← TableAdmission.withSupplied p envs
      suppliedEnvs? := some es
      unless pol.customBinding do
        match ← TableAdmission.standing ctx (pure es)
            vcfg.hooks.tableChecker? with
        | .default => pure ()
        | .admitted recorded =>
          tableAdmitted := true
          IO.eprintln s!"role table {ctx.binding}: admitted by the kernel\
            {if recorded then " (recorded by an earlier run)" else ""}"
        | .unestablished why => unestablished := some why
  if let some why ← IO.ofExcept
      (refusalDynamicBytes pol bytes linkedEntries bindingDischarged assumptionsDischarged
        tableAdmitted validatedVkDigests) then
    let detail := match unestablished with
      | some reason => s!" (the kernel's admission of the table is not established: {reason})"
      | none => ""
    throw (IO.userError s!"refused: {why}{detail}")
  if let some ctx := ctx? then
    if !ctx.literalClass && ctx.binding != default then
      let es ← match suppliedEnvs? with
        | some es => pure es
        | none => TableAdmission.withSupplied p envs
      checkPinnedLiteralRoles pol default ctx es
  let stmt ← IO.ofExcept
    (statementDynamicBytes bytes bindingDischarged assumptionsDischarged tableAdmitted route vcfg.mode)
  -- Every dynamic-link form reports `theorem: none` (`statementDynamicBytes`).
  let covered := match Ix.Claim.de bytes with
    | .ok c => theoremApplies c bindingDischarged route vcfg.mode
    | .error _ => false
  if p.hasFlag "require-theorem" && !covered then
    throw (IO.userError "refused: --require-theorem requires a proved soundness theorem covering this verification route")
  return stmt

end Ix.Cli.ClaimPolicy

end
