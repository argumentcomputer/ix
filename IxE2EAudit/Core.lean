import Lean

set_option autoImplicit false

/-! # Core Types, Policies & Banned-Symbol Catalog for `IxE2EAudit`

Defines the data model for the mechanical end-to-end theorem statement auditor
(`IxE2EAudit.E2EStatementLock`), including:
- `AuditMode` (`baseline` vs `strictRelease`),
- `ReleasePhase` (`strictProved`, `baselineRatchet`, `plannedSlot`),
- `VerifyReturnShape` (`boolTrue`, `exceptOk`, `exceptOkSigma2`, `optionSome`),
- `PinnedArgSpec` (closed `isDefEq`-pinned verifier argument slots),
- `NonVacKind` (`positiveAccept` vs `companionTheorem`),
- `SpecHashPin` (`ClosureManifest.sha256Hex` kernel-AST pins),
- `PremisePolicy` (closed per-capstone audit contract),
- `hardBannedSymbols` / `releaseBannedSymbols` / `globalBannedSymbols`, and
- structured `AuditIssue` / `CapstoneAuditReport` / `SuiteSummary` reporting.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Audit.E2ELock

open Lean

/-- Execution strictness mode of the E2E statement auditor. -/
inductive AuditMode where
  /-- Wave 5B.1 baseline ratchet: enforces strict closure on every `.strictProved`
      capstone, rejects all `hardBannedSymbols` / non-standard axioms / spec-hash
      drift / broken verify equations / missing non-vacuity witnesses everywhere,
      and reports explicitly ratcheted `.baselineRatchet` debt cleanly. -/
  | baseline
  /-- Zero-waiver release lock: fails on ANY remaining banned symbol, unwhitelisted
      binder, extra carrier, or pending baseline debt on any registered capstone. -/
  | strictRelease
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Expected return-value shape on the RHS of the strict verifier acceptance equation. -/
inductive VerifyReturnShape where
  /-- `verifyFn ... = Bool.true` (zero output fvars). -/
  | boolTrue
  /-- `verifyFn ... = Except.ok out` (one distinct output fvar). -/
  | exceptOk
  /-- `verifyFn ... = Except.ok ⟨out1, out2⟩` (two distinct output fvars in a `Sigma`). -/
  | exceptOkSigma2
  /-- `verifyFn ... = Option.some out` (one distinct output fvar). -/
  | optionSome
  /-- `verifyFn ... rw = EST.Out.ok (Except.ok (Prod.mk o1 (Ix.CompileM.Finalization.done o2 o3))) rw'`
      (three distinct payload output fvars + `ST.Internal.Void IO.RealWorld` state token). -/
  | ioExceptOkProdDone
  deriving BEq, DecidableEq, Repr, Inhabited

/-- A verifier argument position that MUST be pinned to a closed constant (no FVars)
satisfying kernel `isDefEq` against at least one entry in `allowedConsts`. -/
structure PinnedArgSpec where
  /-- 0-based argument index into `lhs.getAppArgs` (including implicit arguments). -/
  argIndex : Nat
  /-- Closed constant name(s) allowed at `argIndex`. -/
  allowedConsts : Array Name
  deriving BEq, Repr, Inhabited

/-- Required strength of the companion non-vacuity witness theorem `requireNonVac`. -/
inductive NonVacKind where
  /-- Must be a closed existential acceptance proof (`∃ ..., verifyFn ... = .ok ...` /
      `= true` / `= some ...`) with ZERO `Prop` premises and matching `pinnedArgs`. -/
  | positiveAccept
  /-- Must exhibit a genuine acceptance conclusion (`verifyFn ... = .ok _`, `= true`,
      `= some _`, `EST.Out.ok (.ok (_, .done _ _)) _`, or `∃ ..., verifyFn ... = .ok _ ∧ ...`)
      with ZERO `False` premises, ZERO implication premises mentioning `verifyFn`, and
      NO negative-only (`= false`, `= .error _`, `= none`, `≠ .ok _`) conclusion (`P1-3`). -/
  | companionTheorem
  /-- Honestly marks a policy whose concrete pure-kernel accepting witness for a heavy
      STARK / compiled-ELF / `IO` verifier is not yet constructed inside Lean's kernel.
      Still audits that `requireNonVac` is a compiled `.thmInfo`, standard axioms only,
      zero banned symbols, zero `False` premises, non-trivial conclusion, and references
      `verifyFn`, while explicitly surfacing `nonVacPending` in reports and summaries. -/
  | pendingPositiveWitness (reason : String)
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Canonical SHA-256 kernel-AST pin (`Ix.Kernel.Audit.ClosureManifest.constBytes` +
inductive constructors hashed with `sha256Hex`). -/
structure SpecHashPin where
  declName : Name
  expectedSha256 : String
  deriving BEq, Repr, Inhabited

/-- Release-phase classification for a registered capstone theorem. -/
inductive ReleasePhase where
  /-- Fully closed: MUST pass with ZERO waivers in both `baseline` and `strictRelease`. -/
  | strictProved
  /-- Wave 5B.1 baseline ratchet: explicitly bounds remaining open debt to be closed
      in Wave 5B.2. Fails immediately if any NEW banned symbol, extra data binder, or
      untracked Prop hypothesis appears, and ALWAYS fails under `--strict-release`. -/
  | baselineRatchet
      (expectedPendingSymbols : Array Name)
      (expectedExtraDataBinders : Nat)
      (expectedExtraPropHyps : Array Name)
      (allowExtraCarriers : Bool := false)
      (note : String)
  /-- Extensible registry placeholder for an upcoming Wave 5B.2 / Wave 5D (`IxNN` `E9 09`)
      capstone not yet landed in this branch. -/
  | plannedSlot (targetWave : String) (note : String)
  deriving BEq, Repr, Inhabited

/-- Full mechanical audit specification for a `.release` capstone theorem. -/
structure PremisePolicy where
  /-- Short identifier (e.g., `"R72"`, `"V10ExeArgument"`, `"IxNN.BatchInvariant"`). -/
  id : String
  /-- Ledger path IDs covered by this capstone (matching `Ix.Ledger.AcceptPaths`). -/
  ledgerIds : Array String := #[]
  /-- Full declaration name of the capstone theorem to lock. -/
  thmName : Name
  /-- Exact verifier function name that MUST appear as LHS head of the accept premise. -/
  verifyFn : Name
  /-- Expected RHS shape of the accept premise (`Bool.true`, `.ok out`, `.ok ⟨o1, o2⟩`, `some out`). -/
  returnShape : VerifyReturnShape := .exceptOk
  /-- Argument indices of `verifyFn` that must be closed (`!hasFVar`) and `isDefEq` pinned. -/
  pinnedArgs : Array PinnedArgSpec := #[]
  /-- Closed key/policy constants that MUST be reachable in `verifyFn`'s definitional closure. -/
  pinnedBodyConsts : Array Name := #[]
  /-- Whether one universe-polymorphic `Sort u` carrier binder (e.g. `V : Type u`) is permitted. -/
  allowTypeCarrier : Bool := false
  /-- Closed whitelist of allowed concrete data base types (`Option`/`List`/`Array`/`Prod`
      containers are permitted recursively over allowed data types). -/
  allowedDataTypes : Array Name := #[]
  /-- Opt-in for pure function data binders `A → B` between allowed data types
      (e.g., `hash : ByteArray → Address` on `IxCK` entry theorems). Disabled by default. -/
  allowPureDataArrows : Bool := false
  /-- Closed whitelist of allowed typeclass instance heads (e.g., `Ix.Kernel.SetTheory`). -/
  allowedInsts : Array Name := #[]
  /-- Closed whitelist of allowed auxiliary `Prop` premise heads (empty for unconditional capstones). -/
  allowedHyps : Array Name := #[]
  /-- Closed whitelist of concrete domain `Prop` predicate heads permitted as implication
      premises inside `concl` (beyond `allowedHyps` and fvar-bound structural guards
      `Eq`/`Membership.mem`/`LT`/`LE`/`GT`/`GE`/`Ne`). Never allows `False` or banned symbols. -/
  allowedConclHyps : Array Name := #[]
  /-- Narrow opt-in allowing domain state-type carriers inside `concl` when `allowTypeCarrier = true`
      (disabled by default; closed `∀ (W : Type u) [Ix.Kernel.SetTheory W]` is allowed automatically). -/
  allowConclDomainCarriers : Bool := false
  /-- Narrow opt-in allowing disconnected universal conjuncts inside `concl` (disabled by default:
      every top-level `And` conjunct that is a `∀` must bind at least one outer telescope fvar). -/
  allowDisconnectedConclForalls : Bool := false
  /-- Required conclusion anchor constants that MUST appear in `concl` bound to outer telescope
      variables (not inside disconnected free inner universally quantified props, `P0-2`). -/
  requiredAnchors : Array Name := #[]
  /-- Additional capstone-specific banned symbols beyond `globalBannedSymbols`. -/
  bannedSubexpr : Array Name := #[]
  /-- Companion non-vacuity witness theorem name (mandatory on all non-planned capstones). -/
  requireNonVac : Name := .anonymous
  /-- Verification strength for `requireNonVac`. -/
  nonVacKind : NonVacKind := .positiveAccept
  /-- Canonical `ClosureManifest.sha256Hex` pins on `verifyFn` and specification definitions. -/
  specHashPins : Array SpecHashPin := #[]
  /-- Release phase / baseline ratchet configuration. -/
  phase : ReleasePhase := .strictProved
  deriving BEq, Repr, Inhabited

/-- Symbols that are HARD-BANNED unconditionally (NEVER waived, even in `--audit-baseline`). -/
def hardBannedSymbols : Array Name := #[
  `sorryAx,
  `Lean.ofReduceBool,
  `Lean.trustCompiler,
  `Ix.Cert.Aggr.ChildKnowledgeAfter,
  `Ix.Ledger.AcceptPaths.HypClass.proverInput,
  `Ix.Ledger.AcceptPaths.HypClass.recursionAssumption
]

/-- Symbols banned from strict `.release` capstones (ratcheted down to 0 across Wave 5B.2). -/
def releaseBannedSymbols : Array Name := #[
  `Ix.Cert.ProgramBridge.DeployedTiling2MidHops,
  `IxCC.AiurBackend.FrontendLinkGate.ok,
  `Oracle.RelativizedAggrCore.OracleGateExtract,
  `Ix.Cert.Aggr.ValidTreeCallsLogged,
  `Ix.Cert.Aggr.ValidTreeOracleConsistent,
  `Ix.Cert.Aggr.AcceptedAggrTree,
  `Refine.EndToEnd.OuterRelEp1Claim.OuterRelativizedAfter,
  `Refine.EndToEnd.OuterRelEp1Claim.MultiHopRelativizedAfter,
  `IxCC.Argument.V10.V7KnowledgeSound128,
  `IxCC.Argument.V10.V7DbExtractionWitness,
  `Ix.Ledger.AcceptPaths.HypClass.offlineFact,
  `Ix.Ledger.AcceptPaths.HypClass.unprovedGlue,
  `Ix.Ledger.AcceptPaths.HypClass.traceLevelOnly,
  `Ix.Ledger.AcceptPaths.HypClass.openRecursiveLeafExtract,
  `Ix.Ledger.AcceptPaths.HypClass.openTranslatorSim,
  `Ix.Ledger.AcceptPaths.HypClass.openPinnedKeyCheck,
  `Ix.Ledger.AcceptPaths.HypClass.openQromExtractorBridge,
  `Ix.Ledger.AcceptPaths.HypClass.openPolicyBridge
]

/-- Combined global banned symbol catalog. -/
def globalBannedSymbols : Array Name :=
  hardBannedSymbols ++ releaseBannedSymbols

/-- Sentinel unqualified trailing component names caught regardless of namespace so
synthetic or moved aliases cannot bypass banned-symbol detection. -/
def hardBannedSentinelComponents : Array String := #[
  "ChildKnowledgeAfter"
]

def releaseBannedSentinelComponents : Array String := #[
  "OfflineFact",
  "UnprovedGlue",
  "ValidTreeCallsLogged",
  "ValidTreeOracleConsistent",
  "OracleGateExtract",
  "V7DbExtractionWitness"
]

/-- Extract the final string component of a `Lean.Name`, if any. -/
def trailingComponent? : Name → Option String
  | .str _ s => some s
  | _ => none

def isHardBannedName (n : Name) : Bool :=
  hardBannedSymbols.contains n ||
    match trailingComponent? n with
    | some s => hardBannedSentinelComponents.contains s
    | none => false

def isReleaseBannedName (extra : Array Name) (n : Name) : Bool :=
  releaseBannedSymbols.contains n ||
    extra.contains n ||
    match trailingComponent? n with
    | some s => releaseBannedSentinelComponents.contains s
    | none => false

def isAnyBannedName (extra : Array Name) (n : Name) : Bool :=
  isHardBannedName n || isReleaseBannedName extra n

/-- Machine-checkable category of every rejection emitted by `E2EStatementLock`. -/
inductive AuditIssueKind where
  | missingTheorem
  | notATheorem
  | bannedSymbol
  | multipleTypeCarriers
  | forbiddenTypeCarrier
  | unwhitelistedTypeclass
  | unwhitelistedPropHyp
  | forbiddenDataBinder
  | unpinnedVerifyArg
  | invalidVerifyEq
  | duplicateVerifyEq
  | missingVerifyEq
  | missingPinnedBodyConst
  | dataBijectionMismatch
  | unusedOutputInConclusion
  | vacuousConclusion
  | unanchoredConclusion
  | budgetExceeded
  | missingNonVacWitness
  | invalidNonVacWitness
  | nonStandardAxiom
  | specHashMismatch
  | baselineRatchetViolation
  | plannedSlotUnimplemented
  deriving BEq, DecidableEq, Repr, Inhabited

def AuditIssueKind.tag : AuditIssueKind → String
  | .missingTheorem => "missingTheorem"
  | .notATheorem => "notATheorem"
  | .bannedSymbol => "bannedSymbol"
  | .multipleTypeCarriers => "multipleTypeCarriers"
  | .forbiddenTypeCarrier => "forbiddenTypeCarrier"
  | .unwhitelistedTypeclass => "unwhitelistedTypeclass"
  | .unwhitelistedPropHyp => "unwhitelistedPropHyp"
  | .forbiddenDataBinder => "forbiddenDataBinder"
  | .unpinnedVerifyArg => "unpinnedVerifyArg"
  | .invalidVerifyEq => "invalidVerifyEq"
  | .duplicateVerifyEq => "duplicateVerifyEq"
  | .missingVerifyEq => "missingVerifyEq"
  | .missingPinnedBodyConst => "missingPinnedBodyConst"
  | .dataBijectionMismatch => "dataBijectionMismatch"
  | .unusedOutputInConclusion => "unusedOutputInConclusion"
  | .vacuousConclusion => "vacuousConclusion"
  | .unanchoredConclusion => "unanchoredConclusion"
  | .budgetExceeded => "budgetExceeded"
  | .missingNonVacWitness => "missingNonVacWitness"
  | .invalidNonVacWitness => "invalidNonVacWitness"
  | .nonStandardAxiom => "nonStandardAxiom"
  | .specHashMismatch => "specHashMismatch"
  | .baselineRatchetViolation => "baselineRatchetViolation"
  | .plannedSlotUnimplemented => "plannedSlotUnimplemented"

/-- One concrete diagnostic finding from auditing a capstone. -/
structure AuditIssue where
  kind : AuditIssueKind
  symbol? : Option Name := none
  message : String
  deriving BEq, Repr, Inhabited

/-- Outcome status for a single audited capstone. -/
inductive CapstoneStatus where
  | passedStrict
  | passedBaselineRatchet
  | planned
  | failed
  deriving BEq, DecidableEq, Repr, Inhabited

def CapstoneStatus.label : CapstoneStatus → String
  | .passedStrict => "PASS-STRICT"
  | .passedBaselineRatchet => "PASS-BASELINE-RATCHET"
  | .planned => "PLANNED"
  | .failed => "FAIL"

/-- Detailed audit report for one registered capstone theorem. -/
structure CapstoneAuditReport where
  id : String
  thmName : Name
  verifyFn : Name
  status : CapstoneStatus
  dataBinderCount : Nat := 0
  seenInputCount : Nat := 0
  outputCount : Nat := 0
  axioms : Array Name := #[]
  specPinsChecked : Nat := 0
  nonVacWitness : Name := .anonymous
  nonVacPendingNote? : Option String := none
  ratchetNotes : Array String := #[]
  issues : Array AuditIssue := #[]
  deriving BEq, Repr, Inhabited

def CapstoneAuditReport.ok (r : CapstoneAuditReport) : Bool :=
  r.status != .failed

/-- Summary across a full audit run. -/
structure SuiteSummary where
  mode : AuditMode
  reports : Array CapstoneAuditReport
  deriving BEq, Repr, Inhabited

def SuiteSummary.allPassed (s : SuiteSummary) : Bool :=
  s.reports.all (·.ok)

def SuiteSummary.countStatus (s : SuiteSummary) (st : CapstoneStatus) : Nat :=
  (s.reports.filter (·.status == st)).size

def SuiteSummary.countNonVacPending (s : SuiteSummary) : Nat :=
  (s.reports.filter (·.nonVacPendingNote?.isSome)).size

/-- Render a single capstone report as a concise multi-line human-readable block. -/
def CapstoneAuditReport.render (r : CapstoneAuditReport) (verbose : Bool := false) : String := Id.run do
  let axStr := ", ".intercalate (r.axioms.toList.map toString)
  let mut lines : Array String := #[
    s!"[{r.status.label}] {r.id}: `{r.thmName}`" ++
    (if r.status == .planned then "" else
      s!" (verify=`{r.verifyFn}`, data={r.dataBinderCount} [in={r.seenInputCount}, out={r.outputCount}], " ++
      s!"specPins={r.specPinsChecked}, axioms=[{axStr}])")
  ]
  if verbose && r.nonVacWitness != .anonymous then
    lines := lines.push s!"    nonVac: `{r.nonVacWitness}`"
  if let some note := r.nonVacPendingNote? then
    lines := lines.push s!"    nonVacPending: {note}"
  for note in r.ratchetNotes do
    lines := lines.push s!"    ratchet: {note}"
  for iss in r.issues do
    lines := lines.push s!"    ERROR [{iss.kind.tag}]: {iss.message}"
  return "\n".intercalate lines.toList

end Ix.Audit.E2ELock
