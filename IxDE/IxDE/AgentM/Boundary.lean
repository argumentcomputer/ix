import Ix.Address
import IxDE.AgentM.Wire
import IxDE.AgentM.Meter
import IxDE.AgentM.Grant

/-!
# `IxDE.AgentM.Boundary` — E0 `PendingBoundary`, PQ Resolution, `AMSD4` & `AMSD4C1`

Implements durable external effect protocols and self-development safety gates for IxDE 0.7:
1. **Deterministic `B2M16`-Derived `ClientToken` (`deriveClientToken`):**
   Computes exact 64-character lowercase hex (`hex64OfAddr (Address.b2m16Pure ("IXIT" ‖ ...))`),
   proved length 64 (`deriveClientToken_length`).
2. **PQ-Signed `OperatorResolutionEvidence` Hook (ZERO Ed25519 / ZERO `LegacyAkitaCat1`):**
   Supports strictly production PQ algorithms (`F9 20` `slhDsaBlake2b256s`, `F9 21`
   `slhDsaShake256s`, `F9 22` `mlDsa87CoSig`) verified through an abstract signature predicate.
3. **E0 Write-Ahead `PendingBoundary` State Machine:**
   `prepared → dispatched → responseRecorded | outcomeUnknown → resolved`
   with `sameIntent`, `providerIdMonotone`, `transitionAllowed`, `recoveryAction`,
   `finalBoundary?`, and soundness theorems (`prepared_has_no_final_boundary`,
   `dispatched_has_no_final_boundary`, `unknown_has_no_final_boundary`,
   `unrecoverable_dispatch_marks_unknown`, `finalBoundary_requires_verified_pq_resolution`).
4. **`AMSD4` Boundary-Root Escalation & Human-Only Landing Authority:**
   Blocks unescalated edits to isolation/claim/build roots (`flake.nix`, `Cargo.toml`,
   `docs/claims.md`, `lakefile.lean`, etc.) and unconditionally refuses `.agent` landing
   (`sd4_rejects_unescalated_boundary_root`, `landing_requires_human_operator`).
5. **`AMSD4C1` Cost-Regression Gate:**
   Enforces flat-or-improving `(inputTokens, outputTokens, wallMillis, peakRssBytes, cloudCents)`
   (`costGate_rejects_regression`).

Zero `sorry`, zero Mathlib, standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace IxDE.AgentM.Boundary

open IxDE.AgentM Wire

/-! ## 1. Deterministic `B2M16`-Derived `ClientToken` -/

/-- Deterministically derive a 64-character hex `ClientToken` from
    `("IXIT" ‖ sessionAddr ‖ seq ‖ opIdx ‖ specAddr)` via `64 B` `B2M16`. -/
def deriveClientToken (sessionAddr : Address) (seq opIdx : UInt64) (specAddr : Address) : String :=
  let preimage :=
    "IXIT".toUTF8.data.toList ++
    encAddr64 sessionAddr ++
    encU64LE seq ++
    encU64LE opIdx ++
    encAddr64 specAddr
  hex64OfAddr (Address.b2m16Pure (ByteArray.mk preimage.toArray))

theorem deriveClientToken_length (sessionAddr : Address) (seq opIdx : UInt64)
    (specAddr : Address) :
    (deriveClientToken sessionAddr seq opIdx specAddr).length = 64 :=
  hex64OfAddr_length _

/-! ## 2. Production PQ Signature Attestation (`F9 20..22`, ZERO Ed25519) -/

/-- Closed set of production post-quantum signature algorithms (`Ix.TagRegistry` `F9 20..22`). -/
inductive PqSigAlg where
  | slhDsaBlake2b256s  -- F9 20
  | slhDsaShake256s    -- F9 21
  | mlDsa87CoSig       -- F9 22
  deriving BEq, DecidableEq, Repr, Inhabited

def PqSigAlg.tagByte : PqSigAlg → UInt8
  | .slhDsaBlake2b256s => 0x20
  | .slhDsaShake256s   => 0x21
  | .mlDsa87CoSig      => 0x22

structure PqSignatureAttestation where
  alg           : PqSigAlg
  signerKeyAddr : Address
  sigBytes      : ByteArray
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Abstract PQ signature verification hook (instantiated by `Cryptix` SLH-DSA / ML-DSA at rim). -/
abbrev PqVerifier := PqSigAlg → Address → Address → ByteArray → Bool

/-! ## 3. E0 Write-Ahead `PendingBoundary` Protocol -/

inductive BoundaryClass where
  | compute
  | projection
  | external
  | human
  | ingress
  | messageSend
  | messageReceive
  | spawn
  | wikiRead
  | infra
  deriving BEq, DecidableEq, Repr, Inhabited

inductive DispatchState where
  | prepared
  | dispatched (evidenceAddr : Address)
  | responseRecorded (responseAddr evidenceAddr : Address)
  | outcomeUnknown (evidenceAddr : Address)
  | resolved (resolutionAddr : Address)
  deriving BEq, DecidableEq, Repr, Inhabited

inductive RecoveryCapability where
  | idempotentByEffectId
  | statusByProviderId
  | none
  deriving BEq, DecidableEq, Repr, Inhabited

inductive RecoveryAction where
  | beginDispatch
  | retryIdempotent
  | queryStatus
  | markOutcomeUnknown
  | readyToFinalize
  | awaitOperator
  | retryAuthorized
  deriving BEq, DecidableEq, Repr, Inhabited

inductive OperatorDecision where
  | confirm (responseAddr evidenceAddr : Address)
  | retryAuthorized (evidenceAddr : Address)
  | abandon (evidenceAddr : Address)
  deriving BEq, DecidableEq, Repr, Inhabited

def OperatorDecision.encodeBytes : OperatorDecision → List UInt8
  | .confirm r e => 0 :: (encAddr64 r ++ encAddr64 e)
  | .retryAuthorized e => 1 :: encAddr64 e
  | .abandon e => 2 :: encAddr64 e

/-- PQ-signed operator resolution for an `outcomeUnknown` E0 pending boundary. -/
structure OperatorResolutionEvidence where
  effectId          : Address
  operatorPrincipal : Address
  decision          : OperatorDecision
  attestation       : PqSignatureAttestation
  deriving BEq, DecidableEq, Repr, Inhabited

namespace OperatorResolutionEvidence

/-- Canonical `64 B` `B2M16` payload digest covered by the operator's PQ signature. -/
def signingPayloadAddr (r : OperatorResolutionEvidence) : Address :=
  let payload :=
    "IXDE-OP-RES-V6:".toUTF8.data.toList ++
    encAddr64 r.effectId ++
    encAddr64 r.operatorPrincipal ++
    r.decision.encodeBytes
  Address.b2m16Pure (ByteArray.mk payload.toArray)

/-- Verify effect binding AND PQ signature attestation fail-closed. -/
def verify (verifyPq : PqVerifier) (expectedEffectId : Address)
    (r : OperatorResolutionEvidence) : Bool :=
  decide (r.effectId = expectedEffectId) &&
  verifyPq r.attestation.alg r.attestation.signerKeyAddr r.signingPayloadAddr r.attestation.sigBytes

end OperatorResolutionEvidence

/-- E0 write-ahead record written BEFORE any external boundary dispatch. -/
structure PendingBoundary where
  sessionManifestAddr      : Address
  expectedPreviousTurnAddr : Option Address
  nextSequence             : UInt64
  opIndex                  : UInt64
  projectTreeAddr          : Address
  meterBefore              : Meter
  effectId                 : Address
  clientToken              : String
  boundaryClass            : BoundaryClass
  opAddress                : Address
  requestAddress           : Address
  reservation              : Meter
  dispatchState            : DispatchState
  providerRequestId        : Option String
  deriving BEq, DecidableEq, Repr, Inhabited

inductive FinalBoundary where
  | resolved (boundaryClass : BoundaryClass) (opAddr responseAddr evidenceAddr : Address)
  | abandoned (boundaryClass : BoundaryClass) (opAddr resolutionAddr : Address)
  deriving BEq, DecidableEq, Repr

def providerIdMonotone (old new : Option String) : Bool :=
  match old, new with
  | none, _ => true
  | some l, some r => l == r
  | some _, none => false

/-- Equality of immutable write-ahead intent fields (excludes `dispatchState` and monotone `providerRequestId`). -/
def sameIntent (old new : PendingBoundary) : Bool :=
  old.sessionManifestAddr == new.sessionManifestAddr &&
  old.expectedPreviousTurnAddr == new.expectedPreviousTurnAddr &&
  old.nextSequence == new.nextSequence &&
  old.opIndex == new.opIndex &&
  old.projectTreeAddr == new.projectTreeAddr &&
  old.meterBefore == new.meterBefore &&
  old.effectId == new.effectId &&
  old.clientToken == new.clientToken &&
  old.boundaryClass == new.boundaryClass &&
  old.opAddress == new.opAddress &&
  old.requestAddress == new.requestAddress &&
  old.reservation == new.reservation

def matchingVerifiedResolution
    (load : Address → Option OperatorResolutionEvidence)
    (verifyPq : PqVerifier)
    (effectId resAddr : Address) : Option OperatorResolutionEvidence := do
  let res ← load resAddr
  if res.verify verifyPq effectId then some res else none

/-- Executable E0 transition checker (exact repetition is idempotent). -/
def transitionAllowed
    (load : Address → Option OperatorResolutionEvidence)
    (verifyPq : PqVerifier)
    (old new : PendingBoundary) : Bool :=
  if decide (old = new) then true
  else if !sameIntent old new || !providerIdMonotone old.providerRequestId new.providerRequestId then false
  else
    match old.dispatchState, new.dispatchState with
    | .prepared, .dispatched _ => true
    | .prepared, .responseRecorded _ _ => old.boundaryClass == .human
    | .dispatched _, .responseRecorded _ _ => true
    | .dispatched _, .outcomeUnknown _ => true
    | .outcomeUnknown _, .resolved resAddr =>
        (matchingVerifiedResolution load verifyPq old.effectId resAddr).isSome
    | .resolved resAddr, .dispatched _ =>
        match matchingVerifiedResolution load verifyPq old.effectId resAddr with
        | some res =>
          match res.decision with
          | .retryAuthorized _ => true
          | _ => false
        | none => false
    | _, _ => false

/-- Deterministic restart recovery classifier (depends solely on durable content-addressed state). -/
def recoveryAction
    (load : Address → Option OperatorResolutionEvidence)
    (verifyPq : PqVerifier)
    (capability : RecoveryCapability) (pending : PendingBoundary) : RecoveryAction :=
  match pending.dispatchState with
  | .prepared => .beginDispatch
  | .dispatched _ =>
      match capability with
      | .idempotentByEffectId => .retryIdempotent
      | .statusByProviderId => .queryStatus
      | .none => .markOutcomeUnknown
  | .responseRecorded _ _ => .readyToFinalize
  | .outcomeUnknown _ => .awaitOperator
  | .resolved resAddr =>
      match matchingVerifiedResolution load verifyPq pending.effectId resAddr with
      | some res =>
          match res.decision with
          | .confirm .. => .readyToFinalize
          | .retryAuthorized _ => .retryAuthorized
          | .abandon _ => .readyToFinalize
      | none => .awaitOperator

/-- Extract terminal successor-turn boundary data ONLY from a recorded response or a
    PQ-verified matching operator resolution. -/
def finalBoundary?
    (load : Address → Option OperatorResolutionEvidence)
    (verifyPq : PqVerifier)
    (pending : PendingBoundary) : Option FinalBoundary :=
  match pending.dispatchState with
  | .responseRecorded response evidence =>
      some (.resolved pending.boundaryClass pending.opAddress response evidence)
  | .resolved resAddr => do
      let res ← matchingVerifiedResolution load verifyPq pending.effectId resAddr
      match res.decision with
      | .confirm response evidence =>
          some (.resolved pending.boundaryClass pending.opAddress response evidence)
      | .abandon _ =>
          some (.abandoned pending.boundaryClass pending.opAddress resAddr)
      | .retryAuthorized _ => none
  | _ => none

@[simp] theorem prepared_has_no_final_boundary
    (load : Address → Option OperatorResolutionEvidence) (verifyPq : PqVerifier)
    (pending : PendingBoundary) :
    finalBoundary? load verifyPq { pending with dispatchState := .prepared } = none := rfl

@[simp] theorem dispatched_has_no_final_boundary
    (load : Address → Option OperatorResolutionEvidence) (verifyPq : PqVerifier)
    (pending : PendingBoundary) (ev : Address) :
    finalBoundary? load verifyPq { pending with dispatchState := .dispatched ev } = none := rfl

@[simp] theorem unknown_has_no_final_boundary
    (load : Address → Option OperatorResolutionEvidence) (verifyPq : PqVerifier)
    (pending : PendingBoundary) (ev : Address) :
    finalBoundary? load verifyPq { pending with dispatchState := .outcomeUnknown ev } = none := rfl

@[simp] theorem unrecoverable_dispatch_marks_unknown
    (load : Address → Option OperatorResolutionEvidence) (verifyPq : PqVerifier)
    (pending : PendingBoundary) (ev : Address) :
    recoveryAction load verifyPq .none { pending with dispatchState := .dispatched ev } =
      .markOutcomeUnknown := rfl

theorem transitionAllowed_refl
    (load : Address → Option OperatorResolutionEvidence) (verifyPq : PqVerifier)
    (p : PendingBoundary) : transitionAllowed load verifyPq p p = true := by
  simp [transitionAllowed]

/-- **PQ-verified resolution soundness**: a `.resolved` pending boundary produces a
    `FinalBoundary` ONLY when `load resAddr` succeeds, matches `pending.effectId`, AND passes
    `verifyPq`! Unsigned or wrong-effect resolutions can NEVER finalize a boundary. -/
theorem finalBoundary_requires_verified_pq_resolution
    {load : Address → Option OperatorResolutionEvidence} {verifyPq : PqVerifier}
    {pending : PendingBoundary} {resAddr : Address} {fb : FinalBoundary}
    (h : finalBoundary? load verifyPq { pending with dispatchState := .resolved resAddr } = some fb) :
    ∃ res, load resAddr = some res ∧
      res.effectId = pending.effectId ∧
      verifyPq res.attestation.alg res.attestation.signerKeyAddr
        res.signingPayloadAddr res.attestation.sigBytes = true := by
  unfold finalBoundary? matchingVerifiedResolution at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨res, ⟨res', hload, hif⟩, _⟩
  split at hif
  · rename_i hver
    cases hif
    simp only [OperatorResolutionEvidence.verify, Bool.and_eq_true, decide_eq_true_eq] at hver
    exact ⟨res, hload, hver.1, hver.2⟩
  · cases hif

/-! ## 4. `AMSD4` Boundary-Root Escalation & Human-Only Landing Authority -/

/-- Paths permanently denied to agent work items (secrets, VCS internals, build caches). -/
def sd4DeniedRoots : List ProjectPath :=
  [".claude", ".codex", ".git", ".jj", ".lake", ".nix-roots",
   "result", "secrets", "target"].map ProjectPath.ofSlash

/-- Escalatable isolation/build/claims boundary roots (`flake.nix`, `Cargo.toml`, `docs/claims.md`,
    etc.). Agents may touch these ONLY under explicit operator escalation. -/
def sd4BoundaryRoots : List ProjectPath :=
  [".github", "AGENTS.md", "CLAUDE.md", "Cargo.lock", "Cargo.toml",
   "docs/claims.md", "flake.lock", "flake.nix", "lake-manifest.json",
   "lakefile.lean", "lean-toolchain", "nix", "rust-toolchain.toml"].map ProjectPath.ofSlash

def pathsOverlap (a b : ProjectPath) : Bool :=
  a.isPrefixOf b || b.isPrefixOf a

def touchesBoundaryRoot (p : ProjectPath) : Bool :=
  sd4BoundaryRoots.any fun b => pathsOverlap b p

def touchesDeniedRoot (p : ProjectPath) : Bool :=
  sd4DeniedRoots.any fun d => pathsOverlap d p

structure Sd4WorkItem where
  itemId                 : String
  checkTarget            : String
  existingRoots          : List ProjectPath
  newRoots               : List ProjectPath
  maxFiles               : UInt64
  maxBytes               : UInt64
  boundaryEscalated      : Bool := false
  operatorEscalationSig? : Option PqSignatureAttestation := none
  task                   : String
  deriving BEq, DecidableEq, Repr, Inhabited

inductive Sd4Error where
  | emptyRoots
  | invalidPath (p : ProjectPath)
  | deniedRoot (p : ProjectPath)
  | unescalatedBoundaryRoot (p : ProjectPath)
  | missingOperatorEscalationSignature
  | spuriousEscalation
  | invalidBounds
  deriving BEq, DecidableEq, Repr

def Sd4WorkItem.allRoots (item : Sd4WorkItem) : List ProjectPath :=
  item.existingRoots ++ item.newRoots

def Sd4WorkItem.escalationPayloadAddr (item : Sd4WorkItem) : Address :=
  let raw :=
    "IXDE-AMSD4-ESC-V6:".toUTF8.data.toList ++
    encString item.itemId ++
    encString item.checkTarget ++
    encList (fun p => encString p.render) item.allRoots ++
    encString item.task
  Address.b2m16Pure (ByteArray.mk raw.toArray)

/-- Validate an `AMSD4` work item fail-closed:
    - Non-empty valid roots, positive bounds
    - Zero overlap with `sd4DeniedRoots`
    - Any touch to `sd4BoundaryRoots` (`flake.nix`, `Cargo.toml`, `docs/claims.md`, ...)
      REQUIRES `boundaryEscalated = true` AND a verified operator PQ signature! -/
def validateSd4WorkItem (verifyPq : PqVerifier) (item : Sd4WorkItem) : Except Sd4Error Unit := do
  let roots := item.allRoots
  if roots.isEmpty then throw .emptyRoots
  if item.maxFiles == 0 || item.maxBytes == 0 then throw .invalidBounds
  for p in roots do
    if !p.isValid || decide (p = ProjectPath.root) then throw (.invalidPath p)
    if touchesDeniedRoot p then throw (.deniedRoot p)
    if !item.boundaryEscalated && touchesBoundaryRoot p then
      throw (.unescalatedBoundaryRoot p)
  let anyBoundary := roots.any touchesBoundaryRoot
  if item.boundaryEscalated then
    if !anyBoundary then throw .spuriousEscalation
    match item.operatorEscalationSig? with
    | none => throw .missingOperatorEscalationSignature
    | some sig =>
        if !verifyPq sig.alg sig.signerKeyAddr item.escalationPayloadAddr sig.sigBytes then
          throw .missingOperatorEscalationSignature

/-- **AMSD4 boundary escalation theorem**: touching a boundary root (such as `flake.nix`,
    `Cargo.toml`, or `docs/claims.md`) with `boundaryEscalated = false` ALWAYS fails closed! -/
theorem sd4_rejects_unescalated_boundary_root (verifyPq : PqVerifier)
    (item : Sd4WorkItem) (p : ProjectPath)
    (hsingle : item.allRoots = [p])
    (hbounds : item.maxFiles ≠ 0 ∧ item.maxBytes ≠ 0)
    (hvalid : p.isValid = true ∧ p ≠ ProjectPath.root)
    (hnotDenied : touchesDeniedRoot p = false)
    (hbound : touchesBoundaryRoot p = true)
    (hnoEsc : item.boundaryEscalated = false) :
    validateSd4WorkItem verifyPq item = .error (.unescalatedBoundaryRoot p) := by
  have hf : (item.maxFiles == 0) = false := beq_false_of_ne hbounds.1
  have hb : (item.maxBytes == 0) = false := beq_false_of_ne hbounds.2
  simp [validateSd4WorkItem, hsingle, hf, hb, hvalid.1, hvalid.2, hnotDenied, hbound, hnoEsc,
    throw, MonadExcept.throw, throwThe, MonadExceptOf.throw]

/-- Principal attempting to land a candidate revision onto a protected branch. -/
inductive LandingAuthority where
  | agent (did : String)
  | humanOperator (principalAddr : Address) (sig : PqSignatureAttestation)
  deriving BEq, DecidableEq, Repr

inductive LandingError where
  | agentCannotLand (did : String)
  | invalidHumanSignature
  deriving BEq, DecidableEq, Repr

/-- **Human-only landing authority**: agents can propose candidates but can NEVER land them;
    only a PQ-authenticated human operator may land. -/
def checkLandingAuthority (verifyPq : PqVerifier) (candidateRevAddr : Address)
    (auth : LandingAuthority) : Except LandingError Unit :=
  match auth with
  | .agent did => .error (.agentCannotLand did)
  | .humanOperator _ sig =>
      if verifyPq sig.alg sig.signerKeyAddr candidateRevAddr sig.sigBytes then
        .ok ()
      else
        .error .invalidHumanSignature

theorem landing_requires_human_operator (verifyPq : PqVerifier)
    (candidateRevAddr : Address) (did : String) :
    checkLandingAuthority verifyPq candidateRevAddr (.agent did) =
      .error (.agentCannotLand did) := rfl

/-! ## 5. `AMSD4C1` Cost-Regression Gate (`flat-or-improving`) -/

structure CostMetrics where
  inputTokens  : UInt64
  outputTokens : UInt64
  wallMillis   : UInt64
  peakRssBytes : UInt64
  cloudCents   : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

inductive CostRegressionAxis where
  | inputTokens | outputTokens | wallMillis | peakRssBytes | cloudCents
  deriving BEq, DecidableEq, Repr

inductive CostGateError where
  | regression (axis : CostRegressionAxis) (baseline observed : UInt64)
  deriving BEq, DecidableEq, Repr

/-- `AMSD4C1` flat-or-improving gate across tokens, wall time, peak RSS, and cloud cents. -/
def checkCostGate (baseline observed : CostMetrics) : Except CostGateError Unit :=
  if observed.inputTokens > baseline.inputTokens then
    .error (.regression .inputTokens baseline.inputTokens observed.inputTokens)
  else if observed.outputTokens > baseline.outputTokens then
    .error (.regression .outputTokens baseline.outputTokens observed.outputTokens)
  else if observed.wallMillis > baseline.wallMillis then
    .error (.regression .wallMillis baseline.wallMillis observed.wallMillis)
  else if observed.peakRssBytes > baseline.peakRssBytes then
    .error (.regression .peakRssBytes baseline.peakRssBytes observed.peakRssBytes)
  else if observed.cloudCents > baseline.cloudCents then
    .error (.regression .cloudCents baseline.cloudCents observed.cloudCents)
  else
    .ok ()

/-- `AMSD4C1` gate passes iff every single cost metric is `≤ baseline`. -/
theorem checkCostGate_ok_iff (baseline observed : CostMetrics) :
    checkCostGate baseline observed = .ok () ↔
      observed.inputTokens ≤ baseline.inputTokens ∧
      observed.outputTokens ≤ baseline.outputTokens ∧
      observed.wallMillis ≤ baseline.wallMillis ∧
      observed.peakRssBytes ≤ baseline.peakRssBytes ∧
      observed.cloudCents ≤ baseline.cloudCents := by
  unfold checkCostGate
  have hgt : ∀ a b : UInt64, a > b ↔ b.toNat < a.toNat := fun a b => UInt64.lt_iff_toNat_lt
  have hle : ∀ a b : UInt64, a ≤ b ↔ a.toNat ≤ b.toNat := fun a b => UInt64.le_iff_toNat_le
  by_cases h1 : observed.inputTokens > baseline.inputTokens
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff]
    intro h; have := (hgt _ _).mp h1; have := (hle _ _).mp h.1; omega
  · by_cases h2 : observed.outputTokens > baseline.outputTokens
    · simp only [h1, h2, ↓reduceIte, reduceCtorEq, false_iff]
      intro h; have := (hgt _ _).mp h2; have := (hle _ _).mp h.2.1; omega
    · by_cases h3 : observed.wallMillis > baseline.wallMillis
      · simp only [h1, h2, h3, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; have := (hgt _ _).mp h3; have := (hle _ _).mp h.2.2.1; omega
      · by_cases h4 : observed.peakRssBytes > baseline.peakRssBytes
        · simp only [h1, h2, h3, h4, ↓reduceIte, reduceCtorEq, false_iff]
          intro h; have := (hgt _ _).mp h4; have := (hle _ _).mp h.2.2.2.1; omega
        · by_cases h5 : observed.cloudCents > baseline.cloudCents
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, reduceCtorEq, false_iff]
            intro h; have := (hgt _ _).mp h5; have := (hle _ _).mp h.2.2.2.2; omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, true_iff]
            refine ⟨(hle _ _).mpr ?_, (hle _ _).mpr ?_, (hle _ _).mpr ?_,
                    (hle _ _).mpr ?_, (hle _ _).mpr ?_⟩
            · have : ¬ (baseline.inputTokens.toNat < observed.inputTokens.toNat) := fun hc => h1 ((hgt _ _).mpr hc); omega
            · have : ¬ (baseline.outputTokens.toNat < observed.outputTokens.toNat) := fun hc => h2 ((hgt _ _).mpr hc); omega
            · have : ¬ (baseline.wallMillis.toNat < observed.wallMillis.toNat) := fun hc => h3 ((hgt _ _).mpr hc); omega
            · have : ¬ (baseline.peakRssBytes.toNat < observed.peakRssBytes.toNat) := fun hc => h4 ((hgt _ _).mpr hc); omega
            · have : ¬ (baseline.cloudCents.toNat < observed.cloudCents.toNat) := fun hc => h5 ((hgt _ _).mpr hc); omega

end IxDE.AgentM.Boundary
