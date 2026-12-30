import Ix.Address
import Ix.TagRegistry
import Ix.Version
import Ix.Crypto.Blake2b512
import Ix.Cert.V7.WhirEnvelope
import Cryptix.CertiWHIR.Params
import Cryptix.CertiWHIR.VerifyZk
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Auth

/-!
# `IxDE.IxNS.Transition` — Phase-2 Programmable Pure-Lean `ZoneTransitionFn` Verifier & Combinators

Implements fail-closed verification and pure-Lean combinators for **IxNS Phase-2**
(`docs/0.7-ixns-plan.md` §§1.2, 2.1, 6.2):

1. **Pluggable, Fail-Closed `TransitionProofVerifier`:**
   - Default production verifier binds succinct `CertiWHIR` (`F9 04` transparent / `F9 05` ZOOK MSB ZK)
     proofs directly to `Ix.Cert.V7.WhirEnvelopeHeader.decode` (strict `< 500 KiB`, locked production
     geometry `logN = 20, numCols = 20, queryPowBits = 28`, exact `innerVkDigest64` and `claimDigest64`
     matching `evidence.statementDigest`) AND real pure-Lean `Cryptix.CertiWHIR.verifyMulti` — NEVER
     fail-open!
   - `failClosedTransitionProofVerifier` rejects every unauthenticated or missing proof unconditionally.
   - `.localFuelBounded` is STRICTLY restricted to `.in.*` inside a local overlay (`isLocalOverlay = true`),
     unconditionally rejected on ALL non-`.in.*` zones BEFORE any evaluator is consulted!
2. **Non-Negotiable Ex-Ante Invariants (`validateCustomTransition` & `verifyBlindNotaryTransition`):**
   - **Ancestor Monotonicity:** No `.custom fnAddr` zone can weaken an ancestor's `SubtreePredicate`
     (neither in `ctx.inheritedPredicate`, nor in `deleg.covenant.subtreePredicate`, nor in proposed
     leaf writes or sub-delegations — e.g. `sorry`-tainted theorems under `.mathlib.*` are ALWAYS rejected!).
   - **Prefix Confinement:** Every proposed write, unbind, sub-delegation, or revocation stays strictly
     confined inside the delegated `E8 21` `zonePrefix` (and never mutates anonymous root `.` or leaks
     `.in.*` globally).
   - **Governance Protection:** `.custom fnAddr` can NEVER override `.governanceClawback` or `.irrevocable`
     rules on existing protected sub-delegations!
   - **Parent-Epoch & Parent-Checkpoint Binding:** Unconditionally rejects forged `parentZoneAid`,
     `parentEpoch`, `parentCheckpointAddr`, or `parentForcedQueueRoot` not matching the authoritative
     parent `EA 07` checkpoint!
3. **Four Built-In Pure-Lean `ZoneTransitionFn` Combinators (ZERO JSON, Binary Witnesses):**
   - `thresholdMultisigFn`: $t$-of-$n$ distinct-signer PQ quorum over domain-separated transition digest.
   - `timelockGovernanceFn`: 2-phase notice + exact-`Nat` delay grounded in `ctx.parentEpoch`.
   - `proofGatedMergeFn`: 0-sorry `CheckClaim` / `ElabClaimV2` proof-gated `H-CBPT` state merge.
   - `monotoneSubtreeFn`: append-only release registry over `H-CBPT` (forbids overwrite/delete).

Zero JSON, zero Mathlib, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512
open Ix.Cert.V7
open IxDE.IxNS.Wire

/-! ## 1. Fail-Closed `TransitionProofVerifier` & Real `CertiWHIR` (`F9 04`/`F9 05`) Bound Checker -/

private def wordsToExt5 (ws : Array UInt64) : Cryptix.CertiFRI.P3.GoldilocksExt5 :=
  ⟨Cryptix.CertiFRI.P3.Goldilocks.ofNat (ws.getD 0 0).toNat,
   Cryptix.CertiFRI.P3.Goldilocks.ofNat (ws.getD 1 0).toNat,
   Cryptix.CertiFRI.P3.Goldilocks.ofNat (ws.getD 2 0).toNat,
   Cryptix.CertiFRI.P3.Goldilocks.ofNat (ws.getD 3 0).toNat,
   Cryptix.CertiFRI.P3.Goldilocks.ofNat (ws.getD 4 0).toNat⟩

private def prodWhirParamsForPreset (zk : Bool) (preset : WhirEnvelopePreset) :
    Cryptix.CertiWHIR.WhirParams :=
  let mode : Cryptix.CertiWHIR.WhirMode := if zk then .zk else .transparent
  match preset with
  | .v7J    => Cryptix.CertiWHIR.v7JParams mode
  | .cdhz25 => Cryptix.CertiWHIR.cdhz25Params mode

/-- Real pure-Lean bound `CertiWHIR` (`F9 04` transparent / `F9 05` ZOOK MSB ZK) envelope verifier:
    1. Rejects malformed 64-byte `vkDigest` / `statementDigest`.
    2. Decodes & validates the 141-byte `Ix.Cert.V7.WhirEnvelopeHeader` (strict `< 500 KiB` cap,
       locked production geometry `logN = 20, numCols = 20, queryPowBits = 28`, mandatory
       `fixedOuterShape` & `64 B` leaf salt for `F9 05` ZK).
    3. Enforces exact mode match (`hdr.zk == expectZk`), exact `hdr.innerVkDigest64 == vkDigest`,
       and exact `hdr.claimDigest64 == statementDigest`.
    4. Decodes & range-checks all `numCols * 5` Goldilocks `Ext5` target limbs (`< p`).
    5. Derives the cryptographically bound evaluation point and runs real pure-Lean
       `Cryptix.CertiWHIR.verifyMulti` — ALWAYS fails closed on ANY invalid, truncated,
       oversized, mismatched, or tampered proof! -/
def verifyCertiWhirBoundEnvelope (expectZk : Bool)
    (vkDigest statementDigest : Address) (envelopeBytes : ByteArray) : Bool :=
  if vkDigest.hash.size != 64 || statementDigest.hash.size != 64 then
    false
  else
    match WhirEnvelopeHeader.decode envelopeBytes true true with
    | .error _ => false
    | .ok hdr =>
      if hdr.zk != expectZk then
        false
      else if hdr.innerVkDigest64.toBytes != vkDigest.hash then
        false
      else if hdr.claimDigest64.toBytes != statementDigest.hash then
        false
      else
        match decodeWhirTargetsWords envelopeBytes whirHeaderLen hdr.numCols with
        | .error _ => false
        | .ok targetWords =>
          let params := prodWhirParamsForPreset hdr.zk hdr.preset
          if hdr.logN != params.logNumRows || hdr.numCols != params.numCols ||
              hdr.queryPowBits != params.queryPowBits then
            false
          else
            let evalPoint := (deriveWhirEvalPointWords hdr).map wordsToExt5
            let targets := targetWords.map wordsToExt5
            let proofOff := whirHeaderLen + hdr.numCols * 40
            let whirBody := envelopeBytes.extract proofOff envelopeBytes.size
            Cryptix.CertiWHIR.verifyMulti params evalPoint targets whirBody

/-- Explicit, pluggable, fail-closed proof verifier interface for programmable `ZoneTransitionFn`
    transitions (`docs/0.7-ixns-plan.md` §6.2). Every hook defaults to strict rejection! -/
structure TransitionProofVerifier where
  verifyEvalClaimStark : Address → Address → ByteArray → Bool := fun _ _ _ => false
  verifyCertiWhirF904  : Address → Address → ByteArray → Bool := fun _ _ _ => false
  verifyCertiWhirF905  : Address → Address → ByteArray → Bool := fun _ _ _ => false
  evalLocalBounded     : Address → Nat → TransitionCtx → Address → Address → ByteArray → Option Bool :=
    fun _ _ _ _ _ _ => none

/-- Unconditionally fail-closed verifier rejecting ALL succinct proofs and ALL local executions. -/
def failClosedTransitionProofVerifier : TransitionProofVerifier := {}

/-- Production default fail-closed `TransitionProofVerifier`:
    - `certiWhirF904` & `certiWhirF905` run real `verifyCertiWhirBoundEnvelope`
      (`Ix.Cert.V7.WhirEnvelopeHeader.decode` + `Cryptix.CertiWHIR.verifyMulti`)!
    - `evalClaimStark` fails closed unless an explicit verified STARK backend hook is supplied.
    - `evalLocalBounded` fails closed (`none`) unless an explicit `.in.*` local registry is supplied. -/
def defaultTransitionProofVerifier
    (evalClaimVerifier : Address → Address → ByteArray → Bool := fun _ _ _ => false)
    (localFnRegistry : List (Address × ZoneTransitionFn) := []) :
    TransitionProofVerifier where
  verifyEvalClaimStark := evalClaimVerifier
  verifyCertiWhirF904  := verifyCertiWhirBoundEnvelope false
  verifyCertiWhirF905  := verifyCertiWhirBoundEnvelope true
  evalLocalBounded     := fun fnAddr maxFuel ctx oldState newState witness =>
    if maxFuel == 0 then none
    else
      match localFnRegistry.find? (fun p => p.1 == fnAddr) with
      | none => none
      | some (_, fn) => some (fn ctx oldState newState witness)

/-! ## 2. Structured Fail-Closed Transition Errors & Proposed Zone Mutations -/

inductive TransitionError where
  | expectedCustomPolicy (prefix_ : NsName)
  | transitionFnMismatch (expected actual : Address)
  | malformedAddress (field : String)
  | delegationAuthError (err : AuthError)
  | forgedParentZoneAid (expected actual : Address)
  | forgedParentEpoch (expected actual : UInt64)
  | forgedParentCheckpointAddr (expected actual : Address)
  | forgedForcedQueueRoot (expected actual : Option Address)
  | zonePrefixMismatch (expected actual : NsName)
  | oldStateMismatch (expected actual : Address)
  | newStateMismatch (expected actual : Address)
  | ancestorPredicateWeakened (ancestorPred proposedPred : SubtreePredicate)
  | inheritedPredicateViolation (pred : SubtreePredicate) (claim : ClaimKindSummary)
  | prefixOutOfScope (zonePrefix target : NsName)
  | anonymousRootMutationBlocked
  | reservedLocalPrefixGlobal (name : NsName)
  | unverifiedClaimKind (proofAddr : Address) (claimed : ClaimKindSummary)
  | subDelegationDisallowed (prefix_ : NsName)
  | delegationTtlExceedsMax (allowedMax requested : UInt64)
  | protectedGovernanceOverrideBlocked (prefix_ : NsName)
  | localProofModeDisallowedOutsideIn (prefix_ : NsName)
  | invalidFuelBound (maxFuel fuelUsed : Nat)
  | witnessHashMismatch (expected actual : Address)
  | proofModeMismatch (expected : TransitionProofMode)
  | emptyProofPayload
  | invalidTransitionProof (mode : TransitionProofMode)
  | localTransitionReturnedFalse
  | localEvaluatorUnavailable
  | wireEncodingError (reason : String)
  deriving BEq, Repr, Inhabited

/-- One proposed state-delta mutation inside a programmable child zone transition. -/
inductive ProposedZoneMutation where
  | bind (name : NsName) (proofAddr : Address) (claimKind : ClaimKindSummary)
  | unbind (name : NsName)
  | setSubDelegation (claim : IxNSDelegationClaim)
  | revokeSubDelegation (prefix_ : NsName) (revokedAtEpoch : UInt64) (newPolicySeq : UInt64)
  deriving BEq, Repr, Inhabited

namespace ProposedZoneMutation

def targetPrefix : ProposedZoneMutation → NsName
  | .bind nm _ _              => nm
  | .unbind nm                => nm
  | .setSubDelegation c       => c.prefix_
  | .revokeSubDelegation p _ _ => p

end ProposedZoneMutation

/-! ## 3. Core Standalone Transition Security Validators (Clean Targets for Formal Proofs!) -/

/-- Validate that `ctx : TransitionCtx` matches the authoritative parent `EA 07` checkpoint
    (`parentZoneAid`, `parentEpoch`, `parentCheckpointAddr`, `parentForcedQueueRoot`, `zonePrefix`).
    Rejects ANY forged `parentEpoch` or `parentCheckpointAddr` fail-closed! -/
def validateParentBinding (parentCp : EpochCheckpointV1) (expectedZonePrefix : IxNsName)
    (ctx : TransitionCtx) (forcedQueueOverride? : Option Address := none) :
    Except TransitionError Unit :=
  match parentCp.address with
  | .error e => .error (.wireEncodingError e)
  | .ok authParentCpAddr =>
    if ctx.parentZoneAid != parentCp.zoneAid then
      .error (.forgedParentZoneAid parentCp.zoneAid ctx.parentZoneAid)
    else if ctx.parentEpoch != parentCp.epochSeq then
      .error (.forgedParentEpoch parentCp.epochSeq ctx.parentEpoch)
    else if ctx.parentCheckpointAddr != authParentCpAddr then
      .error (.forgedParentCheckpointAddr authParentCpAddr ctx.parentCheckpointAddr)
    else
      let expectedFq := expectedForcedQueueRoot parentCp forcedQueueOverride?
      if ctx.parentForcedQueueRoot != expectedFq then
        .error (.forgedForcedQueueRoot expectedFq ctx.parentForcedQueueRoot)
      else if ctx.zonePrefix != expectedZonePrefix then
        .error (.zonePrefixMismatch expectedZonePrefix ctx.zonePrefix)
      else
        .ok ()

/-- Validate that EVERY covering ancestor delegation in `ancestors` monotonically subsumes BOTH
    `ctx.inheritedPredicate` AND `deleg.covenant.subtreePredicate`, and that `ctx.inheritedPredicate`
    subsumes `deleg.covenant.subtreePredicate`. -/
def validateAncestorMonotonicity (ancestors : List IxNSDelegationClaim)
    (deleg : IxNSDelegationClaim) (ctxPred : SubtreePredicate) : Except TransitionError Unit :=
  let rec go : List IxNSDelegationClaim → Except TransitionError Unit
    | [] =>
      if !ctxPred.subsumes deleg.covenant.subtreePredicate then
        .error (.ancestorPredicateWeakened ctxPred deleg.covenant.subtreePredicate)
      else
        .ok ()
    | anc :: rest =>
      if anc.prefix_.isPrefixOf deleg.prefix_ then
        if !anc.covenant.subtreePredicate.subsumes ctxPred then
          .error (.ancestorPredicateWeakened anc.covenant.subtreePredicate ctxPred)
        else if !anc.covenant.subtreePredicate.subsumes deleg.covenant.subtreePredicate then
          .error (.ancestorPredicateWeakened anc.covenant.subtreePredicate deleg.covenant.subtreePredicate)
        else
          go rest
      else
        go rest
  go ancestors

/-- Validate that `evidence.proofEnvelope` matches `expectedMode` AND verifies fail-closed under
    `verifier`:
    - `.localFuelBounded maxFuel`: STRICTLY rejected unless `isLocalOverlay && zonePrefix.isLocalIn
      && evidence.ctx.zonePrefix.isLocalIn`! Enforces `0 < maxFuel`, `fuelUsed ≤ maxFuel`,
      `Address.b2m16Pure witnessBytes == evidence.witnessHash`, and `evalLocalBounded = some true`!
    - `.evalClaimStark vk`, `.certiWhirF904 vk`, `.certiWhirF905 vk`: rejects empty/mismatched
      proof payloads and requires `verifier.verify... vk stmtDigest proofBytes = true`! -/
def verifyProofModeAndEnvelope (expectedMode : TransitionProofMode)
    (isLocalOverlay : Bool) (zonePrefix : IxNsName)
    (evidence : ZoneTransitionEvidence) (verifier : TransitionProofVerifier) :
    Except TransitionError Unit :=
  match expectedMode with
  | .localFuelBounded maxFuel =>
    if !isLocalOverlay || !zonePrefix.isLocalIn || !evidence.ctx.zonePrefix.isLocalIn then
      .error (.localProofModeDisallowedOutsideIn zonePrefix)
    else
      match evidence.proofEnvelope with
      | .localExecutionTrace witnessBytes fuelUsed =>
        if maxFuel == 0 || fuelUsed > maxFuel then
          .error (.invalidFuelBound maxFuel fuelUsed)
        else
          let actualWitHash := Address.b2m16Pure witnessBytes
          if actualWitHash != evidence.witnessHash then
            .error (.witnessHashMismatch evidence.witnessHash actualWitHash)
          else
            match verifier.evalLocalBounded evidence.fnAddr maxFuel evidence.ctx
                evidence.oldState evidence.newState witnessBytes with
            | some true  => .ok ()
            | some false => .error .localTransitionReturnedFalse
            | none       => .error .localEvaluatorUnavailable
      | _ => .error (.proofModeMismatch expectedMode)
  | .evalClaimStark vkDigest =>
    if vkDigest.hash.size != 64 then
      .error (.malformedAddress "vkDigest")
    else
      match evidence.proofEnvelope with
      | .evalClaimStark proofBytes =>
        if proofBytes.isEmpty then
          .error .emptyProofPayload
        else
          match evidence.statementDigest with
          | .error e => .error (.wireEncodingError e)
          | .ok stmtDig =>
            if verifier.verifyEvalClaimStark vkDigest stmtDig proofBytes then
              .ok ()
            else
              .error (.invalidTransitionProof expectedMode)
      | _ => .error (.proofModeMismatch expectedMode)
  | .certiWhirF904 vkDigest =>
    if vkDigest.hash.size != 64 then
      .error (.malformedAddress "vkDigest")
    else
      match evidence.proofEnvelope with
      | .certiWhirF904 envBytes =>
        if envBytes.isEmpty then
          .error .emptyProofPayload
        else
          match evidence.statementDigest with
          | .error e => .error (.wireEncodingError e)
          | .ok stmtDig =>
            if verifier.verifyCertiWhirF904 vkDigest stmtDig envBytes then
              .ok ()
            else
              .error (.invalidTransitionProof expectedMode)
      | _ => .error (.proofModeMismatch expectedMode)
  | .certiWhirF905 vkDigest =>
    if vkDigest.hash.size != 64 then
      .error (.malformedAddress "vkDigest")
    else
      match evidence.proofEnvelope with
      | .certiWhirF905 envBytes =>
        if envBytes.isEmpty then
          .error .emptyProofPayload
        else
          match evidence.statementDigest with
          | .error e => .error (.wireEncodingError e)
          | .ok stmtDig =>
            if verifier.verifyCertiWhirF905 vkDigest stmtDig envBytes then
              .ok ()
            else
              .error (.invalidTransitionProof expectedMode)
      | _ => .error (.proofModeMismatch expectedMode)

/-- Check that every covering ancestor delegation in `ancestors` allows `claim` under its
    `SubtreePredicate`. -/
def checkAncestorsSatisfiedBy (ancestors : List IxNSDelegationClaim) (zonePrefix : IxNsName)
    (claim : ClaimKindSummary) : Except TransitionError Unit :=
  let rec go : List IxNSDelegationClaim → Except TransitionError Unit
    | [] => .ok ()
    | anc :: rest =>
      if anc.prefix_.isPrefixOf zonePrefix then
        if anc.covenant.subtreePredicate.satisfiedBy claim then go rest
        else .error (.inheritedPredicateViolation anc.covenant.subtreePredicate claim)
      else go rest
  go ancestors

/-- Check that every covering ancestor delegation in `ancestors` subsumes `subPred`. -/
def checkAncestorsSubsume (ancestors : List IxNSDelegationClaim) (zonePrefix : IxNsName)
    (subPred : SubtreePredicate) : Except TransitionError Unit :=
  let rec go : List IxNSDelegationClaim → Except TransitionError Unit
    | [] => .ok ()
    | anc :: rest =>
      if anc.prefix_.isPrefixOf zonePrefix then
        if anc.covenant.subtreePredicate.subsumes subPred then go rest
        else .error (.ancestorPredicateWeakened anc.covenant.subtreePredicate subPred)
      else go rest
  go ancestors

/-- Check whether `target` falls under any existing protected sub-delegation (`.governanceClawback`
    or `.irrevocable`) inside the child zone — custom `ZoneTransitionFn`s can NEVER override
    `.governanceClawback` / `.irrevocable` rules! -/
def checkNotProtectedSubDelegation (existingSubDelegations : List IxNSDelegationClaim)
    (zoneAid : Address) (target : NsName) : Except TransitionError Unit :=
  match existingSubDelegations.find? (fun d =>
      d.prefix_.isPrefixOf target &&
      (d.covenant.governanceMode.isProtected || !d.covenant.allowLocalTombstone) &&
      (d.delegateAid != zoneAid || d.prefix_ == target)) with
  | none => .ok ()
  | some d => .error (.protectedGovernanceOverrideBlocked d.prefix_)

/-- Validate one proposed state-delta mutation inside a programmable `.custom` child zone:
    - Enforces strict `E8 21` prefix confinement (`deleg.prefix_.isPrefixOf target`).
    - Blocks anonymous root `.` mutations and global `.in.*` leakage.
    - Blocks overriding `.governanceClawback` / `.irrevocable` sub-delegations.
    - Enforces `verifyClaimKind` AND ancestor/inherited/zone `SubtreePredicate`s on `.bind`.
    - Enforces `allowSubDelegation`, ancestor/inherited/zone `SubtreePredicate` monotonicity,
      `maxTtlEpochs`, and `.localFuelBounded` restriction on `.setSubDelegation`. -/
def validateProposedMutation
    (ancestors : List IxNSDelegationClaim)
    (deleg : IxNSDelegationClaim)
    (existingSubDelegations : List IxNSDelegationClaim)
    (ctxPred : SubtreePredicate)
    (isLocalOverlay : Bool)
    (verifyClaimKind : ClaimKindVerifier)
    (m : ProposedZoneMutation) : Except TransitionError Unit :=
  let tgt := m.targetPrefix
  if tgt.isAnonymous then
    .error .anonymousRootMutationBlocked
  else if !deleg.prefix_.isPrefixOf tgt then
    .error (.prefixOutOfScope deleg.prefix_ tgt)
  else if !isLocalOverlay && tgt.isLocalIn then
    .error (.reservedLocalPrefixGlobal tgt)
  else
    match m with
    | .bind nm proofAddr ck =>
      if proofAddr.hash.size != 64 then
        .error (.malformedAddress "proofAddr")
      else
        match checkNotProtectedSubDelegation existingSubDelegations deleg.delegateAid nm with
        | .error e => .error e
        | .ok () =>
          if !verifyClaimKind proofAddr ck then
            .error (.unverifiedClaimKind proofAddr ck)
          else if !ctxPred.satisfiedBy ck then
            .error (.inheritedPredicateViolation ctxPred ck)
          else if !deleg.covenant.subtreePredicate.satisfiedBy ck then
            .error (.inheritedPredicateViolation deleg.covenant.subtreePredicate ck)
          else
            checkAncestorsSatisfiedBy ancestors deleg.prefix_ ck
    | .unbind nm =>
      if deleg.covenant.governanceMode.isProtected || !deleg.covenant.allowLocalTombstone then
        .error (.protectedGovernanceOverrideBlocked nm)
      else
        checkNotProtectedSubDelegation existingSubDelegations deleg.delegateAid nm
    | .setSubDelegation sub =>
      if sub.prefix_ == deleg.prefix_ then
        -- Custom child zone cannot overwrite its own parent-issued delegation/governance covenant!
        .error (.protectedGovernanceOverrideBlocked sub.prefix_)
      else if sub.parentAid != deleg.delegateAid then
        .error (.forgedParentZoneAid deleg.delegateAid sub.parentAid)
      else if sub.covenant.governanceMode.isProtected && sub.covenant.allowLocalTombstone then
        .error (.protectedGovernanceOverrideBlocked sub.prefix_)
      else if sub.pendingClawback.isSome then
        .error (.protectedGovernanceOverrideBlocked sub.prefix_)
      else if !deleg.covenant.allowSubDelegation ||
              ancestors.any (fun a => a.prefix_.isPrefixOf deleg.prefix_ && !a.covenant.allowSubDelegation) then
        .error (.subDelegationDisallowed deleg.prefix_)
      else
        match checkNotProtectedSubDelegation existingSubDelegations deleg.delegateAid sub.prefix_ with
        | .error e => .error e
        | .ok () =>
          if !ctxPred.subsumes sub.covenant.subtreePredicate then
            .error (.ancestorPredicateWeakened ctxPred sub.covenant.subtreePredicate)
          else if !deleg.covenant.subtreePredicate.subsumes sub.covenant.subtreePredicate then
            .error (.ancestorPredicateWeakened deleg.covenant.subtreePredicate sub.covenant.subtreePredicate)
          else
            match checkAncestorsSubsume ancestors deleg.prefix_ sub.covenant.subtreePredicate with
            | .error e => .error e
            | .ok () =>
              match validateTransitionPolicyCovenant isLocalOverlay sub.prefix_ sub.covenant.transitionPolicy with
              | .error _ => .error (.localProofModeDisallowedOutsideIn sub.prefix_)
              | .ok () =>
                let badRange : Bool := match sub.validUntil with
                  | some vu => decide (vu < sub.validFrom)
                  | none => false
                if badRange then
                  .error (.delegationTtlExceedsMax 0 sub.validFrom)
                else
                  match deleg.covenant.maxTtlEpochs with
                  | none => .ok ()
                  | some maxTtl =>
                    match sub.validUntil with
                    | none => .error (.delegationTtlExceedsMax maxTtl 0)
                    | some vu =>
                      if vu.toNat > sub.validFrom.toNat + maxTtl.toNat then
                        .error (.delegationTtlExceedsMax maxTtl vu)
                      else
                        .ok ()
    | .revokeSubDelegation pfx _ _ =>
      if pfx == deleg.prefix_ then
        .error (.protectedGovernanceOverrideBlocked pfx)
      else
        checkNotProtectedSubDelegation existingSubDelegations deleg.delegateAid pfx

/-- Validate an entire list of proposed zone mutations in order. -/
def validateProposedMutations
    (ancestors : List IxNSDelegationClaim)
    (deleg : IxNSDelegationClaim)
    (existingSubDelegations : List IxNSDelegationClaim)
    (ctxPred : SubtreePredicate)
    (isLocalOverlay : Bool)
    (verifyClaimKind : ClaimKindVerifier) :
    List ProposedZoneMutation → Except TransitionError Unit
  | [] => .ok ()
  | m :: rest =>
    match validateProposedMutation ancestors deleg existingSubDelegations ctxPred isLocalOverlay
        verifyClaimKind m with
    | .error e => .error e
    | .ok () =>
      validateProposedMutations ancestors deleg existingSubDelegations ctxPred isLocalOverlay
        verifyClaimKind rest

/-- **Master Fail-Closed Programmable Zone Transition Validator (`docs/0.7-ixns-plan.md` §§1.2, 6.2):**
    Checks ALL five ex-ante security boundaries in strict fail-closed order:
    1. Custom policy & `fnAddr` match + 64-byte address widths + active non-revoked delegation at `parentCp.epochSeq`.
    2. Parent-epoch & parent-checkpoint binding (`parentZoneAid`, `parentEpoch`, `parentCheckpointAddr`,
       `parentForcedQueueRoot`, `zonePrefix` against authoritative parent `EA 07`).
    3. State linkage (`evidence.oldState == expectedOldState`).
    4. Ancestor `SubtreePredicate` monotonicity (`anc ⪯ ctx.inheritedPredicate ⪯ deleg.pred`) AND
       full per-mutation checks (prefix confinement, `verifyClaimKind`, ancestor/inherited predicates,
       `.governanceClawback` / `.irrevocable` protection).
    5. Succinct `EvalClaim` / `CertiWHIR` (`F9 04`/`F9 05`) proof verification (or `.in.*`-only
       fuel-bounded local execution) via `verifyProofModeAndEnvelope`! -/
def validateCustomTransition
    (parentCp : EpochCheckpointV1)
    (ancestors : List IxNSDelegationClaim)
    (deleg : IxNSDelegationClaim)
    (existingSubDelegations : List IxNSDelegationClaim)
    (expectedOldState : Address)
    (evidence : ZoneTransitionEvidence)
    (mutations : List ProposedZoneMutation)
    (isLocalOverlay : Bool)
    (verifier : TransitionProofVerifier)
    (verifyClaimKind : ClaimKindVerifier)
    (forcedQueueOverride? : Option Address := none) :
    Except TransitionError Unit :=
  match deleg.covenant.transitionPolicy with
  | .builtinAuth => .error (.expectedCustomPolicy deleg.prefix_)
  | .custom expectedFnAddr expectedMode =>
    if evidence.fnAddr.hash.size != 64 then
      .error (.malformedAddress "fnAddr")
    else if evidence.oldState.hash.size != 64 then
      .error (.malformedAddress "oldState")
    else if evidence.newState.hash.size != 64 then
      .error (.malformedAddress "newState")
    else if evidence.witnessHash.hash.size != 64 then
      .error (.malformedAddress "witnessHash")
    else if evidence.fnAddr != expectedFnAddr then
      .error (.transitionFnMismatch expectedFnAddr evidence.fnAddr)
    else if parentCp.zoneAid != deleg.parentAid then
      .error (.forgedParentZoneAid deleg.parentAid parentCp.zoneAid)
    else
      match validateDelegationWrite deleg deleg.prefix_ parentCp.epochSeq with
      | .error e => .error (.delegationAuthError e)
      | .ok () =>
        match validateParentBinding parentCp deleg.prefix_ evidence.ctx forcedQueueOverride? with
        | .error e => .error e
        | .ok () =>
          if evidence.oldState != expectedOldState then
            .error (.oldStateMismatch expectedOldState evidence.oldState)
          else
            match validateAncestorMonotonicity ancestors deleg evidence.ctx.inheritedPredicate with
            | .error e => .error e
            | .ok () =>
              match validateProposedMutations ancestors deleg existingSubDelegations
                  evidence.ctx.inheritedPredicate isLocalOverlay verifyClaimKind mutations with
              | .error e => .error e
              | .ok () =>
                verifyProofModeAndEnvelope expectedMode isLocalOverlay deleg.prefix_ evidence verifier

/-- **Blind `O(1)` Notary / Valus Sequencing Validator (`verifyBlindNotaryTransition`):**
    Verifies a programmable zone transition `(expectedOldState → expectedNewState)` completely
    **blind to child state internals** (matching the exact `Valus` sequencing/timing/DA contract!):
    1. Checks `policy = .custom expectedFnAddr expectedMode` and `evidence.fnAddr == expectedFnAddr`.
    2. Checks 64-byte widths and exact `oldState → newState` linkage.
    3. Checks authoritative parent `EA 07` binding (`parentZoneAid`, monotonic `parentEpoch`,
       `parentCheckpointAddr`, `parentForcedQueueRoot`, `zonePrefix`).
    4. Checks ancestor `inheritedPredicate` monotonicity (`boundInheritedPred.subsumes evidence.ctx.inheritedPredicate`).
    5. Runs `verifyProofModeAndEnvelope` (`O(1)` `EvalClaim`/`CertiWHIR` proof or `.in.*`-only local trace)! -/
def verifyBlindNotaryTransition
    (parentCp : EpochCheckpointV1)
    (expectedParentZoneAid : Address)
    (zonePrefix : IxNsName)
    (boundInheritedPred : SubtreePredicate)
    (policy : TransitionPolicy)
    (isLocalOverlay : Bool)
    (expectedOldState expectedNewState : Address)
    (evidence : ZoneTransitionEvidence)
    (verifier : TransitionProofVerifier)
    (forcedQueueOverride? : Option Address := none) :
    Except TransitionError Unit :=
  match policy with
  | .builtinAuth => .error (.expectedCustomPolicy zonePrefix)
  | .custom expectedFnAddr expectedMode =>
    if evidence.fnAddr.hash.size != 64 then
      .error (.malformedAddress "fnAddr")
    else if evidence.oldState.hash.size != 64 then
      .error (.malformedAddress "oldState")
    else if evidence.newState.hash.size != 64 then
      .error (.malformedAddress "newState")
    else if evidence.witnessHash.hash.size != 64 then
      .error (.malformedAddress "witnessHash")
    else if evidence.fnAddr != expectedFnAddr then
      .error (.transitionFnMismatch expectedFnAddr evidence.fnAddr)
    else if parentCp.zoneAid != expectedParentZoneAid then
      .error (.forgedParentZoneAid expectedParentZoneAid parentCp.zoneAid)
    else
      match validateParentBinding parentCp zonePrefix evidence.ctx forcedQueueOverride? with
      | .error e => .error e
      | .ok () =>
        if evidence.oldState != expectedOldState then
          .error (.oldStateMismatch expectedOldState evidence.oldState)
        else if evidence.newState != expectedNewState then
          .error (.newStateMismatch expectedNewState evidence.newState)
        else if !boundInheritedPred.subsumes evidence.ctx.inheritedPredicate then
          .error (.ancestorPredicateWeakened boundInheritedPred evidence.ctx.inheritedPredicate)
        else
          verifyProofModeAndEnvelope expectedMode isLocalOverlay zonePrefix evidence verifier

/-! ## 4. Built-In Pure-Lean Programmable `ZoneTransitionFn` Combinators (ZERO JSON) -/

/-! ### 4.1 `thresholdMultisigFn` ($t$-of-$n$ Distinct-Signer PQ Quorum) -/

/-- Binary witness for `thresholdMultisigFn`: list of committee PQ signatures (ZERO JSON). -/
structure MultisigWitness where
  sigs : List PqSignature
  deriving BEq, Repr, Inhabited

namespace MultisigWitness

def encode (w : MultisigWitness) : Except String ByteArray := do
  let bs ← encList PqSignature.encodeBytes w.sigs
  return ByteArray.mk ([0x51] ++ bs).toArray

def decode (bytes : ByteArray) : Except String MultisigWitness :=
  match bytes.data.toList with
  | 0x51 :: rest =>
    finishDecode "multisigWitness" (do
      let (sigs, r1) ← decList PqSignature.decodeBytes rest
      return ({ sigs }, r1))
  | _ => .error "multisigWitness: invalid tag byte"

end MultisigWitness

/-- Domain-separated transition digest (`DomainTag.ixNsDelegMsg`, sub-tag `0xC5`) signed by
    threshold-multisig committee members. -/
def multisigTransitionDigest (ctx : TransitionCtx) (oldState newState : Address) :
    Except String Address := do
  let ctxBs ← ctx.encodeBytes
  let oldBs ← encAddr64 oldState
  let newBs ← encAddr64 newState
  let payload : List UInt8 := [0xC5] ++ ctxBs ++ oldBs ++ newBs
  return digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

/-- Content-addressed `64 B` `B2M16` `fnAddr` for a `thresholdMultisigFn` policy instance. -/
def thresholdMultisigFnAddr (threshold : Nat) (committee : List Address)
    (requireSovereign : Bool := true) : Except String Address := do
  if threshold ≥ UInt64.size then
    throw "thresholdMultisigFnAddr: threshold exceeds UInt64 max"
  let commBs ← encList encAddr64 committee
  let preimage : List UInt8 :=
    "IXNS-FN-MULTISIG-V1:".toUTF8.data.toList ++
      encU64LE (UInt64.ofNat threshold) ++ encBool requireSovereign ++ commBs
  return Address.b2m16Pure (ByteArray.mk preimage.toArray)

/-- Pure-Lean $t$-of-$n$ PQ quorum `ZoneTransitionFn`:
    - Enforces `0 < threshold ≤ committee.length`.
    - Verifies each signature over `multisigTransitionDigest ctx oldState newState` via `verifyPq`.
    - Rejects non-sovereign algorithms (`F9 22`) when `requireSovereign = true`.
    - Deduplicates signers by `signerKeyAddr` so one compromised committee key CANNOT vote twice! -/
def thresholdMultisigFn (threshold : Nat) (committee : List Address)
    (verifyPq : PqSigVerifier) (requireSovereign : Bool := true) : ZoneTransitionFn :=
  fun ctx oldState newState witnessBytes =>
    if threshold == 0 || threshold > committee.length then
      false
    else
      match MultisigWitness.decode witnessBytes, multisigTransitionDigest ctx oldState newState with
      | .ok w, .ok dig =>
        let validSigners : List Address := w.sigs.foldl (fun acc sig =>
          if committee.contains sig.signerKeyAddr &&
             !acc.contains sig.signerKeyAddr &&
             (!requireSovereign || sig.alg.isSovereignHashOnly) &&
             verifyPq sig.alg sig.signerKeyAddr dig sig.sigBytes then
            sig.signerKeyAddr :: acc
          else acc) []
        decide (validSigners.length ≥ threshold)
      | _, _ => false

/-! ### 4.2 `timelockGovernanceFn` (2-Phase Notice + Delay Using `ctx.parentEpoch`) -/

/-- Binary witness for `timelockGovernanceFn` binding a signed notice epoch and execution sig. -/
structure TimelockGovWitness where
  proposalDigest : Address
  noticeEpoch    : UInt64
  noticeSig      : PqSignature
  execSig        : PqSignature
  deriving BEq, Repr, Inhabited

namespace TimelockGovWitness

def encode (w : TimelockGovWitness) : Except String ByteArray := do
  let pBs ← encAddr64 w.proposalDigest
  let nBs ← w.noticeSig.encodeBytes
  let eBs ← w.execSig.encodeBytes
  return ByteArray.mk ([0x52] ++ pBs ++ encU64LE w.noticeEpoch ++ nBs ++ eBs).toArray

def decode (bytes : ByteArray) : Except String TimelockGovWitness :=
  match bytes.data.toList with
  | 0x52 :: rest =>
    finishDecode "timelockGovWitness" (do
      let (proposalDigest, r1) ← decAddr64 rest
      let (noticeEpoch, r2) ← decU64LE r1
      let (noticeSig, r3) ← PqSignature.decodeBytes r2
      let (execSig, r4) ← PqSignature.decodeBytes r3
      return ({ proposalDigest, noticeEpoch, noticeSig, execSig }, r4))
  | _ => .error "timelockGovWitness: invalid tag byte"

end TimelockGovWitness

/-- Domain-separated notice digest (`DomainTag.ixNsDelegMsg`, sub-tag `0xC6`). -/
def timelockNoticeDigest (parentZoneAid : Address) (zonePrefix : IxNsName)
    (oldState newState proposalDigest : Address) (noticeEpoch : UInt64) :
    Except String Address := do
  let pzBs ← encAddr64 parentZoneAid
  let pfxBs ← zonePrefix.encodeBytes
  let oldBs ← encAddr64 oldState
  let newBs ← encAddr64 newState
  let propBs ← encAddr64 proposalDigest
  let payload : List UInt8 :=
    [0xC6] ++ pzBs ++ pfxBs ++ oldBs ++ newBs ++ propBs ++ encU64LE noticeEpoch
  return digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

/-- Domain-separated execution digest (`DomainTag.ixNsDelegMsg`, sub-tag `0xC7`) binding
    `ctx.parentEpoch` at execution time. -/
def timelockExecDigest (parentZoneAid : Address) (zonePrefix : IxNsName)
    (oldState newState proposalDigest : Address) (noticeEpoch execParentEpoch : UInt64) :
    Except String Address := do
  let pzBs ← encAddr64 parentZoneAid
  let pfxBs ← zonePrefix.encodeBytes
  let oldBs ← encAddr64 oldState
  let newBs ← encAddr64 newState
  let propBs ← encAddr64 proposalDigest
  let payload : List UInt8 :=
    [0xC7] ++ pzBs ++ pfxBs ++ oldBs ++ newBs ++ propBs ++
      encU64LE noticeEpoch ++ encU64LE execParentEpoch
  return digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

/-- Content-addressed `64 B` `B2M16` `fnAddr` for a `timelockGovernanceFn` policy instance. -/
def timelockGovernanceFnAddr (minDelayEpochs : UInt64) (governanceQuorumAid : Address) :
    Except String Address := do
  let gBs ← encAddr64 governanceQuorumAid
  let preimage : List UInt8 :=
    "IXNS-FN-TIMELOCK-V1:".toUTF8.data.toList ++ encU64LE minDelayEpochs ++ gBs
  return Address.b2m16Pure (ByteArray.mk preimage.toArray)

/-- Pure-Lean 2-phase timelocked governance `ZoneTransitionFn` grounded in `ctx.parentEpoch`:
    - Enforces exact unbounded `Nat` timelock delay (`ctx.parentEpoch.toNat ≥ noticeEpoch.toNat + minDelayEpochs.toNat`),
      immune to `UInt64` wraparound!
    - Requires sovereign hash-only (`F9 20`/`F9 21`) signatures from `governanceQuorumAid` on
      BOTH the initial notice AND the mature execution at `ctx.parentEpoch`! -/
def timelockGovernanceFn (minDelayEpochs : UInt64) (governanceQuorumAid : Address)
    (verifyPq : PqSigVerifier) : ZoneTransitionFn :=
  fun ctx oldState newState witnessBytes =>
    match TimelockGovWitness.decode witnessBytes with
    | .error _ => false
    | .ok w =>
      if ctx.parentEpoch.toNat < w.noticeEpoch.toNat + minDelayEpochs.toNat then
        false
      else if !w.noticeSig.alg.isSovereignHashOnly || !w.execSig.alg.isSovereignHashOnly then
        false
      else if w.noticeSig.signerKeyAddr != governanceQuorumAid ||
              w.execSig.signerKeyAddr != governanceQuorumAid then
        false
      else
        match timelockNoticeDigest ctx.parentZoneAid ctx.zonePrefix oldState newState w.proposalDigest w.noticeEpoch,
              timelockExecDigest ctx.parentZoneAid ctx.zonePrefix oldState newState w.proposalDigest w.noticeEpoch ctx.parentEpoch with
        | .ok nDig, .ok eDig =>
          verifyPq w.noticeSig.alg governanceQuorumAid nDig w.noticeSig.sigBytes &&
          verifyPq w.execSig.alg governanceQuorumAid eDig w.execSig.sigBytes
        | _, _ => false

/-! ### 4.3 `proofGatedMergeFn` (Valid 0-Sorry `CheckClaim` / `ElabClaimV2` State Merge) -/

private def encBindingPair (p : NsName × Address) : Except String (List UInt8) := do
  let nBs ← p.1.encodeBytes
  let aBs ← encAddr64 p.2
  return nBs ++ aBs

private def decBindingPair (bs : List UInt8) : Option ((NsName × Address) × List UInt8) := do
  let (nm, r1) ← NsName.decodeBytes bs
  let (addr, r2) ← decAddr64 r1
  return ((nm, addr), r2)

private def encTypedEntry (e : NsName × Address × ClaimKindSummary) : Except String (List UInt8) := do
  let nBs ← e.1.encodeBytes
  let aBs ← encAddr64 e.2.1
  let kBs ← e.2.2.encodeBytes
  return nBs ++ aBs ++ kBs

private def decTypedEntry (bs : List UInt8) :
    Option ((NsName × Address × ClaimKindSummary) × List UInt8) := do
  let (nm, r1) ← NsName.decodeBytes bs
  let (addr, r2) ← decAddr64 r1
  let (ck, r3) ← ClaimKindSummary.decodeBytes r2
  return ((nm, addr, ck), r3)

private def buildTrieFromBindings : List (NsName × Address) → Except String NsTrie
  | [] => .ok NsTrie.empty
  | (nm, addr) :: rest => do
    let t ← buildTrieFromBindings rest
    t.insert nm addr

/-- Binary witness for `proofGatedMergeFn` linking `oldState → newState` over the 512-bit `H-CBPT`. -/
structure ProofGatedMergeWitness where
  baseBindings : List (NsName × Address)
  addedEntries : List (NsName × Address × ClaimKindSummary)
  deriving BEq, Repr, Inhabited

namespace ProofGatedMergeWitness

def encode (w : ProofGatedMergeWitness) : Except String ByteArray := do
  let bBs ← encList encBindingPair w.baseBindings
  let aBs ← encList encTypedEntry w.addedEntries
  return ByteArray.mk ([0x53] ++ bBs ++ aBs).toArray

def decode (bytes : ByteArray) : Except String ProofGatedMergeWitness :=
  match bytes.data.toList with
  | 0x53 :: rest =>
    finishDecode "proofGatedMergeWitness" (do
      let (baseBindings, r1) ← decList decBindingPair rest
      let (addedEntries, r2) ← decList decTypedEntry r1
      return ({ baseBindings, addedEntries }, r2))
  | _ => .error "proofGatedMergeWitness: invalid tag byte"

end ProofGatedMergeWitness

/-- Content-addressed `64 B` `B2M16` `fnAddr` for a `proofGatedMergeFn` policy instance. -/
def proofGatedMergeFnAddr (minSecurity : SecurityLevel := .qrom128HashOnly)
    (requireUncond : Bool := true) : Address :=
  let preimage : List UInt8 :=
    "IXNS-FN-PROOF-MERGE-V1:".toUTF8.data.toList ++
      [encSecurityLevel minSecurity] ++ encBool requireUncond
  Address.b2m16Pure (ByteArray.mk preimage.toArray)

/-- True iff `ck` is a valid 0-sorry `CheckClaim` (meeting `minSecurity` & `requireUncond`)
    or 0-sorry `ElabClaimV2`. -/
def isZeroSorryVerifiedClaim (minSecurity : SecurityLevel) (requireUncond : Bool)
    (ck : ClaimKindSummary) : Bool :=
  match ck with
  | .checkClaim true unc sec =>
    (!requireUncond || unc) &&
    decide (securityLevelRank sec ≥ securityLevelRank minSecurity) &&
    sec.isProductionAllowed
  | .elabClaimV2 true => true
  | _ => false

/-- Pure-Lean proof-gated merge `ZoneTransitionFn`:
    - Reconstructs `oldTrie` from `baseBindings` and enforces `oldTrie.rootAddress == oldState`.
    - Requires non-empty `addedEntries`, each strictly confined to `ctx.zonePrefix`, verified via
      `verifyClaimKind`, carrying a 0-sorry `CheckClaim` or `ElabClaimV2`, AND satisfying
      `ctx.inheritedPredicate`!
    - Inserts all `addedEntries` into `oldTrie` and enforces `newTrie.rootAddress == newState`! -/
def proofGatedMergeFn (verifyClaimKind : ClaimKindVerifier)
    (minSecurity : SecurityLevel := .qrom128HashOnly)
    (requireUncond : Bool := true) : ZoneTransitionFn :=
  fun ctx oldState newState witnessBytes =>
    match ProofGatedMergeWitness.decode witnessBytes with
    | .error _ => false
    | .ok w =>
      if w.addedEntries.isEmpty then
        false
      else
        match buildTrieFromBindings w.baseBindings with
        | .error _ => false
        | .ok oldTrie =>
          if oldTrie.rootAddress != oldState then
            false
          else
            let step : Except Unit NsTrie :=
              w.addedEntries.foldlM (fun t (nm, proofAddr, ck) =>
                if nm.isAnonymous || !ctx.zonePrefix.isPrefixOf nm then
                  .error ()
                else if !verifyClaimKind proofAddr ck then
                  .error ()
                else if !isZeroSorryVerifiedClaim minSecurity requireUncond ck then
                  .error ()
                else if !ctx.inheritedPredicate.satisfiedBy ck then
                  .error ()
                else
                  match t.insert nm proofAddr with
                  | .ok t' => .ok t'
                  | .error _ => .error ()) oldTrie
            match step with
            | .ok newTrie => newTrie.rootAddress == newState
            | .error _ => false

/-! ### 4.4 `monotoneSubtreeFn` (Append-Only Release Registry over `H-CBPT`) -/

/-- Binary witness for `monotoneSubtreeFn` proving strict append-only growth of the release trie. -/
structure MonotoneSubtreeWitness where
  baseBindings : List (NsName × Address)
  newBindings  : List (NsName × Address × ClaimKindSummary)
  deriving BEq, Repr, Inhabited

namespace MonotoneSubtreeWitness

def encode (w : MonotoneSubtreeWitness) : Except String ByteArray := do
  let bBs ← encList encBindingPair w.baseBindings
  let nBs ← encList encTypedEntry w.newBindings
  return ByteArray.mk ([0x54] ++ bBs ++ nBs).toArray

def decode (bytes : ByteArray) : Except String MonotoneSubtreeWitness :=
  match bytes.data.toList with
  | 0x54 :: rest =>
    finishDecode "monotoneSubtreeWitness" (do
      let (baseBindings, r1) ← decList decBindingPair rest
      let (newBindings, r2) ← decList decTypedEntry r1
      return ({ baseBindings, newBindings }, r2))
  | _ => .error "monotoneSubtreeWitness: invalid tag byte"

end MonotoneSubtreeWitness

/-- Content-addressed `64 B` `B2M16` `fnAddr` for a `monotoneSubtreeFn` policy instance. -/
def monotoneSubtreeFnAddr (requiredPredicate : SubtreePredicate := .any) : Except String Address := do
  let pBs ← requiredPredicate.encodeBytes
  let preimage : List UInt8 := "IXNS-FN-MONOTONE-SUBTREE-V1:".toUTF8.data.toList ++ pBs
  return Address.b2m16Pure (ByteArray.mk preimage.toArray)

/-- Pure-Lean append-only release-registry `ZoneTransitionFn`:
    - Reconstructs `oldTrie` from `baseBindings` and enforces `oldTrie.rootAddress == oldState`.
    - Requires non-empty `newBindings`, each strictly confined to `ctx.zonePrefix`, absent from
      `oldTrie` AND unique within `newBindings` (NEVER overwrites or deletes any prior release!),
      verified via `verifyClaimKind`, and satisfying BOTH `ctx.inheritedPredicate` and
      `requiredPredicate`!
    - Enforces `newTrie.rootAddress == newState`! -/
def monotoneSubtreeFn (verifyClaimKind : ClaimKindVerifier)
    (requiredPredicate : SubtreePredicate := .any) : ZoneTransitionFn :=
  fun ctx oldState newState witnessBytes =>
    match MonotoneSubtreeWitness.decode witnessBytes with
    | .error _ => false
    | .ok w =>
      if w.newBindings.isEmpty then
        false
      else
        match buildTrieFromBindings w.baseBindings with
        | .error _ => false
        | .ok oldTrie =>
          if oldTrie.rootAddress != oldState then
            false
          else
            let step : Except Unit NsTrie :=
              w.newBindings.foldlM (fun t (nm, proofAddr, ck) =>
                if nm.isAnonymous || !ctx.zonePrefix.isPrefixOf nm then
                  .error ()
                else if (t.get nm).isSome then
                  -- Append-only monotonicity: overwriting existing or duplicate release forbidden!
                  .error ()
                else if !verifyClaimKind proofAddr ck then
                  .error ()
                else if !ctx.inheritedPredicate.satisfiedBy ck || !requiredPredicate.satisfiedBy ck then
                  .error ()
                else
                  match t.insert nm proofAddr with
                  | .ok t' => .ok t'
                  | .error _ => .error ()) oldTrie
            match step with
            | .ok newTrie => newTrie.rootAddress == newState
            | .error _ => false

end IxDE.IxNS
