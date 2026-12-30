import Ix.Address
import Ix.TagRegistry
import Ix.Version
import Ix.Crypto.Blake2b512
import Ix.Cert.Whir.BoundVerifier
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Auth

/-!
# `IxDE.IxNS.Transition` — Phase-2 Programmable Pure-Lean `ZoneTransitionFn` Verifier & Combinators

Implements fail-closed verification and pure-Lean combinators for **IxNS Phase-2**
(`docs/0.7-ixns-plan.md` §§1.2, 2.1, 6.2):

1. **Pluggable, Fail-Closed `TransitionProofVerifier` Wired onto Real Option D2 v2 `BoundVerifier`:**
   - `failClosedTransitionProofVerifier` rejects ALL succinct proofs and local executions unconditionally.
   - `defaultTransitionProofVerifier` wires `certiWhirF904` and `certiWhirF905` directly onto the real
     pure-Lean zero-FFI **`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`** (`requirePinnedVk := true`,
     compiled `Cryptix.CertiWHIR.WhirVerTables` production Hop-4 schedules), strictly enforcing:
     - non-zero pinned `vkDigest` matching `hdr.innerVkDigest64` (`isPinnedAggrV7Vk64`),
     - canonical domain-separated `transitionWhirClaimsBytes stmtDig` binding `transitionStatementDigest`
       (`fnAddr, ctx, oldState, newState, witnessHash`) to `hdr.claimDigest64` (ZERO cross-transition replay!),
     - strict mode parity (`certiWhirF904` → `hdr.zk = false`, `< 512,000 B`; `certiWhirF905` → `hdr.zk = true`, `< 560,000 B`),
     - fail-closed rejection of retired Protocol `v6` and retired unbound `v1` PCS-only stubs!
   - `evalClaimStark` remains fail-closed (`fun _ _ _ => false`) until the `EvalClaim` STARK circuit lands.
   - Rejects `vkDigest == Address.zero` fail-closed (`P2-4`).
   - `.localFuelBounded` is STRICTLY restricted to `.in.<sub...>` inside a local overlay
     (`isLocalOverlay = true`), unconditionally rejected on bare `.in` and ALL non-`.in.*` zones
     BEFORE any evaluator is consulted (`P2-6`)!
2. **Non-Negotiable Ex-Ante Invariants & Deterministic State-Delta Binding (`P1-1`, `P2-2`):**
   - **Deterministic State Linkage (`P1-1`):** `validateCustomTransition` verifies
     `oldTrie.rootAddress == evidence.oldState`, deterministically validates and applies `mutations`
     sequentially to `(oldTrie, oldSubDelegations)` producing `(expectedNewTrie, expectedNewSubs)`,
     and enforces `expectedNewTrie.rootAddress == evidence.newState`! Passing `mutations := []`
     with a forged/tampered `newState` unconditionally fails closed!
   - **Ancestor Monotonicity:** No `.custom fnAddr` zone can weaken an ancestor's `SubtreePredicate`
     or `maxTtlEpochs` (neither in `ctx.inheritedPredicate`, nor in `deleg.covenant`, nor in
     proposed leaf writes or sub-delegations — e.g. `sorry`-tainted theorems under `.mathlib.*`
     are ALWAYS rejected!).
   - **Prefix Confinement:** Every proposed write, unbind, sub-delegation, or revocation stays strictly
     confined inside the delegated `E8 21` `zonePrefix` (never mutates anonymous root `.` or leaks
     `.in` / `.in.*` globally).
   - **Governance Protection (`P2-2`):** `.custom fnAddr` can NEVER override `.governanceClawback` or
     `.irrevocable` rules, interpose a strict-ancestor delegation above a protected child, violate
     ancestor `maxTtlEpochs` / `deleg.validUntil`, or roll back `policySeq` / move `revokedAtEpoch`
     forward on sub-delegations!
   - **Parent-Epoch & Parent-Checkpoint Binding:** Unconditionally rejects forged `parentZoneAid`,
     `parentEpoch`, `parentCheckpointAddr`, or `parentForcedQueueRoot` not matching the authoritative
     parent `EA 07` checkpoint! (Callers of standalone `validateCustomTransition` MUST supply a
     signature-verified authoritative `parentCp`, as `Notary.submitProgrammableCheckpoint` does via
     DB-verified `parentRow.latestCheckpoint`.)
3. **Four Built-In Pure-Lean `ZoneTransitionFn` Combinators (ZERO JSON, Binary Witnesses):**
   - `thresholdMultisigFn`: $t$-of-$n$ distinct-signer PQ quorum over domain-separated transition digest.
   - `timelockGovernanceFn`: 2-phase notice + exact-`Nat` delay grounded in full `ctx : TransitionCtx`.
   - `proofGatedMergeFn`: 0-sorry `CheckClaim` / `ElabClaimV2` proof-gated `H-CBPT` state merge.
   - `monotoneSubtreeFn`: append-only release registry over `H-CBPT` (forbids overwrite/delete).

Zero JSON, zero Mathlib, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512
open IxDE.IxNS.Wire

/-! ## 1. Pluggable Fail-Closed `TransitionProofVerifier` (`P0-1`: Zero Unbound PCS Path!) -/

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

/-- Domain-separated Option D2 narrow-tiling bus code for IxNS programmable zone transitions
    (`0x49584E53` = ASCII `"IXNS"`, `< Goldilocks.ORDER`, strictly disjoint from Hop 2.5 `1`,
    `.ix.cert` ACC `0x43455254`, and `.ixffi` ACC `0x46464900`). -/
def IXNS_TRANSITION_WHIR_BUS_CODE : UInt64 := 0x49584E53

/-- Encode a 64-byte `transitionStatementDigest` losslessly into the canonical `176 B` `W = 20`
    bincode `Vec<Vec<Val>>` narrow claim row `[IXNS_TRANSITION_WHIR_BUS_CODE, w0..w15, 0, 0, 0]`
    verified by `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`. -/
def transitionWhirClaimsBytes (stmtDig : Address) : Except String ByteArray :=
  Ix.Cert.Whir.BoundVerifier.narrowClaimsBytesOfDigest64 IXNS_TRANSITION_WHIR_BUS_CODE stmtDig.hash

/-- Production pure-Lean zero-FFI Option D2 v2 `CertiWHIR` verifier for programmable IxNS zone
    transitions, delegating directly to `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`
    (`requirePinnedVk := true`, compiled `Cryptix.CertiWHIR.WhirVerTables` production schedules):
    - Rejects malformed or `Address.zero` `vkDigest` and malformed `stmtDig` fail-closed.
    - Encodes `stmtDig = transitionStatementDigest(fnAddr, ctx, oldState, newState, witnessHash)`
      via `transitionWhirClaimsBytes` so `hdr.claimDigest64` cryptographically binds the exact
      transition statement inside the verified Hop-4 STARK circuit (ZERO cross-transition replay!).
    - Strictly enforces `hdr.zk == expectZk` (`certiWhirF904` → `.transparent` `< 512,000 B`,
      `certiWhirF905` → `.zk` `< 560,000 B`) and rejects unbound `v1` stubs and unpinned VKs! -/
def verifyCertiWhirV2Transition (expectZk : Bool) (vkDigest stmtDig : Address)
    (envBytes : ByteArray) : Bool :=
  if vkDigest.hash.size != 64 || vkDigest == Address.zero || stmtDig.hash.size != 64 then
    false
  else
    match transitionWhirClaimsBytes stmtDig with
    | .error _ => false
    | .ok claimsBytes =>
      match Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
          vkDigest.hash claimsBytes envBytes with
      | .error _ => false
      | .ok hdr => hdr.zk == expectZk

/-- Production default `TransitionProofVerifier`:
    - `verifyCertiWhirF904` and `verifyCertiWhirF905` wire directly onto real pure-Lean Option D2 v2
      `Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes` (`requirePinnedVk := true`,
      strict `hdr.zk == expectZk`, strict `< 512,000 B` / `< 560,000 B` caps, exact `vkDigest` +
      `transitionStatementDigest` binding — NEVER calling the retired unbound `v1` PCS path!).
    - `verifyEvalClaimStark` remains unconditionally fail-closed (`fun _ _ _ => false`) until the
      `EvalClaim` STARK circuit lands.
    - `evalLocalBounded` fails closed (`none`) unless an explicit `.in.<sub...>` local registry is supplied.
    - Explicit callbacks may be injected for unit tests and specialized verifier harnesses. -/
def defaultTransitionProofVerifier
    (evalClaimVerifier : Address → Address → ByteArray → Bool := fun _ _ _ => false)
    (certiWhirF904Verifier : Address → Address → ByteArray → Bool := verifyCertiWhirV2Transition false)
    (certiWhirF905Verifier : Address → Address → ByteArray → Bool := verifyCertiWhirV2Transition true)
    (localFnRegistry : List (Address × ZoneTransitionFn) := []) :
    TransitionProofVerifier where
  verifyEvalClaimStark := evalClaimVerifier
  verifyCertiWhirF904  := certiWhirF904Verifier
  verifyCertiWhirF905  := certiWhirF905Verifier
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

/-- Enforce an exact-`Nat` `maxTtlEpochs` bound on `(validFrom, validUntil)` (immune to `UInt64` wraparound). -/
def checkMaxTtlBound (maxTtl : UInt64) (validFrom : UInt64) (validUntil : Option UInt64) :
    Except TransitionError Unit :=
  match validUntil with
  | none => .error (.delegationTtlExceedsMax maxTtl 0)
  | some vu =>
    if vu.toNat > validFrom.toNat + maxTtl.toNat then
      .error (.delegationTtlExceedsMax maxTtl vu)
    else
      .ok ()

/-- Enforce `maxTtlEpochs` monotonicity on a child covenant (`P2-2`): if an ancestor caps
    `maxTtlEpochs := some ancMax`, the child's `(validFrom, validUntil)` MUST fit within `ancMax`
    AND the child's own `maxTtlEpochs` cannot exceed `ancMax` (or be omitted while permitting further
    sub-delegation). -/
def checkMaxTtlMonotonic (ancMax : UInt64) (child : IxNSDelegationClaim) :
    Except TransitionError Unit :=
  match checkMaxTtlBound ancMax child.validFrom child.validUntil with
  | .error e => .error e
  | .ok () =>
    match child.covenant.maxTtlEpochs with
    | some cMax =>
      if cMax > ancMax then .error (.delegationTtlExceedsMax ancMax cMax)
      else .ok ()
    | none =>
      if child.covenant.allowSubDelegation then .error (.delegationTtlExceedsMax ancMax 0)
      else .ok ()

/-- Enforce EVERY covering ancestor's `maxTtlEpochs` cap on `child` (`P2-2`). -/
def checkAncestorsMaxTtl (ancestors : List IxNSDelegationClaim) (zonePrefix : IxNsName)
    (child : IxNSDelegationClaim) : Except TransitionError Unit :=
  let rec go : List IxNSDelegationClaim → Except TransitionError Unit
    | [] => .ok ()
    | anc :: rest =>
      if anc.prefix_.isPrefixOf zonePrefix then
        match anc.covenant.maxTtlEpochs with
        | none => go rest
        | some ancMax =>
          match checkMaxTtlMonotonic ancMax child with
          | .error e => .error e
          | .ok () => go rest
      else go rest
  go ancestors

/-- Validate that EVERY covering ancestor delegation in `ancestors` monotonically subsumes BOTH
    `ctx.inheritedPredicate` AND `deleg.covenant.subtreePredicate`, enforces `maxTtlEpochs`
    monotonicity (`P2-2`), and that `ctx.inheritedPredicate` subsumes `deleg.covenant.subtreePredicate`. -/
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
        else if anc.prefix_ != deleg.prefix_ then
          match anc.covenant.maxTtlEpochs with
          | none => go rest
          | some ancMax =>
            match checkMaxTtlMonotonic ancMax deleg with
            | .error e => .error e
            | .ok () => go rest
        else
          go rest
      else
        go rest
  go ancestors

/-- Validate that `evidence.proofEnvelope` matches `expectedMode` AND verifies fail-closed under
    `verifier`:
    - `.localFuelBounded maxFuel`: STRICTLY rejected unless `isLocalOverlay && zonePrefix.isLocalIn
      && evidence.ctx.zonePrefix.isLocalIn` (rejecting bare `.in` and ALL non-`.in.*` zones, `P2-6`!).
      Enforces `0 < maxFuel`, `fuelUsed ≤ maxFuel`, `Address.b2m16Pure witnessBytes == evidence.witnessHash`,
      and `evalLocalBounded = some true`!
    - `.evalClaimStark vk`, `.certiWhirF904 vk`, `.certiWhirF905 vk`: rejects malformed or zero
      `vkDigest` (`P2-4`), rejects empty/mismatched proof payloads, and requires
      `verifier.verify... vk stmtDigest proofBytes = true`! -/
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
    if vkDigest.hash.size != 64 || vkDigest == Address.zero then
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
    if vkDigest.hash.size != 64 || vkDigest == Address.zero then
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
    if vkDigest.hash.size != 64 || vkDigest == Address.zero then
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

/-- Block inserting a strict-ancestor sub-delegation above an existing protected sub-delegation
    (`.governanceClawback` / `.irrevocable` / non-tombstonable), preventing authority interposition (`P2-2`). -/
def checkNotStrictAncestorOfProtectedSubDelegation (existingSubDelegations : List IxNSDelegationClaim)
    (target : NsName) : Except TransitionError Unit :=
  match existingSubDelegations.find? (fun d =>
      target.isPrefixOf d.prefix_ && target != d.prefix_ &&
      (d.covenant.governanceMode.isProtected || !d.covenant.allowLocalTombstone)) with
  | none => .ok ()
  | some d => .error (.protectedGovernanceOverrideBlocked d.prefix_)

/-- Validate TTL, `validUntil`, and `maxTtlEpochs` bounds on a proposed sub-delegation `sub`
    against `deleg` and every covering ancestor in `ancestors` (`P2-2`). -/
def validateSubDelegationTtlBounds (ancestors : List IxNSDelegationClaim)
    (deleg sub : IxNSDelegationClaim) : Except TransitionError Unit :=
  let badRange : Bool := match sub.validUntil with
    | some vu => decide (vu < sub.validFrom)
    | none => false
  if badRange then
    .error (.delegationTtlExceedsMax 0 sub.validFrom)
  else
    let withinParentUntil : Except TransitionError Unit :=
      match deleg.validUntil with
      | none => .ok ()
      | some dVu =>
        match sub.validUntil with
        | none => .error (.delegationTtlExceedsMax dVu 0)
        | some sVu =>
          if sVu > dVu then .error (.delegationTtlExceedsMax dVu sVu)
          else .ok ()
    match withinParentUntil with
    | .error e => .error e
    | .ok () =>
      let withinDelegMax : Except TransitionError Unit :=
        match deleg.covenant.maxTtlEpochs with
        | none => .ok ()
        | some maxTtl => checkMaxTtlMonotonic maxTtl sub
      match withinDelegMax with
      | .error e => .error e
      | .ok () => checkAncestorsMaxTtl ancestors deleg.prefix_ sub

/-- Validate monotonic `policySeq` and `revokedAtEpoch` when updating an existing sub-delegation (`P2-2`). -/
def validateSubDelegationUpdateMonotonic (existingSubDelegations : List IxNSDelegationClaim)
    (sub : IxNSDelegationClaim) : Except TransitionError Unit :=
  match existingSubDelegations.find? (fun d => d.prefix_ == sub.prefix_) with
  | none => .ok ()
  | some existing =>
    if !(sub.policySeq > existing.policySeq) then
      .error (.delegationAuthError (.policySeqRollback existing.policySeq sub.policySeq))
    else
      match existing.revokedAtEpoch with
      | none => .ok ()
      | some prevRev =>
        match sub.revokedAtEpoch with
        | none => .error (.delegationAuthError (.revocationEpochMovedForward prevRev AUTH_UINT64_MAX))
        | some newRev =>
          if newRev > prevRev then
            .error (.delegationAuthError (.revocationEpochMovedForward prevRev newRev))
          else .ok ()

/-- Validate one proposed state-delta mutation inside a programmable `.custom` child zone:
    - Enforces strict `E8 21` prefix confinement (`deleg.prefix_.isPrefixOf target`).
    - Blocks anonymous root `.` mutations and global `.in` / `.in.*` leakage (`P2-6`).
    - Blocks overriding `.governanceClawback` / `.irrevocable` sub-delegations AND interposing
      strict ancestors above protected sub-delegations (`P2-2`).
    - Enforces `verifyClaimKind` AND ancestor/inherited/zone `SubtreePredicate`s on `.bind`.
    - Enforces `allowSubDelegation`, ancestor/inherited/zone `SubtreePredicate` monotonicity,
      `sub.validUntil ≤ deleg.validUntil`, ancestor & deleg `maxTtlEpochs`, `policySeq`/`revokedAtEpoch`
      monotonicity, and `.localFuelBounded` restriction on `.setSubDelegation` & `.revokeSubDelegation` (`P2-2`). -/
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
  else if !isLocalOverlay && tgt.isReservedLocal then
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
          match checkNotStrictAncestorOfProtectedSubDelegation existingSubDelegations sub.prefix_ with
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
                | .error e => .error (.delegationAuthError e)
                | .ok () =>
                  match validateSubDelegationUpdateMonotonic existingSubDelegations sub with
                  | .error e => .error e
                  | .ok () => validateSubDelegationTtlBounds ancestors deleg sub
    | .revokeSubDelegation pfx revEp newSeq =>
      if pfx == deleg.prefix_ then
        .error (.protectedGovernanceOverrideBlocked pfx)
      else
        match checkNotProtectedSubDelegation existingSubDelegations deleg.delegateAid pfx with
        | .error e => .error e
        | .ok () =>
          match existingSubDelegations.find? (fun d => d.prefix_ == pfx) with
          | none => .error (.delegationAuthError (.delegationNotFound pfx))
          | some existing =>
            if !(newSeq > existing.policySeq) then
              .error (.delegationAuthError (.policySeqRollback existing.policySeq newSeq))
            else
              match existing.revokedAtEpoch with
              | some prevRev =>
                if revEp > prevRev then
                  .error (.delegationAuthError (.revocationEpochMovedForward prevRev revEp))
                else .ok ()
              | none => .ok ()

/-- Deterministically apply one validated `ProposedZoneMutation` to `(trie, subs)` (`P1-1`),
    mirroring Gate `G3` `Auth.applySingleOp` bit-for-bit on both `NsTrie` and `delegations`! -/
def applyProposedMutation (trie : NsTrie) (subs : List IxNSDelegationClaim)
    (m : ProposedZoneMutation) : Except TransitionError (NsTrie × List IxNSDelegationClaim) :=
  match m with
  | .bind nm proofAddr _ =>
    match trie.insert nm proofAddr with
    | .ok trie' => .ok (trie', subs)
    | .error e => .error (.wireEncodingError e)
  | .unbind nm =>
    match trie.get nm with
    | none => .error (.delegationAuthError (.nameNotFound nm))
    | some _ => .ok (trie.delete nm, subs)
  | .setSubDelegation sub =>
    match sub.address with
    | .error e => .error (.wireEncodingError e)
    | .ok subAddr =>
      match trie.insert sub.prefix_ subAddr with
      | .error e => .error (.wireEncodingError e)
      | .ok trie' => .ok (trie', sub :: subs.filter (fun d => d.prefix_ != sub.prefix_))
  | .revokeSubDelegation pfx revEp newSeq =>
    match subs.find? (fun d => d.prefix_ == pfx) with
    | none => .error (.delegationAuthError (.delegationNotFound pfx))
    | some existing =>
      let updated : IxNSDelegationClaim := {
        existing with
        policySeq := newSeq
        revokedAtEpoch := some revEp
      }
      match updated.address with
      | .error e => .error (.wireEncodingError e)
      | .ok updAddr =>
        match trie.insert pfx updAddr with
        | .error e => .error (.wireEncodingError e)
        | .ok trie' => .ok (trie', updated :: subs.filter (fun d => d.prefix_ != pfx))

/-- Sequentially validate AND deterministically apply `mutations` to `(curTrie, curSubs)` (`P1-1`),
    returning `(expectedNewTrie, expectedNewSubs)` bound to every validated mutation! -/
def validateAndApplyProposedMutations
    (ancestors : List IxNSDelegationClaim)
    (deleg : IxNSDelegationClaim)
    (ctxPred : SubtreePredicate)
    (isLocalOverlay : Bool)
    (verifyClaimKind : ClaimKindVerifier)
    (curTrie : NsTrie)
    (curSubs : List IxNSDelegationClaim) :
    List ProposedZoneMutation → Except TransitionError (NsTrie × List IxNSDelegationClaim)
  | [] => .ok (curTrie, curSubs)
  | m :: rest =>
    match validateProposedMutation ancestors deleg curSubs ctxPred isLocalOverlay
        verifyClaimKind m with
    | .error e => .error e
    | .ok () =>
      match applyProposedMutation curTrie curSubs m with
      | .error e => .error e
      | .ok (nextTrie, nextSubs) =>
        validateAndApplyProposedMutations ancestors deleg ctxPred isLocalOverlay
          verifyClaimKind nextTrie nextSubs rest

/-- **Master Fail-Closed Programmable Zone Transition Validator (`docs/0.7-ixns-plan.md` §§1.2, 6.2):**
    Checks ALL five ex-ante security boundaries in strict fail-closed order AND deterministically
    binds `mutations` to `(oldTrie, oldSubDelegations) → (expectedNewTrie, expectedNewSubs)` (`P1-1`):
    1. Custom policy & `fnAddr` match + non-zero 64-byte widths + active delegation at `parentCp.epochSeq`.
    2. Parent-epoch & parent-checkpoint binding (`parentZoneAid`, `parentEpoch`, `parentCheckpointAddr`,
       `parentForcedQueueRoot`, `zonePrefix` against authoritative signature-verified parent `EA 07`).
    3. `oldState` linkage (`oldTrie.rootAddress == evidence.oldState`).
    4. Ancestor `SubtreePredicate` + `maxTtlEpochs` monotonicity (`anc ⪯ ctx.inheritedPredicate ⪯ deleg`),
       sequential validation & deterministic application of `mutations` (`validateAndApplyProposedMutations`),
       AND `newState` linkage (`expectedNewTrie.rootAddress == evidence.newState` — passing `mutations := []`
       with a tampered `newState` unconditionally fails closed!).
    5. Succinct `EvalClaim` / `CertiWHIR` (`F9 04`/`F9 05`) proof verification (fail-closed by default!)
       or `.in.<sub...>`-only fuel-bounded local execution via `verifyProofModeAndEnvelope`! -/
def validateCustomTransition
    (parentCp : EpochCheckpointV1)
    (ancestors : List IxNSDelegationClaim)
    (deleg : IxNSDelegationClaim)
    (oldTrie : NsTrie)
    (oldSubDelegations : List IxNSDelegationClaim)
    (evidence : ZoneTransitionEvidence)
    (mutations : List ProposedZoneMutation)
    (isLocalOverlay : Bool)
    (verifier : TransitionProofVerifier)
    (verifyClaimKind : ClaimKindVerifier)
    (forcedQueueOverride? : Option Address := none) :
    Except TransitionError (NsTrie × List IxNSDelegationClaim) :=
  match deleg.covenant.transitionPolicy with
  | .builtinAuth => .error (.expectedCustomPolicy deleg.prefix_)
  | .custom expectedFnAddr expectedMode =>
    if evidence.fnAddr.hash.size != 64 || evidence.fnAddr == Address.zero then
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
          if oldTrie.rootAddress != evidence.oldState then
            .error (.oldStateMismatch oldTrie.rootAddress evidence.oldState)
          else
            match validateAncestorMonotonicity ancestors deleg evidence.ctx.inheritedPredicate with
            | .error e => .error e
            | .ok () =>
              match validateAndApplyProposedMutations ancestors deleg evidence.ctx.inheritedPredicate
                  isLocalOverlay verifyClaimKind oldTrie oldSubDelegations mutations with
              | .error e => .error e
              | .ok (expectedNewTrie, expectedNewSubs) =>
                if expectedNewTrie.rootAddress != evidence.newState then
                  .error (.newStateMismatch expectedNewTrie.rootAddress evidence.newState)
                else
                  match verifyProofModeAndEnvelope expectedMode isLocalOverlay deleg.prefix_
                      evidence verifier with
                  | .error e => .error e
                  | .ok () => .ok (expectedNewTrie, expectedNewSubs)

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
    if evidence.fnAddr.hash.size != 64 || evidence.fnAddr == Address.zero then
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

/-- Domain-separated notice digest (`DomainTag.ixNsDelegMsg`, sub-tag `0xC6`) binding
    `parentZoneAid`, `zonePrefix`, `inheritedPredicate`, `oldState`, `newState`, `proposalDigest`,
    and `noticeEpoch` (`P2-3`). -/
def timelockNoticeDigest (parentZoneAid : Address) (zonePrefix : IxNsName)
    (inheritedPredicate : SubtreePredicate)
    (oldState newState proposalDigest : Address) (noticeEpoch : UInt64) :
    Except String Address := do
  let pzBs ← encAddr64 parentZoneAid
  let pfxBs ← zonePrefix.encodeBytes
  let predBs ← inheritedPredicate.encodeBytes
  let oldBs ← encAddr64 oldState
  let newBs ← encAddr64 newState
  let propBs ← encAddr64 proposalDigest
  let payload : List UInt8 :=
    [0xC6] ++ pzBs ++ pfxBs ++ predBs ++ oldBs ++ newBs ++ propBs ++ encU64LE noticeEpoch
  return digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

/-- Domain-separated execution digest (`DomainTag.ixNsDelegMsg`, sub-tag `0xC7`) binding the
    COMPLETE `TransitionCtx` (`parentZoneAid`, `parentEpoch`, `parentCheckpointAddr`,
    `parentForcedQueueRoot`, `inheritedPredicate`, `zonePrefix`) at execution time (`P2-3`). -/
def timelockExecDigest (ctx : TransitionCtx)
    (oldState newState proposalDigest : Address) (noticeEpoch : UInt64) :
    Except String Address := do
  let ctxBs ← ctx.encodeBytes
  let oldBs ← encAddr64 oldState
  let newBs ← encAddr64 newState
  let propBs ← encAddr64 proposalDigest
  let payload : List UInt8 :=
    [0xC7] ++ ctxBs ++ oldBs ++ newBs ++ propBs ++ encU64LE noticeEpoch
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
      BOTH the notice (binding `inheritedPredicate`) AND execution (binding the COMPLETE `ctx`,
      including `parentEpoch`, `parentCheckpointAddr`, `parentForcedQueueRoot`, `inheritedPredicate`, `P2-3`).
    - Note: stateless `noticeEpoch` verification trusts the cold `governanceQuorumAid` not to
      backdate its own notice; for on-chain notice anchoring against a compromised quorum key,
      pair with a parent-checkpoint inclusion witness for `noticeEpoch`. -/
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
        match timelockNoticeDigest ctx.parentZoneAid ctx.zonePrefix ctx.inheritedPredicate
                oldState newState w.proposalDigest w.noticeEpoch,
              timelockExecDigest ctx oldState newState w.proposalDigest w.noticeEpoch with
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
