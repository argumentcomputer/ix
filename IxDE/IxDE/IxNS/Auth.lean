import Ix.Address
import Ix.TagRegistry
import Ix.Crypto.Blake2b512
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types

/-!
# `IxDE.IxNS.Auth` — Fail-Closed Transition Validator, `.governanceClawback`, KERI Pre-Rotation & `SubtreePredicate`s

Implements the complete authorization & state-transition engine for **IxDE 0.7 Gate G3 (`IxNS`)**:
1. **Trusted `currentEpoch` Enforcement (`P0-2`):**
   - `applyUpdateEnvelope` requires an explicit trusted `currentEpoch : UInt64` sourced from
     consensus/epoch tip (NEVER trusting attacker-controlled `env.citedEpoch` alone!).
   - Enforces `env.citedEpoch` freshness window against `currentEpoch`, verifies `EA 00`
     `validUntil` & `EA 01` DRL revocation against `currentEpoch` on live transitions,
     rejects backdated `PendingClawback` (`noticeEpoch < currentEpoch`), and ALWAYS invokes
     `validateDelegationWrite` on delegation mutations!
2. **`.governanceClawback` + Credible Exit + Root-Only Delegation Ops (`P1-2`):**
   - Requires `isRootSigner` on `.setDelegation`, `.revokeDelegation`, `.initiateClawback`,
     and `.executeClawback` (device certs can NEVER lock a subtree `.irrevocable` or revoke children!).
   - Enforces protected-child confinement on BOTH `.bind` AND `.rename` (`newName`).
   - Enforces monotonic `revokedAtEpoch` (can tighten earlier, NEVER push forward or clear!).
   - Checks BOTH ancestors AND existing descendants/leaves on `.setDelegation`.
   - Verifies/binds `claimKind` via `ClaimKindVerifier` on `.bind` (never trusting caller tags!).
3. **KERI `nextKeyDigest` Pre-Rotation + Proof-of-Possession (`P2-3`):**
   - Requires revealing `newKeyBytes` matching `auth.nextKeyDigest`, refuses Plane A downgrade,
     forbids `newKeyAddr == governanceQuorumAid`, verifies Proof-of-Possession signature from
     `newKeyAddr`, and guards `UInt64` max overflow on `keyEpoch` and `epochSeq`!
4. **Fail-Closed `EA 01` DRL Validation (`P1-5`):**
   - Fails closed on mismatched `drl.ownerAid != auth.aid` and checks `drl.ownerSig.signerKeyAddr == auth.activeKeyAddr`.
   - `DRL.revokedAt?` takes the minimum epoch across all matching entries.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512
open IxDE.IxNS.Wire

def AUTH_UINT64_MAX : UInt64 := UInt64.ofNat (UInt64.size - 1)

/-! ## 1. Structured Fail-Closed Authorization Errors -/

inductive AuthError where
  | wrongZoneAid (expected actual : Address)
  | epochSeqMismatch (expected actual : UInt64)
  | epochOverflow (current : UInt64)
  | citedEpochOutOfWindow (currentEpoch citedEpoch : UInt64)
  | policySeqRollback (current proposed : UInt64)
  | weakSignatureAlg (alg : SigAlg)
  | unauthorizedSigner (signer : Address)
  | invalidSignature
  | unilateralClawbackBlocked (prefix_ : NsName)
  | clawbackMissingNotice (prefix_ : NsName)
  | clawbackAlreadyPending (prefix_ : NsName)
  | clawbackBackdatedNotice (currentEpoch noticeEpoch : UInt64)
  | clawbackTimelockNotElapsed (currentEpoch executeAfter : UInt64)
  | clawbackGovernanceKeyMismatch (expected actual : Address)
  | clawbackHotSequencerConflict
  | irrevocableOverwriteBlocked (prefix_ : NsName)
  | prefixOutOfScope (allowed target : NsName)
  | reservedLocalPrefixGlobal (name : NsName)
  | delegationExpired (validUntil citedEpoch : UInt64)
  | delegationNotYetValid (validFrom citedEpoch : UInt64)
  | delegationRevoked (revokedAt citedEpoch : UInt64)
  | revocationEpochMovedForward (previous proposed : UInt64)
  | deviceCertMissing (certAddr : Address)
  | deviceCertInvalidOwnerSig
  | deviceCertExpired (validUntil citedEpoch : UInt64)
  | deviceCertNotYetValid (issuedAt citedEpoch : UInt64)
  | deviceCertRevoked (revokedAt citedEpoch : UInt64)
  | deviceCertRevocationEpochStale (certMin authMin : UInt64)
  | deviceCertPrefixOutOfScope (allowed target : NsName)
  | drlInvalidOwnerSig
  | anonymousRootMutationBlocked
  | invalidCovenant (reason : String)
  | delegationTtlExceedsMax (allowedMax requested : UInt64)
  | subspaceMismatch (expected actual : Address)
  | preRotationMissingCommitment
  | preRotationDigestMismatch (expected actual : Address)
  | subtreePredicateViolation (pred : SubtreePredicate) (claim : ClaimKindSummary)
  | subtreePredicateWeakened (parent child : SubtreePredicate)
  | subDelegationDisallowed (ancestor : NsName)
  | unverifiedClaimKind (proofAddr : Address) (claimed : ClaimKindSummary)
  | protectedTombstoneBlocked (name : NsName)
  | delegationNotFound (prefix_ : NsName)
  | nameNotFound (name : NsName)
  | nameAlreadyExists (name : NsName)
  | wireEncodingError (reason : String)
  deriving BEq, Repr, Inhabited

/-- Cryptographic/object-store verifier binding `proofAddr` to its declared `ClaimKindSummary`
    (`P1-2`: `.bind` NEVER trusts caller-supplied `claimKind` without verification!). -/
abbrev ClaimKindVerifier := Address → ClaimKindSummary → Bool

/-- Default fail-closed `ClaimKindVerifier` rejecting unverified claims (`P1-2`). -/
def failClosedClaimKindVerifier : ClaimKindVerifier := fun _ _ => false

/-- Production `ClaimKindVerifier` backed by a `B2M16` object store (`proofAddr ↦ rawBytes`)
    plus a caller-supplied verified proof metadata extractor for deep STARK/check claims:
    1. Verifies `Address.b2m16Pure raw == proofAddr` (content-address integrity!).
    2. Parses `Ix.TagRegistry.peekHeader raw (allowTestOnly := false)`.
    3. Confirms the object's `ObjectTag` matches the declared `ClaimKindSummary`! -/
def verifyClaimKindFromObjectStore
    (lookupRaw : Address → Option ByteArray)
    (verifyTypedPayload : ObjectTag → ByteArray → ClaimKindSummary → Bool := fun tag _ ck =>
      match tag, ck with
      | .ixnsAuthProof, .authorityClaim
      | .ixnsDelegationProof, .authorityClaim
      | .ixnsRootProof, .authorityClaim
      | .ixnsAuthClaim, .authorityClaim
      | .ixnsDelegationClaim, .authorityClaim
      | .ixnsRootClaim, .authorityClaim => true
      | .revealProof, .revealBlob
      | .fsBlob, .revealBlob => true
      | _, _ => false) : ClaimKindVerifier :=
  fun proofAddr claimed =>
    if proofAddr.hash.size != 64 then false
    else
      match lookupRaw proofAddr with
      | none => false
      | some raw =>
        if Address.b2m16Pure raw != proofAddr then false
        else
          match Ix.TagRegistry.peekHeader raw (allowTestOnly := false) with
          | .error _ => false
          | .ok hdr => verifyTypedPayload hdr.tag raw claimed

/-! ## 2. Zone State Container -/

/-- Mutable authoritative state of one `IxNS` zone. -/
structure ZoneState where
  auth           : IxNSAuthClaim
  epochSeq       : UInt64 := 0
  trie           : NsTrie := NsTrie.empty
  claimKinds     : List (NsName × ClaimKindSummary) := []
  delegations    : List IxNSDelegationClaim := []
  drl            : Option DeviceRevocationList := none
  deviceCerts    : List (Address × DeviceCertV1) := []
  isLocalOverlay : Bool := false
  deriving BEq, Repr, Inhabited

namespace ZoneState

def findDelegation? (st : ZoneState) (prefix_ : NsName) : Option IxNSDelegationClaim :=
  st.delegations.find? (fun d => d.prefix_ == prefix_)

def upsertDelegation (st : ZoneState) (d : IxNSDelegationClaim) : ZoneState :=
  { st with delegations := d :: st.delegations.filter (fun x => x.prefix_ != d.prefix_) }

def findDeviceCert? (st : ZoneState) (certAddr : Address) : Option DeviceCertV1 :=
  (st.deviceCerts.find? (fun p => p.1 == certAddr)).map Prod.snd

def registerDeviceCert (st : ZoneState) (cert : DeviceCertV1) : Except String ZoneState := do
  let addr ← cert.address
  return { st with deviceCerts := (addr, cert) :: st.deviceCerts.filter (fun p => p.1 != addr) }

def setClaimKind (st : ZoneState) (nm : NsName) (ck : ClaimKindSummary) : ZoneState :=
  { st with claimKinds := (nm, ck) :: st.claimKinds.filter (fun p => p.1 != nm) }

def removeClaimKind (st : ZoneState) (nm : NsName) : ZoneState :=
  { st with claimKinds := st.claimKinds.filter (fun p => p.1 != nm) }

def findClaimKind? (st : ZoneState) (nm : NsName) : Option ClaimKindSummary :=
  (st.claimKinds.find? (fun p => p.1 == nm)).map Prod.snd

/-- All active ancestor delegations whose prefix covers `target`. -/
def coveringDelegations (st : ZoneState) (target : NsName) : List IxNSDelegationClaim :=
  st.delegations.filter fun d => d.prefix_.isPrefixOf target

/-- True iff any covering delegation protects `target` under `.governanceClawback` or `.irrevocable`. -/
def isProtectedTarget (st : ZoneState) (target : NsName) : Bool :=
  (st.coveringDelegations target).any fun d =>
    d.covenant.governanceMode.isProtected || !d.covenant.allowLocalTombstone

end ZoneState

/-! ## 3. Core Standalone Security Validators (Clean Targets for Formal Proofs!) -/

/-- Strictly monotonic `policySeq` check (`gittuf CVE-2026-44544` defense). -/
def validatePolicySeq (current proposed : UInt64) : Except AuthError Unit :=
  if proposed > current then .ok ()
  else .error (.policySeqRollback current proposed)

/-- Prefix confinement + `validFrom` / `validUntil` TTL + `revokedAtEpoch` check for a
    delegated writer operating on `target` at `effectiveEpoch`. -/
def validateDelegationWrite (deleg : IxNSDelegationClaim) (target : NsName)
    (effectiveEpoch : UInt64) : Except AuthError Unit :=
  if !deleg.prefix_.isPrefixOf target then
    .error (.prefixOutOfScope deleg.prefix_ target)
  else if effectiveEpoch < deleg.validFrom then
    .error (.delegationNotYetValid deleg.validFrom effectiveEpoch)
  else
    match deleg.validUntil with
    | some vu =>
      if effectiveEpoch > vu then .error (.delegationExpired vu effectiveEpoch)
      else
        match deleg.revokedAtEpoch with
        | some rv =>
          if effectiveEpoch ≥ rv then .error (.delegationRevoked rv effectiveEpoch)
          else .ok ()
        | none => .ok ()
    | none =>
      match deleg.revokedAtEpoch with
      | some rv =>
        if effectiveEpoch ≥ rv then .error (.delegationRevoked rv effectiveEpoch)
        else .ok ()
      | none => .ok ()

/-- Verify an `EA 00` `DeviceCertV1` at `effectiveEpoch` against owner's `IxNSAuthClaim` and
    optional `EA 01` `DeviceRevocationList`:
    - Verifies owner's sovereign root signature over `cert.signingDigest`.
    - Enforces `issuedAtEpoch ≤ effectiveEpoch ≤ validUntil`.
    - Fails closed on mismatched `drl.ownerAid != auth.aid` AND checks
      `drl.ownerSig.signerKeyAddr == auth.activeKeyAddr` (`P1-5`).
    - Enforces `EA 01` DRL using the **earliest** `revokedAtEpoch` (`P1-5`): rejects iff
      `revokedAt ≤ effectiveEpoch`, so historical replay at `citedEpoch < revokedAt` remains valid!
    - For live epochs (`isHistoricalReplay = false`), enforces `cert.minRevocationEpoch ≥ auth.deviceRevocationEpoch`.
    - Enforces strict `Lean.Name` prefix confinement (`cert.allowedPrefix.isPrefixOf target`). -/
def verifyDeviceCertAtEpoch (auth : IxNSAuthClaim) (drl? : Option DeviceRevocationList)
    (cert : DeviceCertV1) (effectiveEpoch : UInt64) (target : NsName)
    (verifyPq : PqSigVerifier) (isHistoricalReplay : Bool := false) : Except AuthError Unit :=
  if cert.ownerAid != auth.aid then
    .error (.unauthorizedSigner cert.ownerAid)
  else if !cert.ownerSig.alg.isSovereignHashOnly then
    .error (.weakSignatureAlg cert.ownerSig.alg)
  else if cert.ownerSig.signerKeyAddr != auth.activeKeyAddr then
    .error (.unauthorizedSigner cert.ownerSig.signerKeyAddr)
  else
    match cert.signingDigest with
    | .error e => .error (.wireEncodingError e)
    | .ok certDig =>
      if !verifyPq cert.ownerSig.alg auth.activeKeyAddr certDig cert.ownerSig.sigBytes then
        .error .deviceCertInvalidOwnerSig
      else if effectiveEpoch < cert.issuedAtEpoch then
        .error (.deviceCertNotYetValid cert.issuedAtEpoch effectiveEpoch)
      else if effectiveEpoch > cert.validUntil then
        .error (.deviceCertExpired cert.validUntil effectiveEpoch)
      else if !cert.allowedPrefix.isPrefixOf target then
        .error (.deviceCertPrefixOutOfScope cert.allowedPrefix target)
      else if !isHistoricalReplay && cert.minRevocationEpoch < auth.deviceRevocationEpoch then
        .error (.deviceCertRevocationEpochStale cert.minRevocationEpoch auth.deviceRevocationEpoch)
      else
        match drl? with
        | some drl =>
          if drl.ownerAid != auth.aid then
            .error (.wrongZoneAid auth.aid drl.ownerAid)
          else if !drl.ownerSig.alg.isSovereignHashOnly ||
                  drl.ownerSig.signerKeyAddr != auth.activeKeyAddr then
            .error .drlInvalidOwnerSig
          else
            match drl.signingDigest with
            | .error e => .error (.wireEncodingError e)
            | .ok drlDig =>
              if !verifyPq drl.ownerSig.alg auth.activeKeyAddr drlDig drl.ownerSig.sigBytes then
                .error .drlInvalidOwnerSig
              else
                match drl.revokedAt? cert.deviceKeyAddr with
                | some revAt =>
                  if effectiveEpoch ≥ revAt then .error (.deviceCertRevoked revAt effectiveEpoch)
                  else .ok ()
                | none => .ok ()
        | none => .ok ()

/-- KERI pre-rotation validator (`IxNSAuthClaim`, hardened for `P2-3`):
    1. Enforces strictly monotonic `newPolicySeq > auth.policySeq` and guards `keyEpoch` overflow.
    2. Refuses downgrading sovereign root off hash-only Plane A (`F9 20` / `F9 21`).
    3. Requires `auth.nextKeyDigest = some expected` AND `B2M16(newKeyBytes) == expected`!
    4. Forbids rotating `activeKeyAddr` onto `governanceQuorumAid` (hot/cold separation!).
    5. Requires a valid Proof-of-Possession signature (`newKeyPoPSig`) from `newKeyAddr`! -/
def validateKeyRotation (auth : IxNSAuthClaim) (newKeyBytes : ByteArray)
    (newSigAlg : SigAlg) (newNextKeyDigest : Option Address) (newPolicySeq : UInt64)
    (newKeyPoPSig : PqSignature) (verifyPq : PqSigVerifier) :
    Except AuthError IxNSAuthClaim :=
  if !(newPolicySeq > auth.policySeq) then
    .error (.policySeqRollback auth.policySeq newPolicySeq)
  else if auth.keyEpoch == AUTH_UINT64_MAX then
    .error (.epochOverflow auth.keyEpoch)
  else if !newSigAlg.isSovereignHashOnly then
    .error (.weakSignatureAlg newSigAlg)
  else
    match auth.nextKeyDigest with
    | none => .error .preRotationMissingCommitment
    | some expected =>
      let actual := Address.b2m16Pure newKeyBytes
      if actual != expected then
        .error (.preRotationDigestMismatch expected actual)
      else
        let newKeyAddr := pkToKeyAddr newKeyBytes
        if auth.governanceQuorumAid == some newKeyAddr then
          .error .clawbackHotSequencerConflict
        else if newKeyPoPSig.alg != newSigAlg then
          .error (.weakSignatureAlg newKeyPoPSig.alg)
        else if newKeyPoPSig.signerKeyAddr != newKeyAddr then
          .error (.unauthorizedSigner newKeyPoPSig.signerKeyAddr)
        else
          match IxNSAuthClaim.rotationPopDigest auth.aid auth.keyEpoch newKeyAddr newNextKeyDigest newPolicySeq with
          | .error e => .error (.wireEncodingError e)
          | .ok popDigest =>
            if !verifyPq newSigAlg newKeyAddr popDigest newKeyPoPSig.sigBytes then
              .error .invalidSignature
            else
              .ok {
                auth with
                activeKeyAddr := newKeyAddr
                activeSigAlg := newSigAlg
                nextKeyDigest := newNextKeyDigest
                keyEpoch := auth.keyEpoch + 1
                policySeq := newPolicySeq
              }

/-- Validate initiating a public timelocked `PendingClawback` on an existing `.governanceClawback`
    delegation at trusted `currentEpoch` (`P0-2` & `P2-3`):
    - Rejects `.irrevocable`, `.parentRevocable`, and overwriting an active `pendingClawback`.
    - Rejects backdated notices (`notice.noticeEpoch < currentEpoch`, blocking timelock bypass!).
    - Blocks hot sequencers (requires distinct cold `governanceQuorumAid` with sovereign `F9 20`/`F9 21`).
    - Enforces `executeAfterEpoch ≥ noticeEpoch + timelockEpochs` in exact `Nat` math! -/
def validateInitiateClawback (parentAuth : IxNSAuthClaim) (existing : IxNSDelegationClaim)
    (currentEpoch : UInt64) (notice : PendingClawback) (verifyPq : PqSigVerifier) :
    Except AuthError IxNSDelegationClaim :=
  match existing.covenant.governanceMode with
  | .irrevocable => .error (.irrevocableOverwriteBlocked existing.prefix_)
  | .parentRevocable =>
    .error (.unilateralClawbackBlocked existing.prefix_)
  | .governanceClawback timelockEpochs =>
    if existing.pendingClawback.isSome then
      .error (.clawbackAlreadyPending existing.prefix_)
    else if notice.noticeEpoch < currentEpoch then
      .error (.clawbackBackdatedNotice currentEpoch notice.noticeEpoch)
    else
      match parentAuth.governanceQuorumAid with
      | none => .error (.clawbackGovernanceKeyMismatch Address.zero notice.governanceQuorumAid)
      | some govAid =>
        if notice.governanceQuorumAid != govAid then
          .error (.clawbackGovernanceKeyMismatch govAid notice.governanceQuorumAid)
        else if govAid == parentAuth.activeKeyAddr then
          .error .clawbackHotSequencerConflict
        else if notice.targetPrefix != existing.prefix_ then
          .error (.prefixOutOfScope existing.prefix_ notice.targetPrefix)
        else if !notice.quorumSig.alg.isSovereignHashOnly then
          .error (.weakSignatureAlg notice.quorumSig.alg)
        else if notice.quorumSig.signerKeyAddr != govAid then
          .error (.clawbackGovernanceKeyMismatch govAid notice.quorumSig.signerKeyAddr)
        else if notice.executeAfterEpoch.toNat < notice.noticeEpoch.toNat + timelockEpochs.toNat then
          .error (.clawbackTimelockNotElapsed notice.executeAfterEpoch (notice.noticeEpoch + timelockEpochs))
        else
          match notice.noticeSigningDigest with
          | .error e => .error (.wireEncodingError e)
          | .ok nDig =>
            if !verifyPq notice.quorumSig.alg govAid nDig notice.quorumSig.sigBytes then
              .error .invalidSignature
            else
              .ok { existing with pendingClawback := some notice }

/-- Validate executing a governance claw-back OR parent overwrite/revocation of `existing` at
    trusted `currentEpoch`:
    - **`.irrevocable`:** ALWAYS REJECTS (`irrevocableOverwriteBlocked`).
    - **`.governanceClawback timelockEpochs`:**
      * If `!isClawbackExec` (hot sequencer / unilateral overwrite) → REJECT (`unilateralClawbackBlocked`).
      * If `isClawbackExec`: requires `existing.pendingClawback = some notice`, distinct cold
        `governanceQuorumAid ≠ parentAuth.activeKeyAddr`, `currentEpoch ≥ notice.noticeEpoch + timelockEpochs`
        AND `currentEpoch ≥ notice.executeAfterEpoch`, sovereign `F9 20`/`F9 21` `quorumSig`,
        and strictly monotonic `newPolicySeq > existing.policySeq`!
    - **`.parentRevocable`:** allows immediate parent update/revocation when `newPolicySeq > existing.policySeq`. -/
def validateParentMutationOfChild
    (parentAuth : IxNSAuthClaim)
    (existing : IxNSDelegationClaim)
    (currentEpoch : UInt64)
    (newPolicySeq : UInt64)
    (isClawbackExec : Bool)
    (quorumSig? : Option PqSignature)
    (verifyPq : PqSigVerifier) : Except AuthError Unit :=
  if !(newPolicySeq > existing.policySeq) then
    .error (.policySeqRollback existing.policySeq newPolicySeq)
  else
    match existing.covenant.governanceMode with
    | .irrevocable =>
      .error (.irrevocableOverwriteBlocked existing.prefix_)
    | .governanceClawback timelockEpochs =>
      if !isClawbackExec then
        .error (.unilateralClawbackBlocked existing.prefix_)
      else
        match existing.pendingClawback with
        | none => .error (.clawbackMissingNotice existing.prefix_)
        | some notice =>
          match parentAuth.governanceQuorumAid with
          | none => .error (.clawbackGovernanceKeyMismatch Address.zero notice.governanceQuorumAid)
          | some govAid =>
            if notice.governanceQuorumAid != govAid then
              .error (.clawbackGovernanceKeyMismatch govAid notice.governanceQuorumAid)
            else if govAid == parentAuth.activeKeyAddr then
              .error .clawbackHotSequencerConflict
            else
              let minExecNat := max (notice.noticeEpoch.toNat + timelockEpochs.toNat) notice.executeAfterEpoch.toNat
              if currentEpoch.toNat < minExecNat then
                .error (.clawbackTimelockNotElapsed currentEpoch (UInt64.ofNat minExecNat))
              else
                match quorumSig? with
                | none => .error .invalidSignature
                | some qsig =>
                  if !qsig.alg.isSovereignHashOnly then
                    .error (.weakSignatureAlg qsig.alg)
                  else if qsig.signerKeyAddr != govAid then
                    .error (.clawbackGovernanceKeyMismatch govAid qsig.signerKeyAddr)
                  else
                    match notice.execSigningDigest currentEpoch newPolicySeq with
                    | .error e => .error (.wireEncodingError e)
                    | .ok execDig =>
                      if !verifyPq qsig.alg govAid execDig qsig.sigBytes then
                        .error .invalidSignature
                      else
                        .ok ()
    | .parentRevocable =>
      .ok ()

/-- Validate that binding `claim` at `name` satisfies EVERY covering ancestor delegation's
    `SubtreePredicate` (e.g. blocking `sorry`-tainted theorems under `.mathlib.*`). -/
def validateSubtreePredicates (delegations : List IxNSDelegationClaim)
    (name : NsName) (claim : ClaimKindSummary) : Except AuthError Unit :=
  let rec go : List IxNSDelegationClaim → Except AuthError Unit
    | [] => .ok ()
    | d :: rest =>
      if d.prefix_.isPrefixOf name then
        if d.covenant.subtreePredicate.satisfiedBy claim then go rest
        else .error (.subtreePredicateViolation d.covenant.subtreePredicate claim)
      else go rest
  go delegations

/-- Validate that a child delegation's `SubtreePredicate` monotonically strengthens (never weakens)
    every strictly-covering ancestor delegation's `SubtreePredicate`, respects `allowSubDelegation`,
    and respects ancestor `maxTtlEpochs` bounds (exact `Nat` arithmetic, zero `UInt64` wraparound). -/
def validateSubDelegationMonotonic (delegations : List IxNSDelegationClaim)
    (child : IxNSDelegationClaim) : Except AuthError Unit :=
  let rec go : List IxNSDelegationClaim → Except AuthError Unit
    | [] => .ok ()
    | anc :: rest =>
      if anc.prefix_.isPrefixOf child.prefix_ && anc.prefix_ != child.prefix_ then
        if !anc.covenant.allowSubDelegation then
          .error (.subDelegationDisallowed anc.prefix_)
        else if !anc.covenant.subtreePredicate.subsumes child.covenant.subtreePredicate then
          .error (.subtreePredicateWeakened anc.covenant.subtreePredicate child.covenant.subtreePredicate)
        else
          match anc.covenant.maxTtlEpochs with
          | none => go rest
          | some maxTtl =>
            match child.validUntil with
            | none => .error (.delegationTtlExceedsMax maxTtl 0)
            | some vu =>
              if vu.toNat > child.validFrom.toNat + maxTtl.toNat then
                .error (.delegationTtlExceedsMax maxTtl vu)
              else go rest
      else go rest
  go delegations

/-- Validate that introducing or tightening delegation `parent` is consistent with EVERY
    existing strictly-descendant delegation AND EVERY existing leaf binding under `parent.prefix_`
    (`P1-2` bidirectional consistency check). -/
def validateSubDelegationDescendants (st : ZoneState) (parent : IxNSDelegationClaim) :
    Except AuthError Unit := do
  for desc in st.delegations do
    if parent.prefix_.isPrefixOf desc.prefix_ && parent.prefix_ != desc.prefix_ then
      if !parent.covenant.allowSubDelegation then
        throw (.subDelegationDisallowed parent.prefix_)
      if !parent.covenant.subtreePredicate.subsumes desc.covenant.subtreePredicate then
        throw (.subtreePredicateWeakened parent.covenant.subtreePredicate desc.covenant.subtreePredicate)
      if let some maxTtl := parent.covenant.maxTtlEpochs then
        match desc.validUntil with
        | none => throw (.delegationTtlExceedsMax maxTtl 0)
        | some vu =>
          if vu.toNat > desc.validFrom.toNat + maxTtl.toNat then
            throw (.delegationTtlExceedsMax maxTtl vu)
  for (nm, ck) in st.claimKinds do
    if parent.prefix_.isPrefixOf nm && nm != parent.prefix_ then
      if !parent.covenant.subtreePredicate.satisfiedBy ck then
        throw (.subtreePredicateViolation parent.covenant.subtreePredicate ck)

/-- Block unilaterally overwriting or injecting leaves (via `.bind` OR `.rename`) under a
    protected child delegation owned by another zone (`P1-2`). -/
def checkProtectedChildWrite (st : ZoneState) (target : NsName) : Except AuthError Unit := do
  for existing in st.coveringDelegations target do
    if existing.delegateAid != st.auth.aid && existing.covenant.governanceMode.isProtected then
      match existing.covenant.governanceMode with
      | .irrevocable => throw (.irrevocableOverwriteBlocked existing.prefix_)
      | .governanceClawback _ => throw (.unilateralClawbackBlocked existing.prefix_)
      | .parentRevocable => pure ()

/-- Block a parent zone from inserting, modifying, or revoking a strict sub-delegation
    (e.g. `.google.evil`) under an existing protected child delegation (e.g. `.google` owned
    by another `delegateAid` with `.irrevocable` or `.governanceClawback`), preventing the
    root hot sequencer from shadowing a protected zone via `longestDelegation?` (`P1-1`). -/
def checkProtectedStrictAncestorDelegation (st : ZoneState) (target : NsName) :
    Except AuthError Unit :=
  match (st.coveringDelegations target).find? (fun d =>
      d.prefix_ != target &&
      d.delegateAid != st.auth.aid &&
      d.covenant.governanceMode.isProtected) with
  | none => .ok ()
  | some existing =>
    match existing.covenant.governanceMode with
    | .irrevocable => .error (.irrevocableOverwriteBlocked existing.prefix_)
    | .governanceClawback _ => .error (.unilateralClawbackBlocked existing.prefix_)
    | .parentRevocable => .ok ()

/-- Fail-closed validation of `DelegationCovenant.transitionPolicy` (`docs/0.7-ixns-plan.md` §6.2):
    - `.builtinAuth` is always valid on any zone.
    - `.custom fnAddr proofMode` requires non-zero 64-byte `fnAddr`, non-zero 64-byte succinct
      `vkDigest` (`P2-4`), and STRICTLY restricts `.localFuelBounded maxFuel` to `.in.<sub...>`
      inside a local overlay with `0 < maxFuel < 2^64` (unconditionally rejected on bare `.in`
      and ALL non-`.in.*` zones, `P2-6`!). -/
def validateTransitionPolicyCovenant (isLocalOverlay : Bool) (prefix_ : NsName)
    (policy : TransitionPolicy) : Except AuthError Unit :=
  match policy with
  | .builtinAuth => .ok ()
  | .custom fnAddr mode =>
    if fnAddr.hash.size != 64 || fnAddr == Address.zero then
      .error (.invalidCovenant "custom transitionPolicy fnAddr must be non-zero 64 bytes")
    else
      match mode with
      | .localFuelBounded maxFuel =>
        if !isLocalOverlay || !prefix_.isLocalIn then
          .error (.invalidCovenant "localFuelBounded proofMode strictly restricted to .in.<sub...> local overlay")
        else if maxFuel == 0 || maxFuel ≥ UInt64.size then
          .error (.invalidCovenant "localFuelBounded maxFuel must satisfy 0 < maxFuel < 2^64")
        else
          .ok ()
      | .evalClaimStark vk | .certiWhirF904 vk | .certiWhirF905 vk =>
        if vk.hash.size != 64 || vk == Address.zero then
          .error (.invalidCovenant "custom transitionPolicy vkDigest must be non-zero 64 bytes")
        else
          .ok ()

/-- Validate all active covering self-delegations (or strictly-covering ancestor delegations)
    using `validateDelegationWrite` (`P0-2`). -/
def validateCoveringDelegationWrites (st : ZoneState) (target : NsName)
    (effectiveEpoch : UInt64) (strictAncestorOnly : Bool := false) : Except AuthError Unit := do
  for d in st.coveringDelegations target do
    let isStrictAnc := d.prefix_ != target
    let shouldCheck :=
      if strictAncestorOnly then isStrictAnc
      else d.delegateAid == st.auth.aid
    if shouldCheck then
      validateDelegationWrite d target effectiveEpoch

/-! ## 4. Atomic `E8 23` `IxNSUpdateEnvelope` State-Transition Engine -/

/-- Validate the target scope of an `IxNSUpdateOp` against a signer's allowed prefix. -/
def opTargetPrefix : IxNSUpdateOp → NsName
  | .bind nm _ _ => nm
  | .unbind nm => nm
  | .rename oldNm _ => oldNm
  | .setDelegation c => c.prefix_
  | .revokeDelegation p _ _ => p
  | .initiateClawback p _ => p
  | .executeClawback p _ _ => p
  | .rotateKey _ _ _ _ _ => NsName.anonymous
  | .bumpDeviceRevocationEpoch _ _ => NsName.anonymous

def applySingleOp (st : ZoneState) (effectiveEpoch : UInt64)
    (allowedPrefix : NsName) (isRootSigner : Bool)
    (verifyPq : PqSigVerifier) (verifyClaimKind : ClaimKindVerifier)
    (op : IxNSUpdateOp) : Except AuthError ZoneState := do
  let tgt := opTargetPrefix op
  if !allowedPrefix.isPrefixOf tgt then
    throw (.prefixOutOfScope allowedPrefix tgt)
  match op with
  | .bind name proofAddr claimKind =>
    if name.isAnonymous then
      throw .anonymousRootMutationBlocked
    if !st.isLocalOverlay && name.isReservedLocal then
      throw (.reservedLocalPrefixGlobal name)
    checkProtectedChildWrite st name
    validateCoveringDelegationWrites st name effectiveEpoch false
    -- P1-2: Verify/bind `claimKind` against `proofAddr` fail-closed (never trust self-reported tag!).
    if !verifyClaimKind proofAddr claimKind then
      throw (.unverifiedClaimKind proofAddr claimKind)
    validateSubtreePredicates st.delegations name claimKind
    let trie1 ← match st.trie.insert name proofAddr with
      | .ok t => pure t
      | .error e => throw (.wireEncodingError e)
    let st1 := { st with trie := trie1 }
    return st1.setClaimKind name claimKind

  | .unbind name =>
    if name.isAnonymous then
      throw .anonymousRootMutationBlocked
    if !st.isLocalOverlay && name.isReservedLocal then
      throw (.reservedLocalPrefixGlobal name)
    if st.isProtectedTarget name then
      throw (.protectedTombstoneBlocked name)
    validateCoveringDelegationWrites st name effectiveEpoch false
    match st.trie.get name with
    | none => throw (.nameNotFound name)
    | some _ =>
      let st1 := { st with trie := st.trie.delete name }
      return st1.removeClaimKind name

  | .rename oldName newName =>
    if oldName.isAnonymous || newName.isAnonymous then
      throw .anonymousRootMutationBlocked
    if !allowedPrefix.isPrefixOf newName then
      throw (.prefixOutOfScope allowedPrefix newName)
    if !st.isLocalOverlay && (oldName.isReservedLocal || newName.isReservedLocal) then
      throw (.reservedLocalPrefixGlobal newName)
    if st.isProtectedTarget oldName then
      throw (.protectedTombstoneBlocked oldName)
    -- P1-2: Enforce protected-child confinement on `newName` too!
    checkProtectedChildWrite st newName
    validateCoveringDelegationWrites st newName effectiveEpoch false
    let some proofAddr := st.trie.get oldName
      | throw (.nameNotFound oldName)
    if (st.trie.get newName).isSome then
      throw (.nameAlreadyExists newName)
    let ck := (st.findClaimKind? oldName).getD .revealBlob
    validateSubtreePredicates st.delegations newName ck
    let trie1 ← match (st.trie.delete oldName).insert newName proofAddr with
      | .ok t => pure t
      | .error e => throw (.wireEncodingError e)
    let st1 := { st with trie := trie1 }
    return (st1.removeClaimKind oldName).setClaimKind newName ck

  | .setDelegation claim =>
    -- P1-2: Device certs CANNOT create `.irrevocable` or modify delegations!
    if !isRootSigner then
      throw (.unauthorizedSigner st.auth.activeKeyAddr)
    if claim.prefix_.isAnonymous then
      throw .anonymousRootMutationBlocked
    if claim.parentAid != st.auth.aid then
      throw (.wrongZoneAid st.auth.aid claim.parentAid)
    if claim.covenant.governanceMode.isProtected && claim.covenant.allowLocalTombstone then
      throw (.invalidCovenant "protected zone cannot enable allowLocalTombstone")
    if let some vu := claim.validUntil then
      if vu < claim.validFrom then
        throw (.invalidCovenant "delegation validUntil cannot precede validFrom")
    if !st.isLocalOverlay && claim.prefix_.isReservedLocal then
      throw (.reservedLocalPrefixGlobal claim.prefix_)
    -- P1-1: Block shadowing a strict ancestor protected delegation (`.irrevocable` / `.governanceClawback`)
    -- owned by another `delegateAid` via a longer-prefix sub-delegation (e.g. `.google.evil`)!
    checkProtectedStrictAncestorDelegation st claim.prefix_
    -- Phase-2: Validate `TransitionPolicy` fail-closed (blocks `.localFuelBounded` outside `.in.*`!)
    validateTransitionPolicyCovenant st.isLocalOverlay claim.prefix_ claim.covenant.transitionPolicy
    -- P0-2: ALWAYS validate covering ancestor delegations via `validateDelegationWrite`!
    validateCoveringDelegationWrites st claim.prefix_ effectiveEpoch true
    validateSubDelegationMonotonic st.delegations claim
    -- P1-2: Check existing descendants & leaf bindings under `claim.prefix_`!
    validateSubDelegationDescendants st claim
    match st.findDelegation? claim.prefix_ with
    | some existing =>
      validateParentMutationOfChild st.auth existing effectiveEpoch claim.policySeq false none verifyPq
      -- P1-2: Enforce monotonic `revokedAtEpoch` (cannot clear or move forward!).
      if let some prevRev := existing.revokedAtEpoch then
        match claim.revokedAtEpoch with
        | none => throw (.revocationEpochMovedForward prevRev AUTH_UINT64_MAX)
        | some newRev =>
          if newRev > prevRev then
            throw (.revocationEpochMovedForward prevRev newRev)
    | none =>
      if claim.pendingClawback.isSome then
        throw (.invalidCovenant "fresh delegation cannot carry pre-populated pendingClawback")
    let claimAddr ← match claim.address with
      | .ok a => pure a
      | .error e => throw (.wireEncodingError e)
    let st1 := st.upsertDelegation claim
    let trie1 ← match st1.trie.insert claim.prefix_ claimAddr with
      | .ok t => pure t
      | .error e => throw (.wireEncodingError e)
    let st2 := { st1 with trie := trie1 }
    return st2.setClaimKind claim.prefix_ .authorityClaim

  | .revokeDelegation prefix_ revokedAtEpoch newPolicySeq =>
    -- P1-2: Device certs CANNOT revoke child delegations!
    if !isRootSigner then
      throw (.unauthorizedSigner st.auth.activeKeyAddr)
    let some existing := st.findDelegation? prefix_
      | throw (.delegationNotFound prefix_)
    -- P1-1: Block revoking a sub-delegation nested under a strict ancestor protected delegation!
    checkProtectedStrictAncestorDelegation st prefix_
    validateCoveringDelegationWrites st prefix_ effectiveEpoch true
    validateParentMutationOfChild st.auth existing effectiveEpoch newPolicySeq false none verifyPq
    -- P1-2: Monotonic `revokedAtEpoch` (cannot move revocation forward to un-revoke past epochs!).
    if let some prevRev := existing.revokedAtEpoch then
      if revokedAtEpoch > prevRev then
        throw (.revocationEpochMovedForward prevRev revokedAtEpoch)
    let updated : IxNSDelegationClaim := {
      existing with
      policySeq := newPolicySeq
      revokedAtEpoch := some revokedAtEpoch
    }
    let updAddr ← match updated.address with
      | .ok a => pure a
      | .error e => throw (.wireEncodingError e)
    let st1 := st.upsertDelegation updated
    let trie1 ← match st1.trie.insert prefix_ updAddr with
      | .ok t => pure t
      | .error e => throw (.wireEncodingError e)
    return { st1 with trie := trie1 }

  | .initiateClawback prefix_ notice =>
    -- P1-2: Require root signer on governance clawback initiation!
    if !isRootSigner then
      throw (.unauthorizedSigner st.auth.activeKeyAddr)
    let some existing := st.findDelegation? prefix_
      | throw (.delegationNotFound prefix_)
    -- P1-1: Block revoking a sub-delegation nested under a strict ancestor protected delegation!
    checkProtectedStrictAncestorDelegation st prefix_
    validateCoveringDelegationWrites st prefix_ effectiveEpoch true
    let updated ← validateInitiateClawback st.auth existing effectiveEpoch notice verifyPq
    let updAddr ← match updated.address with
      | .ok a => pure a
      | .error e => throw (.wireEncodingError e)
    let st1 := st.upsertDelegation updated
    let trie1 ← match st1.trie.insert prefix_ updAddr with
      | .ok t => pure t
      | .error e => throw (.wireEncodingError e)
    return { st1 with trie := trie1 }

  | .executeClawback prefix_ newPolicySeq quorumSig =>
    -- P1-2: Require root signer on governance clawback execution!
    if !isRootSigner then
      throw (.unauthorizedSigner st.auth.activeKeyAddr)
    let some existing := st.findDelegation? prefix_
      | throw (.delegationNotFound prefix_)
    -- P1-1: Block revoking a sub-delegation nested under a strict ancestor protected delegation!
    checkProtectedStrictAncestorDelegation st prefix_
    validateCoveringDelegationWrites st prefix_ effectiveEpoch true
    validateParentMutationOfChild st.auth existing effectiveEpoch newPolicySeq true (some quorumSig) verifyPq
    let some notice := existing.pendingClawback
      | throw (.clawbackMissingNotice prefix_)
    let updated : IxNSDelegationClaim :=
      match notice.newDelegateAid with
      | some newAid =>
        { existing with
          delegateAid := newAid
          policySeq := newPolicySeq
          pendingClawback := none }
      | none =>
        let monoRev := match existing.revokedAtEpoch with
          | some prev => min prev effectiveEpoch
          | none => effectiveEpoch
        { existing with
          policySeq := newPolicySeq
          revokedAtEpoch := some monoRev
          pendingClawback := none }
    let updAddr ← match updated.address with
      | .ok a => pure a
      | .error e => throw (.wireEncodingError e)
    let st1 := st.upsertDelegation updated
    let trie1 ← match st1.trie.insert prefix_ updAddr with
      | .ok t => pure t
      | .error e => throw (.wireEncodingError e)
    return { st1 with trie := trie1 }

  | .rotateKey newKeyBytes newSigAlg newNextKeyDigest newPolicySeq newKeyPoPSig =>
    if !isRootSigner then
      throw (.unauthorizedSigner st.auth.activeKeyAddr)
    let newAuth ← validateKeyRotation st.auth newKeyBytes newSigAlg newNextKeyDigest
      newPolicySeq newKeyPoPSig verifyPq
    return { st with auth := newAuth }

  | .bumpDeviceRevocationEpoch newEpoch newPolicySeq =>
    if !isRootSigner then
      throw (.unauthorizedSigner st.auth.activeKeyAddr)
    validatePolicySeq st.auth.policySeq newPolicySeq
    if newEpoch < st.auth.deviceRevocationEpoch then
      throw (.policySeqRollback st.auth.deviceRevocationEpoch newEpoch)
    return {
      st with
      auth := { st.auth with deviceRevocationEpoch := newEpoch, policySeq := newPolicySeq }
    }

/-- Atomically authenticate and apply an `E8 23` `IxNSUpdateEnvelope` to `st` at trusted
    `currentEpoch` (`P0-2`):
    - NEVER trusts attacker-controlled `env.citedEpoch` alone on live transitions!
    - Enforces `env.citedEpoch ≤ currentEpoch` ALWAYS, and on live transitions
      (`isHistoricalReplay = false`) enforces `currentEpoch - env.citedEpoch ≤ maxCitedEpochSkew`
      while evaluating `EA 00` `validUntil`, `EA 01` DRL, `validateDelegationWrite`, and
      `.governanceClawback` notice/execution strictly against trusted `currentEpoch`!
    - Reserves `env.citedEpoch` strictly for offline historical replay (`isHistoricalReplay = true`).
    - When `zoneDelegation?` is supplied, validates every operation target via `validateDelegationWrite`. -/
def applyUpdateEnvelope (st : ZoneState) (env : IxNSUpdateEnvelope)
    (currentEpoch : UInt64)
    (verifyPq : PqSigVerifier)
    (verifyClaimKind : ClaimKindVerifier)
    (isHistoricalReplay : Bool := false)
    (maxCitedEpochSkew : UInt64 := 0)
    (zoneDelegation? : Option IxNSDelegationClaim := none) :
    Except AuthError ZoneState := do
  if env.zoneAid != st.auth.aid then
    throw (.wrongZoneAid st.auth.aid env.zoneAid)
  if env.expectedEpochSeq != st.epochSeq then
    throw (.epochSeqMismatch st.epochSeq env.expectedEpochSeq)
  if st.epochSeq == AUTH_UINT64_MAX then
    throw (.epochOverflow st.epochSeq)
  validatePolicySeq st.auth.policySeq env.policySeq

  -- P0-2: Validate `env.citedEpoch` against trusted `currentEpoch`!
  if env.citedEpoch > currentEpoch then
    throw (.citedEpochOutOfWindow currentEpoch env.citedEpoch)
  if !isHistoricalReplay && currentEpoch.toNat - env.citedEpoch.toNat > maxCitedEpochSkew.toNat then
    throw (.citedEpochOutOfWindow currentEpoch env.citedEpoch)
  let effectiveEpoch : UInt64 := if isHistoricalReplay then env.citedEpoch else currentEpoch

  let envDigest ← match env.signingDigest with
    | .ok d => pure d
    | .error e => throw (.wireEncodingError e)

  -- Authenticate signer: either direct zone root key OR off-chain `EA 00` `DeviceCertV1`
  let (allowedPrefix, isRootSigner) ←
    match env.signerCertAddr? with
    | none =>
      if env.sig.signerKeyAddr != st.auth.activeKeyAddr then
        throw (.unauthorizedSigner env.sig.signerKeyAddr)
      if env.sig.alg != st.auth.activeSigAlg then
        throw (.weakSignatureAlg env.sig.alg)
      if !verifyPq env.sig.alg st.auth.activeKeyAddr envDigest env.sig.sigBytes then
        throw .invalidSignature
      pure (NsName.anonymous, true)
    | some certAddr =>
      let some cert := st.findDeviceCert? certAddr
        | throw (.deviceCertMissing certAddr)
      if env.sig.signerKeyAddr != cert.deviceKeyAddr then
        throw (.unauthorizedSigner env.sig.signerKeyAddr)
      if env.sig.alg != cert.deviceSigAlg then
        throw (.weakSignatureAlg env.sig.alg)
      if env.subspaceId != cert.subspaceId then
        throw (.subspaceMismatch cert.subspaceId env.subspaceId)
      verifyDeviceCertAtEpoch st.auth st.drl cert effectiveEpoch cert.allowedPrefix verifyPq isHistoricalReplay
      if !verifyPq env.sig.alg cert.deviceKeyAddr envDigest env.sig.sigBytes then
        throw .invalidSignature
      pure (cert.allowedPrefix, false)

  let mut curSt := st
  for op in env.ops do
    if let some deleg := zoneDelegation? then
      validateDelegationWrite deleg (opTargetPrefix op) effectiveEpoch
      if let .rename _ newNm := op then
        validateDelegationWrite deleg newNm effectiveEpoch
    curSt ← applySingleOp curSt effectiveEpoch allowedPrefix isRootSigner verifyPq verifyClaimKind op
  return {
    curSt with
    epochSeq := curSt.epochSeq + 1
    auth := { curSt.auth with policySeq := max curSt.auth.policySeq env.policySeq }
  }

end IxDE.IxNS
