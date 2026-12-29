import Ix.Address
import Ix.TagRegistry
import Ix.Crypto.Blake2b512
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types

/-!
# `IxDE.IxNS.Auth` — Fail-Closed Transition Validator, `.governanceClawback`, KERI Pre-Rotation & `SubtreePredicate`s

Implements the complete authorization & state-transition engine for **IxDE 0.7 Gate G3 (`IxNS`)**:
1. **`.governanceClawback` + Credible Exit:**
   - Blocks unilateral / hot-sequencer overwrites or revocations of `.governanceClawback` zones.
   - Blocks premature governance claw-backs before `timelockEpochs` elapses (`currentEpoch < noticeEpoch + timelockEpochs`).
   - Permits ONLY the cold Governance Quorum (`governanceQuorumAid ≠ activeKeyAddr`, sovereign
     `F9 20`/`F9 21`) to initiate a public `PendingClawback` with justification hash and execute it
     strictly after `timelockEpochs` — updating future bindings WITHOUT mutating historical proofs!
2. **`.irrevocable` & `.parentRevocable`:**
   - `.irrevocable` unconditionally rejects ANY ancestor overwrite, revocation, or claw-back.
   - `.parentRevocable` permits immediate monotonic `revokedAtEpoch` offboarding by parent admin.
3. **KERI `nextKeyDigest` Pre-Rotation:**
   - Key rotation unconditionally requires revealing `newKeyBytes` whose `B2M16` digest matches
     `auth.nextKeyDigest`, and refuses downgrades off sovereign Plane A (`F9 20`/`F9 21`).
4. **Strictly Monotonic `policySeq` (`CVE-2026-44544` Fix):**
   - Rejects any policy, delegation, or update envelope with `policySeq ≤ current`.
5. **Prefix Confinement, `validUntil` TTL, `.in.*` Global Isolation, & `EA 01` DRL Cited-Epoch Validity:**
   - Delegated writers & `EA 00` `DeviceCertV1` keys are strictly confined to their `Lean.Name` prefix.
   - Revoked `EA 00` certs fail at `citedEpoch ≥ revokedAtEpoch` while historical replay at
     `citedEpoch < revokedAtEpoch` remains valid!
   - Monotonic `SubtreePredicate` enforcement blocks `sorry`-tainted theorems under `.mathlib.*`
     and forbids sub-delegations from weakening an ancestor's predicate.

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512
open IxDE.IxNS.Wire

/-! ## 1. Structured Fail-Closed Authorization Errors -/

inductive AuthError where
  | wrongZoneAid (expected actual : Address)
  | epochSeqMismatch (expected actual : UInt64)
  | policySeqRollback (current proposed : UInt64)
  | weakSignatureAlg (alg : SigAlg)
  | unauthorizedSigner (signer : Address)
  | invalidSignature
  | unilateralClawbackBlocked (prefix_ : NsName)
  | clawbackMissingNotice (prefix_ : NsName)
  | clawbackTimelockNotElapsed (currentEpoch executeAfter : UInt64)
  | clawbackGovernanceKeyMismatch (expected actual : Address)
  | clawbackHotSequencerConflict
  | irrevocableOverwriteBlocked (prefix_ : NsName)
  | prefixOutOfScope (allowed target : NsName)
  | reservedLocalPrefixGlobal (name : NsName)
  | delegationExpired (validUntil citedEpoch : UInt64)
  | delegationNotYetValid (validFrom citedEpoch : UInt64)
  | delegationRevoked (revokedAt citedEpoch : UInt64)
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
  | protectedTombstoneBlocked (name : NsName)
  | delegationNotFound (prefix_ : NsName)
  | nameNotFound (name : NsName)
  | nameAlreadyExists (name : NsName)
  deriving BEq, Repr, Inhabited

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

def registerDeviceCert (st : ZoneState) (cert : DeviceCertV1) : ZoneState :=
  let addr := cert.address
  { st with deviceCerts := (addr, cert) :: st.deviceCerts.filter (fun p => p.1 != addr) }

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
    delegated writer operating on `target` at `citedEpoch`. -/
def validateDelegationWrite (deleg : IxNSDelegationClaim) (target : NsName)
    (citedEpoch : UInt64) : Except AuthError Unit :=
  if !deleg.prefix_.isPrefixOf target then
    .error (.prefixOutOfScope deleg.prefix_ target)
  else if citedEpoch < deleg.validFrom then
    .error (.delegationNotYetValid deleg.validFrom citedEpoch)
  else
    match deleg.validUntil with
    | some vu =>
      if citedEpoch > vu then .error (.delegationExpired vu citedEpoch)
      else
        match deleg.revokedAtEpoch with
        | some rv =>
          if citedEpoch ≥ rv then .error (.delegationRevoked rv citedEpoch)
          else .ok ()
        | none => .ok ()
    | none =>
      match deleg.revokedAtEpoch with
      | some rv =>
        if citedEpoch ≥ rv then .error (.delegationRevoked rv citedEpoch)
        else .ok ()
      | none => .ok ()

/-- Verify an `EA 00` `DeviceCertV1` at `citedEpoch` against owner's `IxNSAuthClaim` and optional
    `EA 01` `DeviceRevocationList`:
    - Verifies owner's root signature over `cert.signingDigest`.
    - Enforces `issuedAtEpoch ≤ citedEpoch ≤ validUntil`.
    - Enforces `EA 01` DRL with cited-epoch historical validity: rejects iff `revokedAt ≤ citedEpoch`,
      so historical signatures created at `citedEpoch < revokedAt` remain auditable & valid!
    - For live epochs (`isHistoricalReplay = false`), enforces `cert.minRevocationEpoch ≥ auth.deviceRevocationEpoch`.
    - Enforces strict `Lean.Name` prefix confinement (`cert.allowedPrefix.isPrefixOf target`). -/
def verifyDeviceCertAtEpoch (auth : IxNSAuthClaim) (drl? : Option DeviceRevocationList)
    (cert : DeviceCertV1) (citedEpoch : UInt64) (target : NsName)
    (verifyPq : PqSigVerifier) (isHistoricalReplay : Bool := false) : Except AuthError Unit :=
  if cert.ownerAid != auth.aid then
    .error (.unauthorizedSigner cert.ownerAid)
  else if !cert.ownerSig.alg.isSovereignHashOnly then
    .error (.weakSignatureAlg cert.ownerSig.alg)
  else if cert.ownerSig.signerKeyAddr != auth.activeKeyAddr then
    .error (.unauthorizedSigner cert.ownerSig.signerKeyAddr)
  else if !verifyPq cert.ownerSig.alg auth.activeKeyAddr cert.signingDigest cert.ownerSig.sigBytes then
    .error .deviceCertInvalidOwnerSig
  else if citedEpoch < cert.issuedAtEpoch then
    .error (.deviceCertNotYetValid cert.issuedAtEpoch citedEpoch)
  else if citedEpoch > cert.validUntil then
    .error (.deviceCertExpired cert.validUntil citedEpoch)
  else if !cert.allowedPrefix.isPrefixOf target then
    .error (.deviceCertPrefixOutOfScope cert.allowedPrefix target)
  else if !isHistoricalReplay && cert.minRevocationEpoch < auth.deviceRevocationEpoch then
    .error (.deviceCertRevocationEpochStale cert.minRevocationEpoch auth.deviceRevocationEpoch)
  else
    match drl? with
    | some drl =>
      if drl.ownerAid == auth.aid then
        if !drl.ownerSig.alg.isSovereignHashOnly ||
           !verifyPq drl.ownerSig.alg auth.activeKeyAddr drl.signingDigest drl.ownerSig.sigBytes then
          .error .drlInvalidOwnerSig
        else
          match drl.revokedAt? cert.deviceKeyAddr with
          | some revAt =>
            if citedEpoch ≥ revAt then .error (.deviceCertRevoked revAt citedEpoch)
            else .ok ()
          | none => .ok ()
      else .ok ()
    | none => .ok ()

/-- KERI pre-rotation validator (`IxNSAuthClaim`):
    1. Enforces strictly monotonic `newPolicySeq > auth.policySeq`.
    2. Refuses downgrading sovereign root off hash-only Plane A (`F9 20` / `F9 21`).
    3. Requires `auth.nextKeyDigest = some expected` AND `B2M16(newKeyBytes) == expected`! -/
def validateKeyRotation (auth : IxNSAuthClaim) (newKeyBytes : ByteArray)
    (newSigAlg : SigAlg) (newNextKeyDigest : Option Address) (newPolicySeq : UInt64) :
    Except AuthError IxNSAuthClaim :=
  if !(newPolicySeq > auth.policySeq) then
    .error (.policySeqRollback auth.policySeq newPolicySeq)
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
        let newKeyAddr := digestToAddress (hashWithPersonal DomainTag.ixNsPkHash.personal newKeyBytes)
        .ok {
          auth with
          activeKeyAddr := newKeyAddr
          activeSigAlg := newSigAlg
          nextKeyDigest := newNextKeyDigest
          keyEpoch := auth.keyEpoch + 1
          policySeq := newPolicySeq
        }

/-- Validate initiating a public timelocked `PendingClawback` on an existing `.governanceClawback`
    delegation. Blocks `.irrevocable`, blocks hot sequencers (requires distinct cold governance
    quorum with sovereign `F9 20`/`F9 21`), and enforces `executeAfterEpoch ≥ noticeEpoch + timelock`! -/
def validateInitiateClawback (parentAuth : IxNSAuthClaim) (existing : IxNSDelegationClaim)
    (notice : PendingClawback) (verifyPq : PqSigVerifier) : Except AuthError IxNSDelegationClaim :=
  match existing.covenant.governanceMode with
  | .irrevocable => .error (.irrevocableOverwriteBlocked existing.prefix_)
  | .parentRevocable =>
    -- `.parentRevocable` zones use direct `revokeDelegation`, not governance clawback
    .error (.unilateralClawbackBlocked existing.prefix_)
  | .governanceClawback timelockEpochs =>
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
      else if !verifyPq notice.quorumSig.alg govAid notice.noticeSigningDigest notice.quorumSig.sigBytes then
        .error .invalidSignature
      else
        .ok { existing with pendingClawback := some notice }

/-- Validate executing a governance claw-back OR parent overwrite/revocation of `existing` at
    `currentEpoch`:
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
                  else if !verifyPq qsig.alg govAid
                      (notice.execSigningDigest currentEpoch newPolicySeq) qsig.sigBytes then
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
  | .rotateKey _ _ _ _ => NsName.anonymous
  | .bumpDeviceRevocationEpoch _ _ => NsName.anonymous

private def applySingleOp (st : ZoneState) (citedEpoch : UInt64)
    (allowedPrefix : NsName) (isRootSigner : Bool) (verifyPq : PqSigVerifier)
    (op : IxNSUpdateOp) : Except AuthError ZoneState := do
  let tgt := opTargetPrefix op
  if !allowedPrefix.isPrefixOf tgt then
    throw (.prefixOutOfScope allowedPrefix tgt)
  match op with
  | .bind name proofAddr claimKind =>
    if name.isAnonymous then
      throw .anonymousRootMutationBlocked
    if !st.isLocalOverlay && name.isLocalIn then
      throw (.reservedLocalPrefixGlobal name)
    -- Cannot unilaterally overwrite or inject under a protected child delegation owned by another zone!
    for existing in st.coveringDelegations name do
      if existing.delegateAid != st.auth.aid && existing.covenant.governanceMode.isProtected then
        match existing.covenant.governanceMode with
        | .irrevocable => throw (.irrevocableOverwriteBlocked existing.prefix_)
        | .governanceClawback _ => throw (.unilateralClawbackBlocked existing.prefix_)
        | .parentRevocable => pure ()
    validateSubtreePredicates st.delegations name claimKind
    let st1 := { st with trie := st.trie.insert name proofAddr }
    return st1.setClaimKind name claimKind

  | .unbind name =>
    if name.isAnonymous then
      throw .anonymousRootMutationBlocked
    if !st.isLocalOverlay && name.isLocalIn then
      throw (.reservedLocalPrefixGlobal name)
    if st.isProtectedTarget name then
      throw (.protectedTombstoneBlocked name)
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
    if !st.isLocalOverlay && (oldName.isLocalIn || newName.isLocalIn) then
      throw (.reservedLocalPrefixGlobal newName)
    if st.isProtectedTarget oldName then
      throw (.protectedTombstoneBlocked oldName)
    let some proofAddr := st.trie.get oldName
      | throw (.nameNotFound oldName)
    if (st.trie.get newName).isSome then
      throw (.nameAlreadyExists newName)
    let ck := (st.findClaimKind? oldName).getD .revealBlob
    validateSubtreePredicates st.delegations newName ck
    let trie1 := (st.trie.delete oldName).insert newName proofAddr
    let st1 := { st with trie := trie1 }
    return (st1.removeClaimKind oldName).setClaimKind newName ck

  | .setDelegation claim =>
    if claim.prefix_.isAnonymous then
      throw .anonymousRootMutationBlocked
    if claim.parentAid != st.auth.aid then
      throw (.wrongZoneAid st.auth.aid claim.parentAid)
    if claim.covenant.governanceMode.isProtected && claim.covenant.allowLocalTombstone then
      throw (.invalidCovenant "protected zone cannot enable allowLocalTombstone")
    if !st.isLocalOverlay && claim.prefix_.isLocalIn then
      throw (.reservedLocalPrefixGlobal claim.prefix_)
    validateSubDelegationMonotonic st.delegations claim
    match st.findDelegation? claim.prefix_ with
    | some existing =>
      validateParentMutationOfChild st.auth existing citedEpoch claim.policySeq false none verifyPq
    | none =>
      if claim.pendingClawback.isSome then
        throw (.invalidCovenant "fresh delegation cannot carry pre-populated pendingClawback")
    let claimAddr := claim.address
    let st1 := st.upsertDelegation claim
    let st2 := { st1 with trie := st1.trie.insert claim.prefix_ claimAddr }
    return st2.setClaimKind claim.prefix_ .authorityClaim

  | .revokeDelegation prefix_ revokedAtEpoch newPolicySeq =>
    let some existing := st.findDelegation? prefix_
      | throw (.delegationNotFound prefix_)
    validateParentMutationOfChild st.auth existing citedEpoch newPolicySeq false none verifyPq
    let updated : IxNSDelegationClaim := {
      existing with
      policySeq := newPolicySeq
      revokedAtEpoch := some revokedAtEpoch
    }
    let st1 := st.upsertDelegation updated
    return { st1 with trie := st1.trie.insert prefix_ updated.address }

  | .initiateClawback prefix_ notice =>
    let some existing := st.findDelegation? prefix_
      | throw (.delegationNotFound prefix_)
    let updated ← validateInitiateClawback st.auth existing notice verifyPq
    let st1 := st.upsertDelegation updated
    return { st1 with trie := st1.trie.insert prefix_ updated.address }

  | .executeClawback prefix_ newPolicySeq quorumSig =>
    let some existing := st.findDelegation? prefix_
      | throw (.delegationNotFound prefix_)
    validateParentMutationOfChild st.auth existing citedEpoch newPolicySeq true (some quorumSig) verifyPq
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
        { existing with
          policySeq := newPolicySeq
          revokedAtEpoch := some citedEpoch
          pendingClawback := none }
    let st1 := st.upsertDelegation updated
    return { st1 with trie := st1.trie.insert prefix_ updated.address }

  | .rotateKey newKeyBytes newSigAlg newNextKeyDigest newPolicySeq =>
    if !isRootSigner then
      throw (.unauthorizedSigner st.auth.activeKeyAddr)
    let newAuth ← validateKeyRotation st.auth newKeyBytes newSigAlg newNextKeyDigest newPolicySeq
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

/-- Atomically authenticate and apply an `E8 23` `IxNSUpdateEnvelope` to `st`. -/
def applyUpdateEnvelope (st : ZoneState) (env : IxNSUpdateEnvelope)
    (verifyPq : PqSigVerifier) (isHistoricalReplay : Bool := false) :
    Except AuthError ZoneState := do
  if env.zoneAid != st.auth.aid then
    throw (.wrongZoneAid st.auth.aid env.zoneAid)
  if env.expectedEpochSeq != st.epochSeq then
    throw (.epochSeqMismatch st.epochSeq env.expectedEpochSeq)
  validatePolicySeq st.auth.policySeq env.policySeq

  -- Authenticate signer: either direct zone root key OR off-chain `EA 00` `DeviceCertV1`
  let (allowedPrefix, isRootSigner) ←
    match env.signerCertAddr? with
    | none =>
      if env.sig.signerKeyAddr != st.auth.activeKeyAddr then
        throw (.unauthorizedSigner env.sig.signerKeyAddr)
      if env.sig.alg != st.auth.activeSigAlg then
        throw (.weakSignatureAlg env.sig.alg)
      if !verifyPq env.sig.alg st.auth.activeKeyAddr env.signingDigest env.sig.sigBytes then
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
      verifyDeviceCertAtEpoch st.auth st.drl cert env.citedEpoch cert.allowedPrefix verifyPq isHistoricalReplay
      if !verifyPq env.sig.alg cert.deviceKeyAddr env.signingDigest env.sig.sigBytes then
        throw .invalidSignature
      pure (cert.allowedPrefix, false)

  let mut curSt := st
  for op in env.ops do
    curSt ← applySingleOp curSt env.citedEpoch allowedPrefix isRootSigner verifyPq op
  return {
    curSt with
    epochSeq := curSt.epochSeq + 1
    auth := { curSt.auth with policySeq := max curSt.auth.policySeq env.policySeq }
  }

end IxDE.IxNS
