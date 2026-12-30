import Ix.Address
import Ix.TagRegistry
import Ix.Version
import IxDE.IxNS.Hcbpt
import IxDE.IxNS.Types
import IxDE.IxNS.Transition

/-!
# `IxDE.IxNS.Notary` — Stage-0b Blind `ixde-notary`, `409 Conflict`, High-Water-Mark & Equivocation Fraud Proofs

Implements the production-hardened Stage-0b blind team notary (`docs/0.7-ixns-plan.md` §§3.2, 5, 6.1):
1. **Real Post-Quantum Cryptography (`P0-1`, ZERO keyless `mkTestSig`/`testSigVerifier`!):**
   - Generates notary keys strictly from OS CSPRNG (`/dev/urandom`) into `0600` secret key files.
   - Signs `EA 07` checkpoints with real `Cryptix.BlackQuartz` (`F9 20` `SLH-DSA-BLAKE2b-256s` or
     `F9 21` `SLH-DSA-SHAKE-256s`) with CSPRNG hedged `optRand` and mandatory verify-after-sign!
   - Verifies zone submission authorization and fraud proofs strictly with real `mkPqSigVerifier`.
2. **Authenticated `submit` & Validated Persistence (`P1-4`, `P2-1`, `P2-2`):**
   - Requires every submitting `zoneAid` to be registered in `NotaryState.authorizedZones` and to
     carry a valid sovereign `.localSelfSigned` zone-owner signature (zero unauthenticated hijack!).
   - Enforces `epochSeq == 1` on genesis unless explicitly configured (`P2-2`).
   - Uses disjoint 12-byte binary sub-magics (`P2-1`) and full row/checkpoint/duplicate-`zoneAid`
     cross-checks in `decodeCanonical` (`P1-4`).
   - Persists atomically via `O_CREAT|O_EXCL` unique tmp file + `fsync(file)` + `rename` + `fsync(dir)`
     under an exclusive lockfile covering `load → validate → sign → save` (`P1-4`).
3. **Pinned-Notary Hash-Chained Client HWM (`P1-3`):**
   - `ClientHwmTable.checkAndAdvance` enforces pinned `notaryAid` AND `prevCheckpoint` hash-chain
     linkage across ALL branches including `cp.epochSeq > prev.seenEpoch`!

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open IxDE.IxNS.Wire

/-- Disjoint 12-byte sub-magic (`0xFFFFFFFF || "IXNSNOT\x01"`) under `E9 0B` (`eventsLog`),
    eliminating any prefix collision with `Episode.lean` or `Store/Core.lean` (`P2-1`). -/
def NOTARY_STATE_MAGIC : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0x49, 0x58, 0x4E, 0x53, 0x4E, 0x4F, 0x54, 0x01]

/-- Disjoint 12-byte sub-magic (`0xFFFFFFFF || "IXNSEQV\x01"`) under `E9 0F` (`toolReport`),
    eliminating any prefix collision with `Console/Repl.lean` (`P2-1`). -/
def FRAUD_PROOF_MAGIC : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0x49, 0x58, 0x4E, 0x53, 0x45, 0x51, 0x56, 0x01]

/-- Disjoint 12-byte magic (`0xFFFFFFFF || "IXNSKEY\x01"`) for `0600` notary secret key files (`P0-1`). -/
def NOTARY_KEYFILE_MAGIC : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0x49, 0x58, 0x4E, 0x53, 0x4B, 0x45, 0x59, 0x01]

private def stripPrefixBytes (pfx bs : List UInt8) : Option (List UInt8) :=
  match pfx, bs with
  | [], rest => some rest
  | a :: as, b :: rest => if a == b then stripPrefixBytes as rest else none
  | _ :: _, [] => none

/-! ## 1. Blind Notary State Machine (1 Opaque Row per `zoneAid`) -/

/-- One opaque row per `zoneAid` inside the Stage-0b blind `ixde-notary`. -/
structure NotaryRow where
  zoneAid              : Address
  latestEpochSeq       : UInt64
  latestCheckpointAddr : Address
  latestCheckpoint     : EpochCheckpointV1
  deriving BEq, Repr, Inhabited

/-- Registered zone entry binding `zoneAid` to its authorized sovereign zone owner public key. -/
structure AuthorizedZoneEntry where
  zoneAid      : Address
  ownerPubKey  : ByteArray
  deriving Repr, Inhabited

namespace AuthorizedZoneEntry

def beq (a b : AuthorizedZoneEntry) : Bool :=
  a.zoneAid == b.zoneAid && a.ownerPubKey.data == b.ownerPubKey.data

instance : BEq AuthorizedZoneEntry := ⟨AuthorizedZoneEntry.beq⟩

def ownerKeyAddr (e : AuthorizedZoneEntry) : Address :=
  pkToKeyAddr e.ownerPubKey

end AuthorizedZoneEntry

/-- Programmable zone sequencing policy registered with the blind `ixde-notary`
    (`docs/0.7-ixns-plan.md` §§1.3, 6.2 — exact `Valus` sequencing/timing/DA bridge).
    The notary NEVER interprets child state internals: it only checks the parent zone's
    authoritative monotonic `EA 07` checkpoint (`parentEpoch`, `parentCheckpointAddr`),
    ancestor `inheritedPredicate` monotonicity, `oldState → newState` linkage, and the
    `O(1)` transition proof! -/
structure ProgrammableZoneBinding where
  zoneAid            : Address
  zonePrefix         : IxNsName
  parentZoneAid      : Address
  inheritedPredicate : SubtreePredicate := .any
  transitionPolicy   : TransitionPolicy := .builtinAuth
  isLocalOverlay     : Bool := false
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ProgrammableZoneBinding

def encodeBytes (b : ProgrammableZoneBinding) : Except String (List UInt8) := do
  let zBs ← encAddr64 b.zoneAid
  let pfxBs ← b.zonePrefix.encodeBytes
  let parBs ← encAddr64 b.parentZoneAid
  let predBs ← b.inheritedPredicate.encodeBytes
  let polBs ← b.transitionPolicy.encodeBytes
  return zBs ++ pfxBs ++ parBs ++ predBs ++ polBs ++ encBool b.isLocalOverlay

def decodeBytes (bs : List UInt8) : Option (ProgrammableZoneBinding × List UInt8) := do
  let (zoneAid, r1) ← decAddr64 bs
  let (zonePrefix, r2) ← NsName.decodeBytes r1
  let (parentZoneAid, r3) ← decAddr64 r2
  let (inheritedPredicate, r4) ← SubtreePredicate.decodeBytes r3
  let (transitionPolicy, r5) ← TransitionPolicy.decodeBytes r4
  let (isLocalOverlay, r6) ← decBool r5
  return ({ zoneAid, zonePrefix, parentZoneAid, inheritedPredicate,
            transitionPolicy, isLocalOverlay }, r6)

end ProgrammableZoneBinding

/-- Pure in-memory state of a Stage-0b blind `ixde-notary` (`1 row / zoneAid`),
    extended with optional Phase-2 `zonePolicies` for programmable `ZoneTransitionFn` zones. -/
structure NotaryState where
  notaryAid       : Address
  notaryAlg       : SigAlg := .slhDsaBlake2b256s
  notaryPubKey    : ByteArray := ByteArray.empty
  authorizedZones : List AuthorizedZoneEntry := []
  rows            : List NotaryRow := []
  zonePolicies    : List ProgrammableZoneBinding := []
  deriving Repr, Inhabited

namespace NotaryState

def beq (a b : NotaryState) : Bool :=
  a.notaryAid == b.notaryAid &&
  a.notaryAlg == b.notaryAlg &&
  a.notaryPubKey.data == b.notaryPubKey.data &&
  a.authorizedZones == b.authorizedZones &&
  a.rows == b.rows &&
  a.zonePolicies == b.zonePolicies

instance : BEq NotaryState := ⟨NotaryState.beq⟩

/-- HTTP-aligned structured notary response (`200 OK` | `409 Conflict` + latest `EA 07` | `400`). -/
inductive _root_.IxDE.IxNS.NotaryResponse where
  | ok200 (signedCheckpoint : EpochCheckpointV1)
  | conflict409 (latestCheckpoint : EpochCheckpointV1) (reason : String)
  | rejected400 (reason : String)
  deriving BEq, Repr, Inhabited

/-- Fail-closed notary signer callback `(alg, notaryAid, signingDigest) → Except String PqSignature`. -/
abbrev _root_.IxDE.IxNS.NotarySigner := SigAlg → Address → Address → Except String PqSignature

/-- Validate that `notaryPubKey` is a genuine sovereign PQ public key matching `notaryAid`
    (rejects zero/placeholder keys fail-closed, `P0-1`!). -/
def hasValidNotaryIdentity (st : NotaryState) : Bool :=
  st.notaryAlg.isSovereignHashOnly &&
  st.notaryPubKey.size == st.notaryAlg.expectedPkBytes &&
  pkToKeyAddr st.notaryPubKey == st.notaryAid

/-- Initialize a `NotaryState` strictly from a real sovereign PQ public key (`P0-1`). -/
def init (notaryPubKey : ByteArray) (notaryAlg : SigAlg := .slhDsaBlake2b256s) :
    Except String NotaryState := do
  if !notaryAlg.isSovereignHashOnly then
    throw "notary init: algorithm must be sovereign hash-only (F9 20/21)"
  if notaryPubKey.size != notaryAlg.expectedPkBytes then
    throw s!"notary init: invalid notary public key size {notaryPubKey.size} (expected {notaryAlg.expectedPkBytes})"
  let aid := pkToKeyAddr notaryPubKey
  return { notaryAid := aid, notaryAlg, notaryPubKey, authorizedZones := [], rows := [] }

def findAuthorizedZone? (st : NotaryState) (zoneAid : Address) : Option AuthorizedZoneEntry :=
  st.authorizedZones.find? (fun z => z.zoneAid == zoneAid)

/-- Register an authorized zone `(zoneAid, ownerPubKey)` in the notary allowlist (`P1-4`:
    eliminates unauthenticated first-writer hijack!). Refuses silent overwrite of an existing zone. -/
def registerZone (st : NotaryState) (zoneAid : Address) (ownerPubKey : ByteArray) :
    Except String NotaryState := do
  if zoneAid.hash.size != 64 then
    throw s!"notary registerZone: malformed zoneAid width {zoneAid.hash.size}"
  if ownerPubKey.size != Cryptix.BlackQuartz.pkBytes then
    throw s!"notary registerZone: invalid sovereign zone public key width {ownerPubKey.size} (expected {Cryptix.BlackQuartz.pkBytes})"
  if (st.findAuthorizedZone? zoneAid).isSome then
    throw "notary registerZone: zoneAid is already registered"
  return { st with authorizedZones := { zoneAid, ownerPubKey } :: st.authorizedZones }

def findRow? (st : NotaryState) (zoneAid : Address) : Option NotaryRow :=
  st.rows.find? (fun r => r.zoneAid == zoneAid)

def findZonePolicy? (st : NotaryState) (zoneAid : Address) : Option ProgrammableZoneBinding :=
  st.zonePolicies.find? (fun p => p.zoneAid == zoneAid)

/-- Detect any parent-zone cycle (including self-cycles `A → A` and multi-hop cycles `A → B → A`)
    starting at `startZone` across `policies` (`P2-5`). -/
def hasParentPolicyCycle (policies : List ProgrammableZoneBinding) (startZone : Address) : Bool :=
  let rec go (fuel : Nat) (cur : Address) (visited : List Address) : Bool :=
    match fuel with
    | 0 => true
    | fuel' + 1 =>
      match policies.find? (fun p => p.zoneAid == cur) with
      | none => false
      | some pol =>
        if visited.contains pol.parentZoneAid then true
        else go fuel' pol.parentZoneAid (pol.parentZoneAid :: visited)
  go (policies.length + 1) startZone [startZone]

/-- Register a Phase-2 programmable zone policy binding on this blind notary (fail-closed):
    - `zoneAid` AND `parentZoneAid` MUST already be registered in `authorizedZones` (`P2-5`).
    - Rejects duplicate policies, `.in.*` / `isLocalOverlay := true` policies on a shared team
      notary, anonymous `.`, and ANY parent-zone cycle (self-cycle or multi-hop cycle, `P2-5`)!
    - Validates `transitionPolicy` via `validateTransitionPolicyCovenant` (rejecting `.localFuelBounded`,
      zero `fnAddr`, and zero `vkDigest`)! -/
def registerProgrammableZone (st : NotaryState) (binding : ProgrammableZoneBinding) :
    Except String NotaryState := do
  if (st.findAuthorizedZone? binding.zoneAid).isNone then
    throw "notary registerProgrammableZone: zoneAid is not registered in authorizedZones"
  if (st.findZonePolicy? binding.zoneAid).isSome then
    throw "notary registerProgrammableZone: policy already registered for zoneAid"
  if binding.parentZoneAid.hash.size != 64 then
    throw s!"notary registerProgrammableZone: malformed parentZoneAid width {binding.parentZoneAid.hash.size}"
  if (st.findAuthorizedZone? binding.parentZoneAid).isNone then
    throw "notary registerProgrammableZone: parentZoneAid is not registered in authorizedZones"
  if binding.parentZoneAid == binding.zoneAid then
    throw "notary registerProgrammableZone: parentZoneAid cannot equal zoneAid (self-cycle rejected)"
  if binding.isLocalOverlay then
    throw "notary registerProgrammableZone: team notary rejects isLocalOverlay = true policies"
  if binding.zonePrefix.isAnonymous then
    throw "notary registerProgrammableZone: programmable child zonePrefix cannot be anonymous root `.`"
  if binding.zonePrefix.isReservedLocal then
    throw "notary registerProgrammableZone: team notary rejects reserved .in/.in.* local zonePrefix"
  match validateTransitionPolicyCovenant binding.isLocalOverlay binding.zonePrefix binding.transitionPolicy with
  | .error e => throw s!"notary registerProgrammableZone: invalid transitionPolicy: {repr e}"
  | .ok () => pure ()
  let newPolicies := binding :: st.zonePolicies
  if hasParentPolicyCycle newPolicies binding.zoneAid then
    throw "notary registerProgrammableZone: parentZoneAid creates a cycle in zonePolicies"
  return { st with zonePolicies := newPolicies }

/-- Derive the authoritative `TransitionCtx` for a registered programmable child zone directly
    from its parent zone's latest notarized `EA 07` row (stamping monotonic `parentEpoch` and
    `parentCheckpointAddr`!). -/
def deriveTransitionCtx (st : NotaryState) (zoneAid : Address)
    (forcedQueueOverride? : Option Address := none) : Except String TransitionCtx := do
  let some binding := st.findZonePolicy? zoneAid
    | throw "notary deriveTransitionCtx: zoneAid has no registered programmable policy"
  let some parentRow := st.findRow? binding.parentZoneAid
    | throw "notary deriveTransitionCtx: parent zone has no notarized EA 07 checkpoint"
  TransitionCtx.fromParentCheckpoint parentRow.latestCheckpoint binding.inheritedPredicate
    binding.zonePrefix forcedQueueOverride?

/-- Stamp `milestoneProofAddr := some evAddr` and succinct `starkVkDigest` onto a child `EA 07`
    checkpoint proposal before zone-owner signing (zero breaking wire change to `EA 07`!). -/
def prepareProgrammableProposal (policy : TransitionPolicy) (cp : EpochCheckpointV1)
    (evidence : ZoneTransitionEvidence) : Except String EpochCheckpointV1 := do
  match policy with
  | .builtinAuth => throw "prepareProgrammableProposal: expected .custom TransitionPolicy"
  | .custom _ mode =>
    let evAddr ← evidence.address
    return {
      cp with
      milestoneProofAddr := some evAddr
      starkVkDigest := mode.vkDigest?
    }

private def upsertRow (st : NotaryState) (row : NotaryRow) : NotaryState :=
  { st with rows := row :: st.rows.filter (fun r => r.zoneAid != row.zoneAid) }

/-- Public-key lookup across this notary's own key and all registered authorized zone keys. -/
def pkLookup (st : NotaryState) : Address → Option ByteArray := fun keyAddr =>
  if keyAddr == st.notaryAid then some st.notaryPubKey
  else
    match st.authorizedZones.find? (fun z => z.ownerKeyAddr == keyAddr) with
    | some z => some z.ownerPubKey
    | none => none

/-- Real PQ verifier backed by this notary's registered public keys (`P0-1`). -/
def realVerifier (st : NotaryState) : PqSigVerifier :=
  mkPqSigVerifier st.pkLookup

/-- Verify that an incoming `proposed` `EA 07` carries a valid sovereign `.localSelfSigned`
    signature from the authorized owner key registered for `proposed.zoneAid` (`P1-4`). -/
def verifyZoneSubmissionAuth (st : NotaryState) (proposed : EpochCheckpointV1)
    (verifyZoneSig : PqSigVerifier) : Except String Unit := do
  let some az := st.findAuthorizedZone? proposed.zoneAid
    | throw "unauthorized zoneAid (not registered in notary authorizedZones)"
  let propDig ← proposed.signingDigest
  match proposed.finality with
  | .localSelfSigned zoneSig =>
    if !zoneSig.alg.isSovereignHashOnly then
      throw "zone submission signature must be sovereign hash-only (F9 20/21)"
    if zoneSig.signerKeyAddr != az.ownerKeyAddr then
      throw "zone submission signerKeyAddr does not match registered zone owner key"
    if !verifyZoneSig zoneSig.alg az.ownerKeyAddr propDig zoneSig.sigBytes then
      throw "invalid zone owner signature on proposed EA 07 checkpoint"
    pure ()
  | _ =>
    throw "proposed EA 07 must carry zone owner localSelfSigned authorization"

/-- Submit a candidate `EA 07` checkpoint for `zoneAid` to the blind `ixde-notary`:
    - Verifies genuine sovereign notary identity (`hasValidNotaryIdentity`, `P0-1`).
    - Authenticates the submitting zone owner against `authorizedZones` (`P1-4`).
    - First submission for `zoneAid`: requires `epochSeq == 1` (unless `allowArbitraryGenesisSeq`,
      `P2-2`) and `prevCheckpoint = none`.
    - Subsequent submissions: enforces `proposed.epochSeq == latest.epochSeq + 1`,
      `proposed.prevCheckpoint == some latestCheckpointAddr`, and matching `genesisStateRoot`!
    - Any rollback (`epochSeq ≤ latestEpochSeq`), race, or stale `prevCheckpoint` returns
      **`NotaryResponse.conflict409 latest.latestCheckpoint`** without mutating notary state! -/
def submitCheckpoint (st : NotaryState) (proposed : EpochCheckpointV1)
    (verifyZoneSig : PqSigVerifier)
    (signFn : NotarySigner)
    (allowArbitraryGenesisSeq : Bool := false) : NotaryState × NotaryResponse :=
  if !st.hasValidNotaryIdentity then
    (st, .rejected400 "notary identity invalid (requires sovereign F9 20/21 key matching notaryAid)")
  else if proposed.version != 0x0006 && proposed.version != 0x0100 then
    (st, .rejected400 s!"unsupported checkpoint version {proposed.version}")
  else
    match st.verifyZoneSubmissionAuth proposed verifyZoneSig with
    | .error e => (st, .rejected400 e)
    | .ok () =>
      match proposed.signingDigest with
      | .error e => (st, .rejected400 e)
      | .ok propDig =>
        match st.findRow? proposed.zoneAid with
        | none =>
          if !allowArbitraryGenesisSeq && proposed.epochSeq != 1 then
            (st, .rejected400 s!"genesis checkpoint epochSeq must be 1, got {proposed.epochSeq}")
          else if proposed.epochSeq == 0 then
            (st, .rejected400 "genesis checkpoint epochSeq must be >= 1")
          else if proposed.prevCheckpoint.isSome then
            (st, .rejected400 "genesis checkpoint cannot carry prevCheckpoint")
          else
            match signFn st.notaryAlg st.notaryAid propDig with
            | .error e => (st, .rejected400 s!"notary signing failed: {e}")
            | .ok sig =>
              let signed : EpochCheckpointV1 :=
                { proposed with finality := .singleNotary st.notaryAid sig }
              match signed.address with
              | .error e => (st, .rejected400 e)
              | .ok cpAddr =>
                let row : NotaryRow := {
                  zoneAid := proposed.zoneAid
                  latestEpochSeq := signed.epochSeq
                  latestCheckpointAddr := cpAddr
                  latestCheckpoint := signed
                }
                (st.upsertRow row, .ok200 signed)
        | some latest =>
          if proposed.epochSeq ≤ latest.latestEpochSeq then
            (st, .conflict409 latest.latestCheckpoint
              s!"rollback/stale epochSeq {proposed.epochSeq} <= latest {latest.latestEpochSeq}")
          else if proposed.epochSeq.toNat != latest.latestEpochSeq.toNat + 1 then
            (st, .conflict409 latest.latestCheckpoint
              s!"non-sequential epochSeq {proposed.epochSeq}, expected {latest.latestEpochSeq.toNat + 1}")
          else if proposed.prevCheckpoint != some latest.latestCheckpointAddr then
            (st, .conflict409 latest.latestCheckpoint
              "prevCheckpoint mismatch against latest signed EA 07")
          else if proposed.genesisStateRoot != latest.latestCheckpoint.genesisStateRoot then
            (st, .conflict409 latest.latestCheckpoint
              "genesisStateRoot mismatch against zone genesis")
          else
            match signFn st.notaryAlg st.notaryAid propDig with
            | .error e => (st, .rejected400 s!"notary signing failed: {e}")
            | .ok sig =>
              let signed : EpochCheckpointV1 :=
                { proposed with finality := .singleNotary st.notaryAid sig }
              match signed.address with
              | .error e => (st, .rejected400 e)
              | .ok cpAddr =>
                let row : NotaryRow := {
                  zoneAid := proposed.zoneAid
                  latestEpochSeq := signed.epochSeq
                  latestCheckpointAddr := cpAddr
                  latestCheckpoint := signed
                }
                (st.upsertRow row, .ok200 signed)

/-- Submit a candidate `EA 07` checkpoint for a zone that may use EITHER Gate `G3` fast-path
    `.builtinAuth` OR Phase-2 programmable `.custom fnAddr proofMode` (`docs/0.7-ixns-plan.md` §6.2):
    - For `.builtinAuth` (or zones without a custom policy): runs the canonical Gate `G3` fast-path
      `submitCheckpoint` with zero overhead.
    - For `.custom fnAddr proofMode`:
      1. Authenticates notary identity, checkpoint version, and zone-owner PQ signature.
      2. Enforces monotonic `epochSeq` & `prevCheckpoint` linkage — ANY rollback (`epochSeq ≤ latest`)
         returns `(st, .conflict409 latest.latestCheckpoint ...)` without mutating `st`!
      3. Looks up the authoritative parent zone's latest `EA 07` row in `st` (stamping/checking
         monotonic `parentEpoch`, `parentCheckpointAddr`, `parentForcedQueueRoot`).
      4. Verifies `proposed.milestoneProofAddr == some evAddr` and succinct `proposed.starkVkDigest`.
      5. Runs `verifyBlindNotaryTransition` (`O(1)` transition STARK/WHIR proof or `.in.*`-only local
         trace) completely **blind to child state internals**, matching the exact `Valus`
         sequencing/timing/DA contract! -/
def submitProgrammableCheckpoint (st : NotaryState) (proposed : EpochCheckpointV1)
    (evidence? : Option ZoneTransitionEvidence)
    (verifyZoneSig : PqSigVerifier)
    (proofVerifier : TransitionProofVerifier)
    (signFn : NotarySigner)
    (allowArbitraryGenesisSeq : Bool := false)
    (forcedQueueOverride? : Option Address := none) : NotaryState × NotaryResponse :=
  match st.findZonePolicy? proposed.zoneAid with
  | none =>
    st.submitCheckpoint proposed verifyZoneSig signFn allowArbitraryGenesisSeq
  | some binding =>
    match binding.transitionPolicy with
    | .builtinAuth =>
      st.submitCheckpoint proposed verifyZoneSig signFn allowArbitraryGenesisSeq
    | .custom _ expectedMode =>
      if !st.hasValidNotaryIdentity then
        (st, .rejected400 "notary identity invalid (requires sovereign F9 20/21 key matching notaryAid)")
      else if proposed.version != 0x0006 && proposed.version != 0x0100 then
        (st, .rejected400 s!"unsupported checkpoint version {proposed.version}")
      else
        match st.verifyZoneSubmissionAuth proposed verifyZoneSig with
        | .error e => (st, .rejected400 e)
        | .ok () =>
          match proposed.signingDigest with
          | .error e => (st, .rejected400 e)
          | .ok propDig =>
            let seqCheck : Except NotaryResponse Address :=
              match st.findRow? proposed.zoneAid with
              | none =>
                if !allowArbitraryGenesisSeq && proposed.epochSeq != 1 then
                  .error (.rejected400 s!"genesis checkpoint epochSeq must be 1, got {proposed.epochSeq}")
                else if proposed.epochSeq == 0 then
                  .error (.rejected400 "genesis checkpoint epochSeq must be >= 1")
                else if proposed.prevCheckpoint.isSome then
                  .error (.rejected400 "genesis checkpoint cannot carry prevCheckpoint")
                else
                  .ok proposed.genesisStateRoot
              | some latest =>
                if proposed.epochSeq ≤ latest.latestEpochSeq then
                  .error (.conflict409 latest.latestCheckpoint
                    s!"rollback/stale epochSeq {proposed.epochSeq} <= latest {latest.latestEpochSeq}")
                else if proposed.epochSeq.toNat != latest.latestEpochSeq.toNat + 1 then
                  .error (.conflict409 latest.latestCheckpoint
                    s!"non-sequential epochSeq {proposed.epochSeq}, expected {latest.latestEpochSeq.toNat + 1}")
                else if proposed.prevCheckpoint != some latest.latestCheckpointAddr then
                  .error (.conflict409 latest.latestCheckpoint
                    "prevCheckpoint mismatch against latest signed EA 07")
                else if proposed.genesisStateRoot != latest.latestCheckpoint.genesisStateRoot then
                  .error (.conflict409 latest.latestCheckpoint
                    "genesisStateRoot mismatch against zone genesis")
                else
                  .ok latest.latestCheckpoint.stateRoot
            match seqCheck with
            | .error resp => (st, resp)
            | .ok expectedOldState =>
              match evidence? with
              | none =>
                (st, .rejected400 "programmable zone transition requires ZoneTransitionEvidence")
              | some ev =>
                match st.findRow? binding.parentZoneAid with
                | none =>
                  (st, .rejected400 "parent zone has no notarized EA 07 checkpoint for parentEpoch binding")
                | some parentRow =>
                  match ev.address with
                  | .error e => (st, .rejected400 s!"invalid ZoneTransitionEvidence encoding: {e}")
                  | .ok evAddr =>
                    if proposed.milestoneProofAddr != some evAddr then
                      (st, .rejected400 "proposed EA 07 milestoneProofAddr does not bind ZoneTransitionEvidence")
                    else if (match expectedMode.vkDigest? with
                             | some vk => proposed.starkVkDigest != some vk
                             | none => false) then
                      (st, .rejected400 "proposed EA 07 starkVkDigest does not match TransitionProofMode vkDigest")
                    else
                      match verifyBlindNotaryTransition
                          parentRow.latestCheckpoint binding.parentZoneAid binding.zonePrefix
                          binding.inheritedPredicate binding.transitionPolicy binding.isLocalOverlay
                          expectedOldState proposed.stateRoot ev proofVerifier forcedQueueOverride? with
                      | .error te =>
                        (st, .rejected400 s!"programmable transition verification failed: {repr te}")
                      | .ok () =>
                        match signFn st.notaryAlg st.notaryAid propDig with
                        | .error e => (st, .rejected400 s!"notary signing failed: {e}")
                        | .ok sig =>
                          let signed : EpochCheckpointV1 :=
                            { proposed with finality := .singleNotary st.notaryAid sig }
                          match signed.address with
                          | .error e => (st, .rejected400 e)
                          | .ok cpAddr =>
                            let row : NotaryRow := {
                              zoneAid := proposed.zoneAid
                              latestEpochSeq := signed.epochSeq
                              latestCheckpointAddr := cpAddr
                              latestCheckpoint := signed
                            }
                            (st.upsertRow row, .ok200 signed)

/-- Canonical binary serialization of `NotaryState` for disk persistence (ZERO JSON, `P2-1`).
    Zero breaking wire change: when `zonePolicies` is empty, emits bit-exact Gate `G3` bytes;
    when non-empty, appends extension tag `0x02` followed by canonical `zonePolicies`. -/
def encodeCanonical (st : NotaryState) : Except String ByteArray := do
  if !st.hasValidNotaryIdentity then
    throw "notaryState: refusing to encode invalid/placeholder notary identity"
  let nAidBs ← encAddr64 st.notaryAid
  let nPkBs ← encBytes st.notaryPubKey
  let azBs ← encList (fun az => do
    let zBs ← encAddr64 az.zoneAid
    let pkBs ← encBytes az.ownerPubKey
    return zBs ++ pkBs) st.authorizedZones
  let rowBs ← encList (fun r => do
    let zBs ← encAddr64 r.zoneAid
    let aBs ← encAddr64 r.latestCheckpointAddr
    let cpRaw ← r.latestCheckpoint.encodeCanonical
    let cpBs ← encBytes cpRaw
    return zBs ++ encU64LE r.latestEpochSeq ++ aBs ++ cpBs) st.rows
  let polTail : List UInt8 ←
    if st.zonePolicies.isEmpty then pure []
    else do
      let pBs ← encList ProgrammableZoneBinding.encodeBytes st.zonePolicies
      pure (0x02 :: pBs)
  let hdr : List UInt8 :=
    encTagHeader .eventsLog ++ NOTARY_STATE_MAGIC ++
      nAidBs ++ [st.notaryAlg.subByte] ++ nPkBs ++ azBs ++ rowBs ++ polTail
  return ByteArray.mk hdr.toArray

private def decAuthZone (bs : List UInt8) : Option (AuthorizedZoneEntry × List UInt8) := do
  let (zoneAid, r1) ← decAddr64 bs
  let (ownerPubKey, r2) ← decBytes r1
  return ({ zoneAid, ownerPubKey }, r2)

private def decNotaryRow (bs : List UInt8) : Option (NotaryRow × List UInt8) := do
  let (zoneAid, r1) ← decAddr64 bs
  let (latestEpochSeq, r2) ← decU64LE r1
  let (latestCheckpointAddr, r3) ← decAddr64 r2
  let (cpRaw, r4) ← decBytes r3
  match EpochCheckpointV1.decodeCanonical cpRaw with
  | .ok cp => some ({ zoneAid, latestEpochSeq, latestCheckpointAddr, latestCheckpoint := cp }, r4)
  | .error _ => none

/-- Fail-closed decoder with FULL row/checkpoint/identity/duplicate AND PQ-signature cross-checks
    (`P1-4`, `P2-3`). Defaults to `st.realVerifier` (real PQ verification of every stored row's
    `EA 07` signature against `st.notaryPubKey`!). -/
def decodeCanonical (bytes : ByteArray) (verifyPq? : Option PqSigVerifier := none) :
    Except String NotaryState := do
  let body ← stripTagHeader .eventsLog bytes
  let some rest := stripPrefixBytes NOTARY_STATE_MAGIC body
    | throw "notaryState: missing disjoint binary notary magic header"
  let st ← finishDecode "notaryState" (do
    let (notaryAid, r1) ← decAddr64 rest
    let (algB, r2) ← decU8 r1
    let notaryAlg ← SigAlg.ofSubByte? algB
    let (notaryPubKey, r3) ← decBytes r2
    let (authorizedZones, r4) ← decList decAuthZone r3
    let (rows, r5) ← decList decNotaryRow r4
    let (zonePolicies, r6) ← match r5 with
      | [] => some ([], [])
      | 0x02 :: rPol =>
        match decList ProgrammableZoneBinding.decodeBytes rPol with
        | some ([], _) => none  -- Reject non-canonical empty extension trailer!
        | some (pols, restPol) => some (pols, restPol)
        | none => none
      | _ => none
    return ({ notaryAid, notaryAlg, notaryPubKey, authorizedZones, rows, zonePolicies }, r6))
  if !st.hasValidNotaryIdentity then
    throw "notaryState: invalid notaryAlg/notaryPubKey/notaryAid binding"
  let verifyRowSig : PqSigVerifier := verifyPq?.getD st.realVerifier
  -- Reject duplicate zoneAid in authorizedZones
  let mut seenAuth : List Address := []
  for az in st.authorizedZones do
    if az.ownerPubKey.size != Cryptix.BlackQuartz.pkBytes then
      throw "notaryState: malformed authorized zone public key size"
    if seenAuth.contains az.zoneAid then
      throw "notaryState: duplicate zoneAid in authorizedZones"
    seenAuth := az.zoneAid :: seenAuth
  -- Reject duplicate zoneAid in rows AND cross-check every row + PQ signature against its embedded checkpoint!
  let mut seenRows : List Address := []
  for r in st.rows do
    if seenRows.contains r.zoneAid then
      throw "notaryState: duplicate zoneAid row rejected"
    seenRows := r.zoneAid :: seenRows
    if !seenAuth.contains r.zoneAid then
      throw "notaryState: row zoneAid is not registered in authorizedZones"
    if r.latestCheckpoint.zoneAid != r.zoneAid then
      throw "notaryState: row latestCheckpoint.zoneAid mismatch"
    if r.latestCheckpoint.epochSeq != r.latestEpochSeq then
      throw "notaryState: row latestCheckpoint.epochSeq mismatch"
    if r.latestEpochSeq == 0 then
      throw "notaryState: row latestEpochSeq must be >= 1"
    let actualAddr ← r.latestCheckpoint.address
    if actualAddr != r.latestCheckpointAddr then
      throw "notaryState: forged row latestCheckpointAddr mismatch"
    match r.latestCheckpoint.finality with
    | .singleNotary nAid sig =>
      if nAid != st.notaryAid || sig.signerKeyAddr != st.notaryAid || sig.alg != st.notaryAlg then
        throw "notaryState: row checkpoint finality does not match notary identity"
      let cpDigest ← r.latestCheckpoint.signingDigest
      if !verifyRowSig sig.alg st.notaryAid cpDigest sig.sigBytes then
        throw "notaryState: row checkpoint PQ signature verification failed on DB load"
    | _ =>
      throw "notaryState: row checkpoint finality must be singleNotary"
  -- Validate Phase-2 `zonePolicies` cross-checks (no duplicates, authorized zones, acyclic, valid policy)
  let mut seenPols : List Address := []
  for zb in st.zonePolicies do
    if seenPols.contains zb.zoneAid then
      throw "notaryState: duplicate zoneAid in zonePolicies rejected"
    seenPols := zb.zoneAid :: seenPols
    if !seenAuth.contains zb.zoneAid then
      throw "notaryState: zonePolicy zoneAid is not registered in authorizedZones"
    if !seenAuth.contains zb.parentZoneAid then
      throw "notaryState: zonePolicy parentZoneAid is not registered in authorizedZones"
    if zb.parentZoneAid == zb.zoneAid then
      throw "notaryState: zonePolicy parentZoneAid cannot equal zoneAid"
    if zb.isLocalOverlay then
      throw "notaryState: team notary DB rejects isLocalOverlay = true zonePolicy"
    if zb.zonePrefix.isAnonymous then
      throw "notaryState: zonePolicy zonePrefix cannot be anonymous root `.`"
    if zb.zonePrefix.isReservedLocal then
      throw "notaryState: team notary DB rejects reserved .in/.in.* local zonePolicy"
    if hasParentPolicyCycle st.zonePolicies zb.zoneAid then
      throw "notaryState: parentZoneAid cycle detected in zonePolicies"
    match validateTransitionPolicyCovenant zb.isLocalOverlay zb.zonePrefix zb.transitionPolicy with
    | .error e => throw s!"notaryState: invalid zonePolicy transitionPolicy: {repr e}"
    | .ok () => pure ()
  return st

end NotaryState

/-! ## 2. Self-Verifying Equivocation Fraud Proof & Pinned-Notary Hash-Chained Client HWM (`P1-3`) -/

/-- Compact self-verifying fraud proof: two conflicting `SingleNotary` `EA 07` checkpoints
    signed by the exact same `notaryAid` for the same `(zoneAid, epochSeq)` with distinct
    `stateRoot`s! -/
structure EquivocationFraudProof where
  cp1 : EpochCheckpointV1
  cp2 : EpochCheckpointV1
  deriving BEq, Repr, Inhabited

namespace EquivocationFraudProof

/-- Verify a `SingleNotary` `EA 07` checkpoint's PQ signature. -/
def verifySingleNotaryCheckpoint (verifyPq : PqSigVerifier) (cp : EpochCheckpointV1) :
    Option Address :=
  match cp.finality, cp.signingDigest with
  | .singleNotary notaryAid sig, .ok dig =>
    if sig.alg.isSovereignHashOnly && sig.signerKeyAddr == notaryAid &&
       verifyPq sig.alg notaryAid dig sig.sigBytes then
      some notaryAid
    else none
  | _, _ => none

/-- Self-verifying equivocation detector: returns `true` iff `fp.cp1` and `fp.cp2` have:
    1. Equal `zoneAid` and equal `epochSeq`
    2. Strictly distinct `stateRoot` (`fp.cp1.stateRoot != fp.cp2.stateRoot`)
    3. Valid sovereign PQ signatures from the EXACT same `notaryAid`! -/
def verify (verifyPq : PqSigVerifier) (fp : EquivocationFraudProof) : Bool :=
  if fp.cp1.zoneAid != fp.cp2.zoneAid ||
     fp.cp1.epochSeq != fp.cp2.epochSeq ||
     fp.cp1.stateRoot == fp.cp2.stateRoot then
    false
  else
    match verifySingleNotaryCheckpoint verifyPq fp.cp1,
          verifySingleNotaryCheckpoint verifyPq fp.cp2 with
    | some n1, some n2 => n1 == n2
    | _, _ => false

/-- Canonical binary encoding (`E9 0F` `toolReport` with disjoint 12-byte magic, ZERO JSON, `P2-1`). -/
def encodeCanonical (fp : EquivocationFraudProof) : Except String ByteArray := do
  let b1 ← fp.cp1.encodeCanonical
  let b2 ← fp.cp2.encodeCanonical
  let eb1 ← encBytes b1
  let eb2 ← encBytes b2
  let bs := encTagHeader .toolReport ++ FRAUD_PROOF_MAGIC ++ eb1 ++ eb2
  return ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String EquivocationFraudProof := do
  let body ← stripTagHeader .toolReport bytes
  match stripPrefixBytes FRAUD_PROOF_MAGIC body with
  | some rest =>
    finishDecode "equivocationFraudProof" (do
      let (b1, r1) ← decBytes rest
      let (b2, r2) ← decBytes r1
      match EpochCheckpointV1.decodeCanonical b1, EpochCheckpointV1.decodeCanonical b2 with
      | .ok cp1, .ok cp2 => some ({ cp1, cp2 }, r2)
      | _, _ => none)
  | none => throw "equivocationFraudProof: missing disjoint fraud-proof magic header"

end EquivocationFraudProof

/-- Client high-water-mark record per `zoneAid` pinning BOTH `notaryAid` AND `checkpointAddr` (`P1-3`). -/
structure ClientHwmEntry where
  zoneAid        : Address
  notaryAid      : Address
  seenEpoch      : UInt64
  checkpointAddr : Address
  checkpoint     : EpochCheckpointV1
  deriving BEq, Repr, Inhabited

structure ClientHwmTable where
  entries : List ClientHwmEntry := []
  deriving BEq, Repr, Inhabited

inductive HwmCheckResult where
  | accepted (updated : ClientHwmTable)
  | rejectedInvalidSignature
  | rejectedUntrustedNotary (expected actual : Address)
  | rejectedBrokenChain (reason : String)
  | rejectedRollback (seenEpoch proposedEpoch : UInt64)
  | equivocationDetected (fraudProof : EquivocationFraudProof)
  deriving BEq, Repr, Inhabited

namespace ClientHwmTable

def empty : ClientHwmTable := { entries := [] }

def find? (tbl : ClientHwmTable) (zoneAid : Address) : Option ClientHwmEntry :=
  tbl.entries.find? (fun e => e.zoneAid == zoneAid)

private def upsert (tbl : ClientHwmTable) (e : ClientHwmEntry) : ClientHwmTable :=
  { entries := e :: tbl.entries.filter (fun x => x.zoneAid != e.zoneAid) }

def checkAndAdvanceBody (tbl : ClientHwmTable) (cp : EpochCheckpointV1)
    (verifyPq : PqSigVerifier) (notaryAid : Address) (allowEpochGap : Bool) : HwmCheckResult :=
  match cp.address with
  | .error _ => .rejectedInvalidSignature
  | .ok cpAddr =>
    match tbl.find? cp.zoneAid with
    | none =>
      .accepted (tbl.upsert {
        zoneAid := cp.zoneAid, notaryAid, seenEpoch := cp.epochSeq,
        checkpointAddr := cpAddr, checkpoint := cp
      })
    | some prev =>
      if notaryAid != prev.notaryAid then
        .rejectedUntrustedNotary prev.notaryAid notaryAid
      else if cp.epochSeq < prev.seenEpoch then
        .rejectedRollback prev.seenEpoch cp.epochSeq
      else if cp.epochSeq == prev.seenEpoch then
        if cp.stateRoot == prev.checkpoint.stateRoot then
          .accepted tbl
        else
          let prevNotary? := EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq prev.checkpoint
          if prevNotary? == some notaryAid then
            .equivocationDetected { cp1 := prev.checkpoint, cp2 := cp }
          else
            .rejectedInvalidSignature
      else if cp.genesisStateRoot != prev.checkpoint.genesisStateRoot then
        .rejectedBrokenChain "genesisStateRoot mismatch against pinned zone genesis"
      else if cp.epochSeq.toNat == prev.seenEpoch.toNat + 1 then
        if cp.prevCheckpoint != some prev.checkpointAddr then
          .rejectedBrokenChain "prevCheckpoint does not link to previous HWM checkpoint address"
        else
          .accepted (tbl.upsert {
            zoneAid := cp.zoneAid, notaryAid, seenEpoch := cp.epochSeq,
            checkpointAddr := cpAddr, checkpoint := cp
          })
      else if !allowEpochGap then
        .rejectedBrokenChain "non-sequential epochSeq rejected without allowEpochGap"
      else if cp.prevCheckpoint.isNone || cp.prevCheckpoint == some prev.checkpointAddr then
        .rejectedBrokenChain "gapped checkpoint missing valid prevCheckpoint link"
      else
        .accepted (tbl.upsert {
          zoneAid := cp.zoneAid, notaryAid, seenEpoch := cp.epochSeq,
          checkpointAddr := cpAddr, checkpoint := cp
        })

/-- Verify an incoming `SingleNotary` `EA 07` checkpoint against the client's persisted HWM (`P1-3`):
    - Invalid notary signature or unencodable checkpoint → `rejectedInvalidSignature`
    - Mismatched `expectedNotaryAid?` OR mismatched pinned `prev.notaryAid` (on EVERY branch,
      INCLUDING `cp.epochSeq > prev.seenEpoch`!) → `rejectedUntrustedNotary`
    - `cp.epochSeq < seenEpoch` → `rejectedRollback`
    - `cp.epochSeq == seenEpoch ∧ cp.stateRoot ≠ prev.stateRoot` (same pinned notary!) →
      `equivocationDetected fp` where `fp.verify verifyPq = true`!
    - `cp.epochSeq == seenEpoch ∧ cp.stateRoot == prev.stateRoot` → idempotent `accepted`
    - `cp.epochSeq > seenEpoch`: enforces matching `genesisStateRoot` AND `prevCheckpoint`
      hash-chain linkage (`cp.prevCheckpoint == some prev.checkpointAddr` for `prev.seenEpoch + 1`;
      strict sequential linkage when `allowEpochGap = false`)! -/
def checkAndAdvance (tbl : ClientHwmTable) (cp : EpochCheckpointV1)
    (verifyPq : PqSigVerifier)
    (expectedNotaryAid? : Option Address := none)
    (allowEpochGap : Bool := false) : HwmCheckResult :=
  match EquivocationFraudProof.verifySingleNotaryCheckpoint verifyPq cp with
  | none => .rejectedInvalidSignature
  | some notaryAid =>
    match expectedNotaryAid? with
    | some expNotary =>
      if notaryAid != expNotary then
        .rejectedUntrustedNotary expNotary notaryAid
      else
        checkAndAdvanceBody tbl cp verifyPq notaryAid allowEpochGap
    | none =>
      checkAndAdvanceBody tbl cp verifyPq notaryAid allowEpochGap

end ClientHwmTable

/-! ## 3. Crash-Safe Atomic Persistence, Exclusive Locking, CSPRNG `0600` Key Files & Real PQ CLI (`P0-1`, `P1-4`) -/

private def resolveSystemBin (preferred fallback name : String) : IO String := do
  if ← (System.FilePath.mk preferred).pathExists then return preferred
  else if ← (System.FilePath.mk fallback).pathExists then return fallback
  else return name

/-- Symlink-safe OS `fsync` barrier for a regular file or directory (`P1-4`). -/
def fsyncNotaryPath (path : System.FilePath) : IO (Except String Unit) := do
  try
    let md ← path.symlinkMetadata
    if md.type != .file && md.type != .dir then
      return .error s!"notary: refusing to fsync non-regular/non-dir path: {path}"
    let syncBin ← resolveSystemBin "/usr/bin/sync" "/bin/sync" "sync"
    let out ← IO.Process.output { cmd := syncBin, args := #["--", path.toString] }
    if out.exitCode != 0 then
      return .error s!"notary: fsync failed on {path}: {out.stderr.trimAscii}"
    return .ok ()
  catch e =>
    return .error s!"notary: fsync error on {path}: {e}"

/-- Read exact `n` cryptographically secure random bytes from OS `/dev/urandom` (`P0-1`). -/
def readOsCsprngBytes (n : Nat) : IO (Except String ByteArray) := do
  if n == 0 then return .ok ByteArray.empty
  try
    let h ← IO.FS.Handle.mk (System.FilePath.mk "/dev/urandom") .read
    let mut acc := ByteArray.emptyWithCapacity n
    for _ in [:n + 16] do
      if acc.size >= n then break
      let chunk ← h.read (n - acc.size).toUSize
      if chunk.isEmpty then break
      acc := acc ++ chunk
    if acc.size != n then
      return .error s!"csprng: short read from /dev/urandom (got {acc.size}, expected {n})"
    return .ok acc
  catch e =>
    return .error s!"csprng: failed to read /dev/urandom: {e}"

/-- Write binary payload atomically (`O_CREAT|O_EXCL` unique tmp → write → flush → `fsync(file)`
    → `rename` → `fsync(parentDir)`, `P1-4`). -/
def atomicWriteFile (path : System.FilePath) (bytes : ByteArray)
    (mode0600 : Bool := false) : IO (Except String Unit) := do
  let parentDir := path.parent.getD (System.FilePath.mk ".")
  try
    IO.FS.createDirAll parentDir
  catch e =>
    return .error s!"notary: createDirAll {parentDir} failed: {e}"
  let nanos ← IO.monoNanosNow
  let baseName := path.fileName.getD "notary"
  let mut created? : Option (System.FilePath × IO.FS.Handle) := none
  let mut lastErr := "exhausted temp attempts"
  for attempt in [:32] do
    let cand := parentDir / s!".{baseName}.tmp.{nanos}.{attempt}"
    try
      let h ← IO.FS.Handle.mk cand .writeNew
      created? := some (cand, h)
      break
    catch e =>
      lastErr := toString e
  let some (tmpPath, h) := created?
    | return .error s!"notary: failed to create unique temp file in {parentDir}: {lastErr}"
  if mode0600 then
    -- Restrict permissions BEFORE writing secret bytes (zero TOCTOU window!).
    let chmodBin ← resolveSystemBin "/usr/bin/chmod" "/bin/chmod" "chmod"
    let cOut ← IO.Process.output { cmd := chmodBin, args := #["0600", "--", tmpPath.toString] }
    if cOut.exitCode != 0 then
      try IO.FS.removeFile tmpPath catch _ => pure ()
      return .error s!"notary: chmod 0600 failed on {tmpPath}: {cOut.stderr.trimAscii}"
  try
    h.write bytes
    h.flush
  catch e =>
    try IO.FS.removeFile tmpPath catch _ => pure ()
    return .error s!"notary: write temp {tmpPath} failed: {e}"
  match ← fsyncNotaryPath tmpPath with
  | .error e =>
    try IO.FS.removeFile tmpPath catch _ => pure ()
    return .error e
  | .ok () => pure ()
  try
    IO.FS.rename tmpPath path
  catch e =>
    try IO.FS.removeFile tmpPath catch _ => pure ()
    return .error s!"notary: atomic rename {tmpPath} -> {path} failed: {e}"
  fsyncNotaryPath parentDir

/-- Persist `NotaryState` atomically & crash-safely to `path` (ZERO JSON, `P1-4`). -/
def saveNotaryState (path : System.FilePath) (st : NotaryState) : IO (Except String Unit) := do
  match st.encodeCanonical with
  | .error e => return .error e
  | .ok bytes => atomicWriteFile path bytes false

/-- Load `NotaryState` from `path`, failing closed on corruption, wrong magic, invalid rows,
    or invalid embedded PQ signatures (`P1-4`, `P2-3`). -/
def loadNotaryState (path : System.FilePath) (verifyPq? : Option PqSigVerifier := none) :
    IO (Except String NotaryState) := do
  try
    let md ← path.symlinkMetadata
    if md.type != .file then
      return .error s!"notary: refusing to load non-regular DB path: {path}"
    let bytes ← IO.FS.readBinFile path
    return NotaryState.decodeCanonical bytes verifyPq?
  catch e =>
    return .error s!"notary: read {path} failed: {e}"

/-- Persist a `PqKeyPair` into an exclusive `0600` binary key file (refusing to overwrite existing
    keys, zero TOCTOU permission window, `P0-1`). -/
def saveNotaryKeyFile0600 (path : System.FilePath) (kp : PqKeyPair) : IO (Except String Unit) := do
  match kp.validate with
  | .error e => return .error e
  | .ok () => pure ()
  if ← path.pathExists then
    return .error s!"notary key: refusing to overwrite existing key file {path}"
  let encoded ← match (do
      let pkBs ← encBytes kp.pk
      let skBs ← encBytes kp.sk
      return ByteArray.mk (NOTARY_KEYFILE_MAGIC ++ [kp.alg.subByte] ++ pkBs ++ skBs).toArray) with
    | .error e => return .error e
    | .ok b => pure b
  atomicWriteFile path encoded true

/-- Load a `0600`/`0400` `PqKeyPair` file owned by current `euid`, rejecting symlinks, foreign
    owner uid, loose POSIX permissions, or inconsistent key material fail-closed (`P0-1`, `P2-3`). -/
def loadNotaryKeyFile (path : System.FilePath) : IO (Except String PqKeyPair) := do
  try
    let md ← path.symlinkMetadata
    if md.type != .file then
      return .error s!"notary key: refusing non-regular key file {path}"
    let statBin ← resolveSystemBin "/usr/bin/stat" "/bin/stat" "stat"
    let sOut ← IO.Process.output { cmd := statBin, args := #["-c", "%u:%a", "--", path.toString] }
    if sOut.exitCode != 0 then
      return .error s!"notary key: stat failed on {path}: {sOut.stderr.trimAscii}"
    let idBin ← resolveSystemBin "/usr/bin/id" "/bin/id" "id"
    let idOut ← IO.Process.output { cmd := idBin, args := #["-u"] }
    if idOut.exitCode != 0 then
      return .error s!"notary key: id -u failed: {idOut.stderr.trimAscii}"
    let euidStr := idOut.stdout.trimAscii.toString
    let statParts := (sOut.stdout.trimAscii.toString).splitOn ":"
    let [fileUidStr, permStr] := statParts
      | return .error s!"notary key: unexpected stat -c %u:%a output '{sOut.stdout.trimAscii}' on {path}"
    if fileUidStr != euidStr then
      return .error s!"notary key: owner uid '{fileUidStr}' does not match current euid '{euidStr}' on {path}"
    if permStr != "600" && permStr != "400" then
      return .error s!"notary key: unsafe permissions '{permStr}' on {path} (must be 600 or 400!)"
    let raw ← IO.FS.readBinFile path
    let some rest := stripPrefixBytes NOTARY_KEYFILE_MAGIC raw.data.toList
      | return .error "notary key: invalid keyfile magic header"
    let parsed : PqKeyPair ← match finishDecode "notaryKeyFile" (do
        let (algB, r1) ← decU8 rest
        let alg ← SigAlg.ofSubByte? algB
        let (pk, r2) ← decBytes r1
        let (sk, r3) ← decBytes r2
        return (({ alg, pk, sk, keyAddr := pkToKeyAddr pk } : PqKeyPair), r3)) with
      | .error e => return .error e
      | .ok kp => pure kp
    match parsed.validate with
    | .error e => return .error e
    | .ok () => return .ok parsed
  catch e =>
    return .error s!"notary key: load {path} failed: {e}"

/-- Acquire an exclusive POSIX `O_CREAT|O_EXCL` lockfile sibling to `dbPath` across the entire
    `load → validate → sign → save` critical section (`P1-4`: prevents concurrent equivocation!). -/
def withNotaryLock {α : Type} (dbPath : System.FilePath) (action : IO α) :
    IO (Except String α) := do
  let parentDir := dbPath.parent.getD (System.FilePath.mk ".")
  try
    IO.FS.createDirAll parentDir
  catch e =>
    return .error s!"notary lock: createDirAll failed: {e}"
  let lockPath : System.FilePath := s!"{dbPath.toString}.lock"
  let mut acquired := false
  for _ in [:8] do
    try
      let h ← IO.FS.Handle.mk lockPath .writeNew
      let nanos ← IO.monoNanosNow
      h.write s!"locked:{nanos}\n".toUTF8
      h.flush
      acquired := true
      break
    catch _ =>
      IO.sleep 15
  if !acquired then
    return .error s!"notary lock: exclusive lock busy at {lockPath} (concurrent writer active)"
  try
    let res ← action
    try IO.FS.removeFile lockPath catch _ => pure ()
    return .ok res
  catch e =>
    try IO.FS.removeFile lockPath catch _ => pure ()
    return .error s!"notary lock: operation failed: {e}"

private def parseFlag? (flag : String) : List String → Option String
  | [] => none
  | k :: v :: rest => if k == flag then some v else parseFlag? flag (v :: rest)
  | [_] => none

private def parseHexAddr (s : String) : Except String Address :=
  match Ix.Crypto.Blake2b512.Digest64.ofHex? s with
  | some d => .ok (digestToAddress d)
  | none => .error s!"invalid 128-hex 64-byte Address: '{s}'"

/-- Runnable Stage-0b blind `ixde-notary` CLI (ZERO JSON, REAL `BlackQuartz` PQ crypto, `P0-1` + `P1-4`):
    - `ixde-notary init --db <file> --key <keyfile-0600> [--alg blake2b|shake]`
    - `ixde-notary register-zone --db <file> --zone-aid <hex128> --zone-pk <pk-file>`
    - `ixde-notary status --db <file>`
    - `ixde-notary submit --db <file> --key <keyfile-0600> --checkpoint <ea07.ixon> --out <signed.ixon>`
    - `ixde-notary verify-fraud-proof --proof <fraud.ixon> (--db <file> | --notary-pk <pk-file>)` -/
def runNotaryCli (args : List String) : IO UInt32 := do
  match args with
  | [] | ["help"] | ["--help"] | ["-h"] =>
    IO.println "ixde-notary (Stage-0b Blind IxNS Notary, Real BlackQuartz PQ F9 20/21, ZERO JSON)"
    IO.println "  init --db <file> --key <keyfile-0600> [--alg blake2b|shake]"
    IO.println "  register-zone --db <file> --zone-aid <hex128> --zone-pk <pk-file>"
    IO.println "  status --db <file>"
    IO.println "  submit --db <file> --key <keyfile-0600> --checkpoint <ea07.ixon> --out <signed.ixon> [--evidence <ev.ixon>]"
    IO.println "  verify-fraud-proof --proof <fraud.ixon> (--db <file> | --notary-pk <pk-file>)"
    return 0
  | "init" :: rest =>
    let some dbStr := parseFlag? "--db" rest
      | do IO.eprintln "ixde-notary init: missing --db <file>"; return 2
    let some keyStr := parseFlag? "--key" rest
      | do IO.eprintln "ixde-notary init: missing --key <keyfile-0600>"; return 2
    let alg ← match (parseFlag? "--alg" rest).getD "blake2b" with
      | "blake2b" | "slh-dsa-blake2b-256s" => pure SigAlg.slhDsaBlake2b256s
      | "shake" | "slh-dsa-shake-256s" => pure SigAlg.slhDsaShake256s
      | other => do IO.eprintln s!"ixde-notary init: unsupported sovereign alg '{other}'"; return 2
    let dbPath := System.FilePath.mk dbStr
    let keyPath := System.FilePath.mk keyStr
    if ← dbPath.pathExists then
      IO.eprintln s!"ixde-notary init: refusing to overwrite existing db {dbStr}"; return 1
    let entropy ← match ← readOsCsprngBytes alg.keygenEntropyBytes with
      | .error e => IO.eprintln s!"ixde-notary init csprng error: {e}"; return 1
      | .ok b => pure b
    let kp ← match pqKeygenFromEntropy alg entropy with
      | .error e => IO.eprintln s!"ixde-notary init keygen error: {e}"; return 1
      | .ok k => pure k
    match ← saveNotaryKeyFile0600 keyPath kp with
    | .error e => IO.eprintln s!"ixde-notary init key save error: {e}"; return 1
    | .ok () => pure ()
    let st ← match NotaryState.init kp.pk alg with
      | .error e => IO.eprintln s!"ixde-notary init state error: {e}"; return 1
      | .ok s => pure s
    match ← saveNotaryState dbPath st with
    | .error e => IO.eprintln s!"ixde-notary init db save error: {e}"; return 1
    | .ok () =>
      IO.println s!"initialized blind ixde-notary alg={repr alg} aid={hexOfAddr st.notaryAid} db={dbStr} key={keyStr}"
      return 0
  | "register-zone" :: rest =>
    let some dbStr := parseFlag? "--db" rest
      | do IO.eprintln "ixde-notary register-zone: missing --db <file>"; return 2
    let some zHex := parseFlag? "--zone-aid" rest
      | do IO.eprintln "ixde-notary register-zone: missing --zone-aid <hex128>"; return 2
    let some zPkStr := parseFlag? "--zone-pk" rest
      | do IO.eprintln "ixde-notary register-zone: missing --zone-pk <pk-file>"; return 2
    let zoneAid ← match parseHexAddr zHex with
      | .error e => IO.eprintln s!"ixde-notary register-zone: {e}"; return 2
      | .ok a => pure a
    let zonePk ← try IO.FS.readBinFile (System.FilePath.mk zPkStr)
      catch e => do IO.eprintln s!"ixde-notary register-zone read pk error: {e}"; return 1
    let dbPath := System.FilePath.mk dbStr
    let regRes : Except String (Except String Address) ← withNotaryLock dbPath (do
      match ← loadNotaryState dbPath with
      | .error e => return (Except.error e : Except String Address)
      | .ok st =>
        match st.registerZone zoneAid zonePk with
        | .error e => return Except.error e
        | .ok st' =>
          match ← saveNotaryState dbPath st' with
          | .error e => return Except.error e
          | .ok () => return Except.ok (pkToKeyAddr zonePk))
    match regRes with
    | .error e => IO.eprintln s!"ixde-notary register-zone lock error: {e}"; return 1
    | .ok (.error e) => IO.eprintln s!"ixde-notary register-zone error: {e}"; return 1
    | .ok (.ok ownerKeyAddr) =>
      IO.println s!"registered zone={hexOfAddr zoneAid} ownerKeyAddr={hexOfAddr ownerKeyAddr}"
      return 0
  | "status" :: rest =>
    let some dbStr := parseFlag? "--db" rest
      | do IO.eprintln "ixde-notary status: missing --db <file>"; return 2
    match ← loadNotaryState (System.FilePath.mk dbStr) with
    | .error e => IO.eprintln s!"ixde-notary status error: {e}"; return 1
    | .ok st =>
      IO.println s!"notaryAid={hexOfAddr st.notaryAid} alg={repr st.notaryAlg} authorizedZones={st.authorizedZones.length} zonePolicies={st.zonePolicies.length} rows={st.rows.length}"
      for r in st.rows do
        IO.println s!"  zone={hexOfAddr r.zoneAid} epochSeq={r.latestEpochSeq} stateRoot={hexOfAddr r.latestCheckpoint.stateRoot}"
      return 0
  | "submit" :: rest =>
    let some dbStr := parseFlag? "--db" rest
      | do IO.eprintln "ixde-notary submit: missing --db <file>"; return 2
    let some keyStr := parseFlag? "--key" rest
      | do IO.eprintln "ixde-notary submit: missing --key <keyfile-0600>"; return 2
    let some cpStr := parseFlag? "--checkpoint" rest
      | do IO.eprintln "ixde-notary submit: missing --checkpoint <ea07.ixon>"; return 2
    let some outStr := parseFlag? "--out" rest
      | do IO.eprintln "ixde-notary submit: missing --out <signed.ixon>"; return 2
    let kp ← match ← loadNotaryKeyFile (System.FilePath.mk keyStr) with
      | .error e => IO.eprintln s!"ixde-notary submit key error: {e}"; return 1
      | .ok k => pure k
    let rawCp ← try IO.FS.readBinFile (System.FilePath.mk cpStr)
      catch e => do IO.eprintln s!"ixde-notary submit read checkpoint error: {e}"; return 2
    let proposed ← match EpochCheckpointV1.decodeCanonical rawCp with
      | .error e => IO.eprintln s!"ixde-notary decode EA 07 error: {e}"; return 2
      | .ok p => pure p
    let evidence? ← match parseFlag? "--evidence" rest with
      | none => pure none
      | some evStr =>
        let rawEv ← try IO.FS.readBinFile (System.FilePath.mk evStr)
          catch e => do IO.eprintln s!"ixde-notary submit read --evidence error: {e}"; return 2
        match ZoneTransitionEvidence.decodeCanonical rawEv with
        | .error e => IO.eprintln s!"ixde-notary decode ZoneTransitionEvidence error: {e}"; return 2
        | .ok ev => pure (some ev)
    let optRand ← match ← readOsCsprngBytes 32 with
      | .error e => IO.eprintln s!"ixde-notary submit csprng error: {e}"; return 1
      | .ok r => pure r
    let dbPath := System.FilePath.mk dbStr
    let outPath := System.FilePath.mk outStr
    let lockRes ← withNotaryLock dbPath (do
      match ← loadNotaryState dbPath with
      | .error e =>
        IO.eprintln s!"ixde-notary load error: {e}"
        return (1 : UInt32)
      | .ok st =>
        if kp.keyAddr != st.notaryAid || kp.alg != st.notaryAlg || kp.pk.data != st.notaryPubKey.data then
          IO.eprintln "ixde-notary submit error: keyfile does not match notary DB identity"
          return 1
        let realSigner : NotarySigner := fun alg aid dig =>
          if alg != kp.alg || aid != kp.keyAddr then
            .error "notary signer mismatch"
          else
            pqSignWithEntropy kp dig optRand
        let (st', resp) := st.submitProgrammableCheckpoint proposed evidence?
          st.realVerifier defaultTransitionProofVerifier realSigner
        match resp with
        | .ok200 signed =>
          match signed.encodeCanonical with
          | .error e => IO.eprintln s!"ixde-notary encode error: {e}"; return 1
          | .ok outBytes =>
            match ← saveNotaryState dbPath st' with
            | .error e => IO.eprintln s!"ixde-notary save error: {e}"; return 1
            | .ok () =>
              match ← atomicWriteFile outPath outBytes false with
              | .error e => IO.eprintln s!"ixde-notary write --out error: {e}"; return 1
              | .ok () =>
                IO.println s!"200 OK zone={hexOfAddr signed.zoneAid} epochSeq={signed.epochSeq}"
                return 0
        | .conflict409 latest reason =>
          -- P2-2: Surface encode/write errors on 409 Conflict instead of ignoring!
          match latest.encodeCanonical with
          | .error e =>
            IO.eprintln s!"409 Conflict ({reason}) AND failed to encode latest EA 07: {e}"
            return 1
          | .ok latestBytes =>
            match ← atomicWriteFile outPath latestBytes false with
            | .error e =>
              IO.eprintln s!"409 Conflict ({reason}) AND failed to write --out: {e}"
              return 1
            | .ok () =>
              IO.eprintln s!"409 Conflict ({reason}): wrote latest EA 07 epochSeq={latest.epochSeq} to {outStr}"
              return 1
        | .rejected400 reason =>
          IO.eprintln s!"400 Bad Request: {reason}"
          return 2)
    match lockRes with
    | .error e => IO.eprintln s!"ixde-notary submit lock error: {e}"; return 1
    | .ok code => return code
  | "verify-fraud-proof" :: rest =>
    let some fpStr := parseFlag? "--proof" rest
      | do IO.eprintln "ixde-notary verify-fraud-proof: missing --proof <file>"; return 2
    let notaryPk ←
      if let some pkStr := parseFlag? "--notary-pk" rest then
        try IO.FS.readBinFile (System.FilePath.mk pkStr)
        catch e => do IO.eprintln s!"read --notary-pk failed: {e}"; return 2
      else if let some dbStr := parseFlag? "--db" rest then
        match ← loadNotaryState (System.FilePath.mk dbStr) with
        | .error e => IO.eprintln s!"load --db failed: {e}"; return 2
        | .ok st => pure st.notaryPubKey
      else
        IO.eprintln "ixde-notary verify-fraud-proof: requires --notary-pk <pk-file> or --db <file>"
        return 2
    if notaryPk.size != Cryptix.BlackQuartz.pkBytes then
      IO.eprintln s!"verify-fraud-proof: invalid notary public key size {notaryPk.size}"
      return 2
    let raw ← try IO.FS.readBinFile (System.FilePath.mk fpStr)
      catch e => do IO.eprintln s!"read --proof failed: {e}"; return 2
    let expectedAid := pkToKeyAddr notaryPk
    let verifier : PqSigVerifier := mkPqSigVerifier fun a =>
      if a == expectedAid then some notaryPk else none
    match EquivocationFraudProof.decodeCanonical raw with
    | .error e => IO.eprintln s!"decode fraud proof failed: {e}"; return 2
    | .ok fp =>
      if fp.verify verifier then
        IO.println s!"FRAUD PROOF VERIFIED notaryAid={hexOfAddr expectedAid} zone={hexOfAddr fp.cp1.zoneAid} epochSeq={fp.cp1.epochSeq}"
        return 0
      else
        IO.eprintln "FRAUD PROOF INVALID"
        return 1
  | other :: _ =>
    IO.eprintln s!"ixde-notary: unknown command '{other}'"
    return 2

end IxDE.IxNS
