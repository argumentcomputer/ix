import Ix.Address
import Ix.TagRegistry
import Ix.Version
import Ix.Crypto.Blake2b512
import IxDE.IxNS.Hcbpt

/-!
# `IxDE.IxNS.Types` — Canonical `IxNS` Wire Types (`E8 20..23`, `EA 00..01`, Authority-Polymorphic `EA 07`)

Pure `Lean.Name → Address(Ixon.Proof)` codomain types matching `Ix.TagRegistry` and
`docs/0.7-ixns-plan.md` with **ZERO JSON**:
- `SigAlg` (`F9 20` `SLH-DSA-BLAKE2b-256s`, `F9 21` `SLH-DSA-SHAKE-256s`, `F9 22` `ML-DSA-87`)
  & `PqSignature` (never inlining full PQ cert chains in `E8 23`!)
- `GovernanceMode`: `.governanceClawback (timelockEpochs : UInt64) | .parentRevocable | .irrevocable`
- `PendingClawback` (cold governance quorum sig + notice epoch + timelock + justification hash)
- `SubtreePredicate` (`any`, `requireCheck`, `requireEval`, `requireCompile`, `requireAuthorityOnly`,
  `requireCustom`) with decidable `subsumes` (monotonic inheritance) & `satisfiedBy`
- `DelegationCovenant`
- `IxNSAuthClaim` (`E8 20`, with KERI `nextKeyDigest` & `deviceRevocationEpoch` & monotonic `policySeq`)
- `IxNSDelegationClaim` (`E8 21`, with monotonic `policySeq`, `subspaceId`, `validUntil`, `revokedAtEpoch`)
- `IxNSRootClaim` (`E8 22`, cycle-free `.` root)
- `IxNSUpdateOp` & `IxNSUpdateEnvelope` (`E8 23`)
- `DeviceCertV1` (`EA 00`) & `DeviceRevocationList` (`EA 01`)
- Authority-polymorphic `FinalityProof` & `EpochCheckpointV1` (`EA 07`, bit-exact parity with
  `crates/ixde-git/src/ns.rs`!)

Zero JSON, zero `sorry`, zero `partial`, zero `unsafe`, standard axioms only.
-/

set_option autoImplicit false

namespace IxDE.IxNS

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512
open IxDE.IxNS.Wire

/-! ## 1. Post-Quantum Signature Algorithms (`F9 20..22`) & Envelopes -/

/-- Closed set of production post-quantum signature algorithms (`Ix.TagRegistry` `F9 20..22`).
    Zero slots exist for Ed25519 or banned `F9 11` (`legacyAkitaCat1`). -/
inductive SigAlg where
  | slhDsaBlake2b256s  -- F9 20: BlackQuartz (mandatory sovereign Plane A hash-only)
  | slhDsaShake256s    -- F9 21: FIPS 205 / HSM root interop (Plane A hash-only)
  | mlDsa87CoSig       -- F9 22: CNSA 2.0 co-sig & fast local/lane EA 00 ops only
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SigAlg

def toObjectTag : SigAlg → ObjectTag
  | .slhDsaBlake2b256s => .slhDsaBlake2b256s
  | .slhDsaShake256s   => .slhDsaShake256s
  | .mlDsa87CoSig      => .mlDsa87CoSig

def subByte : SigAlg → UInt8
  | .slhDsaBlake2b256s => 0x20
  | .slhDsaShake256s   => 0x21
  | .mlDsa87CoSig      => 0x22

def ofSubByte? : UInt8 → Option SigAlg
  | 0x20 => some .slhDsaBlake2b256s
  | 0x21 => some .slhDsaShake256s
  | 0x22 => some .mlDsa87CoSig
  | _    => none

/-- Plane A sovereign hash-only check (`F9 20` or `F9 21`).
    `F9 22` (`mlDsa87CoSig`) may NEVER serve as a sole sovereign root / governance key! -/
def isSovereignHashOnly : SigAlg → Bool
  | .slhDsaBlake2b256s => true
  | .slhDsaShake256s   => true
  | .mlDsa87CoSig      => false

def securityLevel : SigAlg → SecurityLevel
  | .slhDsaBlake2b256s => .qrom128HashOnly
  | .slhDsaShake256s   => .qrom128HashOnly
  | .mlDsa87CoSig      => .cat5LatticeSig

end SigAlg

/-- Compact PQ signature carrying a `64 B` `B2M16` `signerKeyAddr` (never inlining full
    PQ public key or cert chains in `E8 23` / `EA 07`!). -/
structure PqSignature where
  alg           : SigAlg
  signerKeyAddr : Address
  sigBytes      : ByteArray
  deriving Repr, Inhabited

namespace PqSignature

def beq (a b : PqSignature) : Bool :=
  a.alg == b.alg && a.signerKeyAddr == b.signerKeyAddr && a.sigBytes.data == b.sigBytes.data

instance : BEq PqSignature := ⟨PqSignature.beq⟩

/-- Canonical wire encoding matching `crates/ixde-git/src/ns.rs::PqSignature`:
    `[0xF9, algSub, major, minor] || signerKeyAddr[64] || sigBytes(u32_le + raw)`. -/
def encodeBytes (s : PqSignature) (ver : IxVersion := IxVersion.current) : List UInt8 :=
  [0xF9, s.alg.subByte, ver.major, ver.minor] ++
    encAddr64 s.signerKeyAddr ++
    encBytes s.sigBytes

def decodeBytes (bs : List UInt8) : Option (PqSignature × List UInt8) :=
  match bs with
  | 0xF9 :: sub :: maj :: min :: rest =>
    match SigAlg.ofSubByte? sub, IxVersion.validateProduction ⟨maj, min⟩ with
    | some alg, .ok _ =>
      match decAddr64 rest with
      | some (signerKeyAddr, r1) =>
        match decBytes r1 with
        | some (sigBytes, r2) => some ({ alg, signerKeyAddr, sigBytes }, r2)
        | none => none
      | none => none
    | _, _ => none
  | _ => none

end PqSignature

/-- Abstract PQ signature verifier hook `(alg, signerKeyAddr, msgDigest, sigBytes) → Bool`.
    Instantiated by `Cryptix.BlackQuartz` / ML-DSA at the host rim or deterministic test oracle. -/
abbrev PqSigVerifier := SigAlg → Address → Address → ByteArray → Bool

/-- Deterministic test/simulation PQ signature helper (pure hash-based MAC-style witness
    for executable tests; never replaces real `BlackQuartz` in production!). -/
def mkTestSig (alg : SigAlg) (signerKeyAddr msgDigest : Address) : PqSignature :=
  let raw := hashWithPersonal DomainTag.ixNsAuthMsg.personal
    (ByteArray.mk ([alg.subByte] ++ encAddr64 signerKeyAddr ++ encAddr64 msgDigest).toArray)
  { alg, signerKeyAddr, sigBytes := raw.toBytes }

def testSigVerifier : PqSigVerifier := fun alg keyAddr msgDigest sigBytes =>
  let expected := (mkTestSig alg keyAddr msgDigest).sigBytes
  sigBytes.data == expected.data

/-! ## 2. Governance Modes, Timelocked `PendingClawback`, `SubtreePredicate`, & `DelegationCovenant` -/

/-- Three STARK-enforced delegation governance modes (`docs/0.7-ixns-plan.md` §2.2):
    - `.governanceClawback timelockEpochs`: DEFAULT for Valus `.` root delegations
      (`.google`, `.co.*`, `.org.*`, `.self.*`, `.mathlib`). Blocks hot-sequencer / unilateral
      overwrites AND premature claw-backs before `timelockEpochs`; ONLY cold governance quorum
      can claw back after public notice + timelock without mutating historical proofs!
    - `.parentRevocable`: DEFAULT for org/repo sub-delegations (`.co.acme.alicesmith`,
      `.google.ix.lanes.agent7`), allowing fast monotonic `revokedAtEpoch` offboarding.
    - `.irrevocable`: opt-in for alternate / permissionless / archival roots; switching roots
      requires zero hash or proof rewrites. -/
inductive GovernanceMode where
  | governanceClawback (timelockEpochs : UInt64)
  | parentRevocable
  | irrevocable
  deriving BEq, DecidableEq, Repr, Inhabited

namespace GovernanceMode

def encodeBytes : GovernanceMode → List UInt8
  | .governanceClawback tl => 0 :: encU64LE tl
  | .parentRevocable       => [1]
  | .irrevocable           => [2]

def decodeBytes : List UInt8 → Option (GovernanceMode × List UInt8)
  | 0 :: r => (decU64LE r).map fun (tl, rest) => (.governanceClawback tl, rest)
  | 1 :: r => some (.parentRevocable, r)
  | 2 :: r => some (.irrevocable, r)
  | _ => none

/-- True iff the zone is protected against unilateral/hot-sequencer overwrites and local tombstones. -/
def isProtected : GovernanceMode → Bool
  | .governanceClawback _ => true
  | .irrevocable          => true
  | .parentRevocable      => false

end GovernanceMode

/-- Public, STARK-checked pending claw-back notice signed by the cold Governance Quorum
    (strictly separate from operational hot sequencers!). -/
structure PendingClawback where
  targetPrefix        : NsName
  noticeEpoch         : UInt64
  executeAfterEpoch   : UInt64
  justificationHash   : Address
  newDelegateAid      : Option Address
  governanceQuorumAid : Address
  quorumSig           : PqSignature
  deriving BEq, Repr, Inhabited

namespace PendingClawback

/-- Domain-separated signing digest (`DomainTag.ixNsDelegMsg`) for a `PendingClawback` notice. -/
def noticeSigningDigest (pc : PendingClawback) : Address :=
  let payload : List UInt8 :=
    [0xC1] ++
      pc.targetPrefix.encodeBytes ++
      encU64LE pc.noticeEpoch ++
      encU64LE pc.executeAfterEpoch ++
      encAddr64 pc.justificationHash ++
      encOpt encAddr64 pc.newDelegateAid ++
      encAddr64 pc.governanceQuorumAid
  digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

/-- Domain-separated signing digest for executing a mature `PendingClawback` at `execEpoch`. -/
def execSigningDigest (pc : PendingClawback) (execEpoch : UInt64) (newPolicySeq : UInt64) : Address :=
  let payload : List UInt8 :=
    [0xC2] ++
      encAddr64 pc.noticeSigningDigest ++
      encU64LE execEpoch ++
      encU64LE newPolicySeq
  digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

def encodeBytes (pc : PendingClawback) : List UInt8 :=
  pc.targetPrefix.encodeBytes ++
    encU64LE pc.noticeEpoch ++
    encU64LE pc.executeAfterEpoch ++
    encAddr64 pc.justificationHash ++
    encOpt encAddr64 pc.newDelegateAid ++
    encAddr64 pc.governanceQuorumAid ++
    pc.quorumSig.encodeBytes

def decodeBytes (bs : List UInt8) : Option (PendingClawback × List UInt8) := do
  let (targetPrefix, r1) ← NsName.decodeBytes bs
  let (noticeEpoch, r2) ← decU64LE r1
  let (executeAfterEpoch, r3) ← decU64LE r2
  let (justificationHash, r4) ← decAddr64 r3
  let (newDelegateAid, r5) ← decOpt decAddr64 r4
  let (governanceQuorumAid, r6) ← decAddr64 r5
  let (quorumSig, r7) ← PqSignature.decodeBytes r6
  return ({ targetPrefix, noticeEpoch, executeAfterEpoch, justificationHash,
            newDelegateAid, governanceQuorumAid, quorumSig }, r7)

end PendingClawback

/-- Security-level ordinal for monotonic `SubtreePredicate` comparison. -/
def securityLevelRank : SecurityLevel → Nat
  | .legacyAkitaCat1           => 0
  | .qrom100HashOnly           => 1
  | .conjecturedQrom128Lattice => 2
  | .cat5LatticeSig            => 2
  | .qrom128HashOnly           => 3

def encSecurityLevel : SecurityLevel → UInt8
  | .qrom128HashOnly           => 0
  | .qrom100HashOnly           => 1
  | .conjecturedQrom128Lattice => 2
  | .cat5LatticeSig            => 3
  | .legacyAkitaCat1           => 4

def decSecurityLevel : UInt8 → Option SecurityLevel
  | 0 => some .qrom128HashOnly
  | 1 => some .qrom100HashOnly
  | 2 => some .conjecturedQrom128Lattice
  | 3 => some .cat5LatticeSig
  | 4 => some .legacyAkitaCat1
  | _ => none

/-- Typed summary of the `Ixon.Proof` bound at a leaf `Lean.Name` so `SubtreePredicate`
    can enforce typed-subtree registrar invariants (e.g., blocking `sorry`-tainted theorems
    under `.mathlib.*` or non-`CompileClaim` blobs under `.argument.bin.*`). -/
inductive ClaimKindSummary where
  | checkClaim (zeroSorry : Bool) (uncond : Bool) (securityLevel : SecurityLevel)
  | evalClaim (claimDigest : Address)
  | compileClaim (verifySoundShipped : Bool)
  | authorityClaim  -- IxNSAuthClaim / IxNSDelegationClaim / IxNSRootClaim
  | elabClaimV2 (zeroSorry : Bool)
  | revealBlob
  | customClaim (predicateAddr : Address)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace ClaimKindSummary

def encodeBytes : ClaimKindSummary → List UInt8
  | .checkClaim zs unc sec => [0] ++ encBool zs ++ encBool unc ++ [encSecurityLevel sec]
  | .evalClaim d           => 1 :: encAddr64 d
  | .compileClaim vs       => 2 :: encBool vs
  | .authorityClaim        => [3]
  | .elabClaimV2 zs        => 4 :: encBool zs
  | .revealBlob            => [5]
  | .customClaim a         => 6 :: encAddr64 a

def decodeBytes : List UInt8 → Option (ClaimKindSummary × List UInt8)
  | 0 :: r => do
    let (zs, r1) ← decBool r
    let (unc, r2) ← decBool r1
    let (sb, r3) ← decU8 r2
    let sec ← decSecurityLevel sb
    return (.checkClaim zs unc sec, r3)
  | 1 :: r => (decAddr64 r).map fun (d, rest) => (.evalClaim d, rest)
  | 2 :: r => (decBool r).map fun (vs, rest) => (.compileClaim vs, rest)
  | 3 :: r => some (.authorityClaim, r)
  | 4 :: r => (decBool r).map fun (zs, rest) => (.elabClaimV2 zs, rest)
  | 5 :: r => some (.revealBlob, r)
  | 6 :: r => (decAddr64 r).map fun (a, rest) => (.customClaim a, rest)
  | _ => none

end ClaimKindSummary

/-- Monotonic typed-subtree registrar predicates (`docs/0.7-ixns-plan.md` §2.2 & §3.1).
    Ancestors declare verifiable invariants inherited monotonically by every descendant. -/
inductive SubtreePredicate where
  | any
  | requireCheck (zeroSorry : Bool) (uncond : Bool) (minSecurity : SecurityLevel)
  | requireEval (allowedClaimDigest? : Option Address)
  | requireCompile (verifySoundShipped : Bool)
  | requireAuthorityOnly
  | requireCustom (predicateAddr : Address)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace SubtreePredicate

/-- True iff `claim` satisfies `pred`. -/
def satisfiedBy (pred : SubtreePredicate) (claim : ClaimKindSummary) : Bool :=
  match pred, claim with
  | .any, _ => true
  | .requireCheck reqZs reqUnc minSec, .checkClaim zs unc sec =>
    (!reqZs || zs) && (!reqUnc || unc) &&
    decide (securityLevelRank sec ≥ securityLevelRank minSec) &&
    sec.isProductionAllowed
  | .requireEval none, .evalClaim _ => true
  | .requireEval (some expected), .evalClaim d => d == expected
  | .requireCompile reqSound, .compileClaim vs => !reqSound || vs
  | .requireAuthorityOnly, .authorityClaim => true
  | .requireCustom expected, .customClaim actual => actual == expected
  | _, _ => false

/-- Monotonicity / strength ordering: `subsumes parent child = true` means `child` is at least
    as strict as `parent` (so any claim satisfying `child` MUST also satisfy `parent`!). -/
def subsumes (parent child : SubtreePredicate) : Bool :=
  match parent, child with
  | .any, _ => true
  | .requireCheck pZs pUnc pSec, .requireCheck cZs cUnc cSec =>
    (!pZs || cZs) && (!pUnc || cUnc) &&
    decide (securityLevelRank cSec ≥ securityLevelRank pSec)
  | .requireEval none, .requireEval _ => true
  | .requireEval (some d1), .requireEval (some d2) => d1 == d2
  | .requireCompile pS, .requireCompile cS => !pS || cS
  | .requireAuthorityOnly, .requireAuthorityOnly => true
  | .requireCustom a1, .requireCustom a2 => a1 == a2
  | _, _ => false

def encodeBytes : SubtreePredicate → List UInt8
  | .any => [0]
  | .requireCheck zs unc sec => [1] ++ encBool zs ++ encBool unc ++ [encSecurityLevel sec]
  | .requireEval d? => 2 :: encOpt encAddr64 d?
  | .requireCompile vs => 3 :: encBool vs
  | .requireAuthorityOnly => [4]
  | .requireCustom a => 5 :: encAddr64 a

def decodeBytes : List UInt8 → Option (SubtreePredicate × List UInt8)
  | 0 :: r => some (.any, r)
  | 1 :: r => do
    let (zs, r1) ← decBool r
    let (unc, r2) ← decBool r1
    let (sb, r3) ← decU8 r2
    let sec ← decSecurityLevel sb
    return (.requireCheck zs unc sec, r3)
  | 2 :: r => (decOpt decAddr64 r).map fun (d?, rest) => (.requireEval d?, rest)
  | 3 :: r => (decBool r).map fun (vs, rest) => (.requireCompile vs, rest)
  | 4 :: r => some (.requireAuthorityOnly, r)
  | 5 :: r => (decAddr64 r).map fun (a, rest) => (.requireCustom a, rest)
  | _ => none

end SubtreePredicate

/-- Covenant bound to an `E8 21` `IxNSDelegationClaim`. -/
structure DelegationCovenant where
  governanceMode      : GovernanceMode
  subtreePredicate    : SubtreePredicate := .any
  allowSubDelegation  : Bool := true
  allowLocalTombstone : Bool := false
  maxTtlEpochs        : Option UInt64 := none
  deriving BEq, DecidableEq, Repr, Inhabited

namespace DelegationCovenant

def encodeBytes (c : DelegationCovenant) : List UInt8 :=
  c.governanceMode.encodeBytes ++
    c.subtreePredicate.encodeBytes ++
    encBool c.allowSubDelegation ++
    encBool c.allowLocalTombstone ++
    encOpt encU64LE c.maxTtlEpochs

def decodeBytes (bs : List UInt8) : Option (DelegationCovenant × List UInt8) := do
  let (governanceMode, r1) ← GovernanceMode.decodeBytes bs
  let (subtreePredicate, r2) ← SubtreePredicate.decodeBytes r1
  let (allowSubDelegation, r3) ← decBool r2
  let (allowLocalTombstone, r4) ← decBool r3
  let (maxTtlEpochs, r5) ← decOpt decU64LE r4
  return ({ governanceMode, subtreePredicate, allowSubDelegation,
            allowLocalTombstone, maxTtlEpochs }, r5)

end DelegationCovenant

/-! ## 3. Core `IxNS` Claims & Wire Envelopes (`E8 20..23`, `EA 00..01`) -/

/-- `IxNSAuthClaim` (`E8 20` `ObjectTag.ixnsAuthClaim`):
    Sovereign zone/identity root authority carrying KERI `nextKeyDigest` pre-rotation,
    monotonic `policySeq` (`CVE-2026-44544`), and `deviceRevocationEpoch`. -/
structure IxNSAuthClaim where
  aid                   : Address
  activeKeyAddr         : Address
  activeSigAlg          : SigAlg := .slhDsaBlake2b256s
  nextKeyDigest         : Option Address := none
  governanceQuorumAid   : Option Address := none
  keyEpoch              : UInt64 := 0
  deviceRevocationEpoch : UInt64 := 0
  policySeq             : UInt64 := 0
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IxNSAuthClaim

def encodeCanonical (c : IxNSAuthClaim) : ByteArray :=
  let bs : List UInt8 :=
    encTagHeader .ixnsAuthClaim ++
      encAddr64 c.aid ++
      encAddr64 c.activeKeyAddr ++
      [c.activeSigAlg.subByte] ++
      encOpt encAddr64 c.nextKeyDigest ++
      encOpt encAddr64 c.governanceQuorumAid ++
      encU64LE c.keyEpoch ++
      encU64LE c.deviceRevocationEpoch ++
      encU64LE c.policySeq
  ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String IxNSAuthClaim := do
  let body ← stripTagHeader .ixnsAuthClaim bytes
  finishDecode "ixnsAuthClaim" (do
    let (aid, r1) ← decAddr64 body
    let (activeKeyAddr, r2) ← decAddr64 r1
    let (algB, r3) ← decU8 r2
    let activeSigAlg ← SigAlg.ofSubByte? algB
    let (nextKeyDigest, r4) ← decOpt decAddr64 r3
    let (governanceQuorumAid, r5) ← decOpt decAddr64 r4
    let (keyEpoch, r6) ← decU64LE r5
    let (deviceRevocationEpoch, r7) ← decU64LE r6
    let (policySeq, r8) ← decU64LE r7
    return ({ aid, activeKeyAddr, activeSigAlg, nextKeyDigest, governanceQuorumAid,
              keyEpoch, deviceRevocationEpoch, policySeq }, r8))

def address (c : IxNSAuthClaim) : Address := Address.b2m16Pure c.encodeCanonical

end IxNSAuthClaim

/-- `IxNSDelegationClaim` (`E8 21` `ObjectTag.ixnsDelegationClaim`):
    Sub-namespace delegation entry (`Lean.Name → Address(Proof(IxNSDelegationClaim))`),
    carrying distinct writer `subspaceId`, strictly monotonic `policySeq`, TTL `validUntil`,
    monotonic `revokedAtEpoch`, `DelegationCovenant`, KERI `nextKeyDigest`, and optional
    in-flight timelocked `PendingClawback`. -/
structure IxNSDelegationClaim where
  prefix_         : NsName
  parentAid       : Address
  delegateAid     : Address
  subspaceId      : Address
  policySeq       : UInt64
  validFrom       : UInt64 := 0
  validUntil      : Option UInt64 := none
  revokedAtEpoch  : Option UInt64 := none
  covenant        : DelegationCovenant
  nextKeyDigest   : Option Address := none
  pendingClawback : Option PendingClawback := none
  deriving BEq, Repr, Inhabited

namespace IxNSDelegationClaim

def encodeCanonical (c : IxNSDelegationClaim) : ByteArray :=
  let bs : List UInt8 :=
    encTagHeader .ixnsDelegationClaim ++
      c.prefix_.encodeBytes ++
      encAddr64 c.parentAid ++
      encAddr64 c.delegateAid ++
      encAddr64 c.subspaceId ++
      encU64LE c.policySeq ++
      encU64LE c.validFrom ++
      encOpt encU64LE c.validUntil ++
      encOpt encU64LE c.revokedAtEpoch ++
      c.covenant.encodeBytes ++
      encOpt encAddr64 c.nextKeyDigest ++
      encOpt PendingClawback.encodeBytes c.pendingClawback
  ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String IxNSDelegationClaim := do
  let body ← stripTagHeader .ixnsDelegationClaim bytes
  finishDecode "ixnsDelegationClaim" (do
    let (prefix_, r1) ← NsName.decodeBytes body
    let (parentAid, r2) ← decAddr64 r1
    let (delegateAid, r3) ← decAddr64 r2
    let (subspaceId, r4) ← decAddr64 r3
    let (policySeq, r5) ← decU64LE r4
    let (validFrom, r6) ← decU64LE r5
    let (validUntil, r7) ← decOpt decU64LE r6
    let (revokedAtEpoch, r8) ← decOpt decU64LE r7
    let (covenant, r9) ← DelegationCovenant.decodeBytes r8
    let (nextKeyDigest, r10) ← decOpt decAddr64 r9
    let (pendingClawback, r11) ← decOpt PendingClawback.decodeBytes r10
    return ({ prefix_, parentAid, delegateAid, subspaceId, policySeq, validFrom,
              validUntil, revokedAtEpoch, covenant, nextKeyDigest, pendingClawback }, r11))

def address (c : IxNSDelegationClaim) : Address := Address.b2m16Pure c.encodeCanonical

end IxNSDelegationClaim

/-- `IxNSRootClaim` (`E8 22` `ObjectTag.ixnsRootClaim`):
    Cycle-free global root `.` (`Lean.Name.anonymous`) commitment. `nextStateRoot` commits
    to all non-empty `Lean.Name`s, while resolving `.` returns `snapshot.rootProofAddr`. -/
structure IxNSRootClaim where
  chainId           : UInt64
  epochSeq          : UInt64
  prevRootProofAddr : Option Address
  prevStateRoot     : Address
  nextStateRoot     : Address
  forcedQueueHead   : UInt64 := 0
  forcedQueueTail   : UInt64 := 0
  forcedAcc         : Address := Address.zero
  starkVkDigest     : Option Address := none
  deriving BEq, DecidableEq, Repr, Inhabited

namespace IxNSRootClaim

def encodeCanonical (c : IxNSRootClaim) : ByteArray :=
  let bs : List UInt8 :=
    encTagHeader .ixnsRootClaim ++
      encU64LE c.chainId ++
      encU64LE c.epochSeq ++
      encOpt encAddr64 c.prevRootProofAddr ++
      encAddr64 c.prevStateRoot ++
      encAddr64 c.nextStateRoot ++
      encU64LE c.forcedQueueHead ++
      encU64LE c.forcedQueueTail ++
      encAddr64 c.forcedAcc ++
      encOpt encAddr64 c.starkVkDigest
  ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String IxNSRootClaim := do
  let body ← stripTagHeader .ixnsRootClaim bytes
  finishDecode "ixnsRootClaim" (do
    let (chainId, r1) ← decU64LE body
    let (epochSeq, r2) ← decU64LE r1
    let (prevRootProofAddr, r3) ← decOpt decAddr64 r2
    let (prevStateRoot, r4) ← decAddr64 r3
    let (nextStateRoot, r5) ← decAddr64 r4
    let (forcedQueueHead, r6) ← decU64LE r5
    let (forcedQueueTail, r7) ← decU64LE r6
    let (forcedAcc, r8) ← decAddr64 r7
    let (starkVkDigest, r9) ← decOpt decAddr64 r8
    return ({ chainId, epochSeq, prevRootProofAddr, prevStateRoot, nextStateRoot,
              forcedQueueHead, forcedQueueTail, forcedAcc, starkVkDigest }, r9))

def address (c : IxNSRootClaim) : Address := Address.b2m16Pure c.encodeCanonical

end IxNSRootClaim

/-- Atomic state-transition operation carried inside an `E8 23` `IxNSUpdateEnvelope`. -/
inductive IxNSUpdateOp where
  | bind (name : NsName) (proofAddr : Address) (claimKind : ClaimKindSummary)
  | unbind (name : NsName)
  | rename (oldName newName : NsName)
  | setDelegation (claim : IxNSDelegationClaim)
  | revokeDelegation (prefix_ : NsName) (revokedAtEpoch : UInt64) (newPolicySeq : UInt64)
  | initiateClawback (prefix_ : NsName) (notice : PendingClawback)
  | executeClawback (prefix_ : NsName) (newPolicySeq : UInt64) (quorumSig : PqSignature)
  | rotateKey (newKeyBytes : ByteArray) (newSigAlg : SigAlg) (newNextKeyDigest : Option Address)
              (newPolicySeq : UInt64)
  | bumpDeviceRevocationEpoch (newEpoch : UInt64) (newPolicySeq : UInt64)
  deriving Repr, Inhabited

namespace IxNSUpdateOp

def beq : IxNSUpdateOp → IxNSUpdateOp → Bool
  | .bind n1 a1 k1, .bind n2 a2 k2 => n1 == n2 && a1 == a2 && k1 == k2
  | .unbind n1, .unbind n2 => n1 == n2
  | .rename o1 n1, .rename o2 n2 => o1 == o2 && n1 == n2
  | .setDelegation c1, .setDelegation c2 => c1 == c2
  | .revokeDelegation p1 e1 s1, .revokeDelegation p2 e2 s2 => p1 == p2 && e1 == e2 && s1 == s2
  | .initiateClawback p1 n1, .initiateClawback p2 n2 => p1 == p2 && n1 == n2
  | .executeClawback p1 s1 q1, .executeClawback p2 s2 q2 => p1 == p2 && s1 == s2 && q1 == q2
  | .rotateKey k1 a1 d1 s1, .rotateKey k2 a2 d2 s2 =>
    k1.data == k2.data && a1 == a2 && d1 == d2 && s1 == s2
  | .bumpDeviceRevocationEpoch e1 s1, .bumpDeviceRevocationEpoch e2 s2 => e1 == e2 && s1 == s2
  | _, _ => false

instance : BEq IxNSUpdateOp := ⟨IxNSUpdateOp.beq⟩

def encodeBytes : IxNSUpdateOp → List UInt8
  | .bind name addr ck => 0 :: (name.encodeBytes ++ encAddr64 addr ++ ck.encodeBytes)
  | .unbind name => 1 :: name.encodeBytes
  | .rename oldN newN => 2 :: (oldN.encodeBytes ++ newN.encodeBytes)
  | .setDelegation c => 3 :: encBytes c.encodeCanonical
  | .revokeDelegation p revEp seq => 4 :: (p.encodeBytes ++ encU64LE revEp ++ encU64LE seq)
  | .initiateClawback p pc => 5 :: (p.encodeBytes ++ pc.encodeBytes)
  | .executeClawback p seq qsig => 6 :: (p.encodeBytes ++ encU64LE seq ++ qsig.encodeBytes)
  | .rotateKey kb alg nextD seq =>
    7 :: (encBytes kb ++ [alg.subByte] ++ encOpt encAddr64 nextD ++ encU64LE seq)
  | .bumpDeviceRevocationEpoch ep seq => 8 :: (encU64LE ep ++ encU64LE seq)

def decodeBytes : List UInt8 → Option (IxNSUpdateOp × List UInt8)
  | 0 :: r => do
    let (name, r1) ← NsName.decodeBytes r
    let (addr, r2) ← decAddr64 r1
    let (ck, r3) ← ClaimKindSummary.decodeBytes r2
    return (.bind name addr ck, r3)
  | 1 :: r => (NsName.decodeBytes r).map fun (n, rest) => (.unbind n, rest)
  | 2 :: r => do
    let (oldN, r1) ← NsName.decodeBytes r
    let (newN, r2) ← NsName.decodeBytes r1
    return (.rename oldN newN, r2)
  | 3 :: r => do
    let (raw, r1) ← decBytes r
    match IxNSDelegationClaim.decodeCanonical raw with
    | .ok c => some (.setDelegation c, r1)
    | .error _ => none
  | 4 :: r => do
    let (p, r1) ← NsName.decodeBytes r
    let (revEp, r2) ← decU64LE r1
    let (seq, r3) ← decU64LE r2
    return (.revokeDelegation p revEp seq, r3)
  | 5 :: r => do
    let (p, r1) ← NsName.decodeBytes r
    let (pc, r2) ← PendingClawback.decodeBytes r1
    return (.initiateClawback p pc, r2)
  | 6 :: r => do
    let (p, r1) ← NsName.decodeBytes r
    let (seq, r2) ← decU64LE r1
    let (qsig, r3) ← PqSignature.decodeBytes r2
    return (.executeClawback p seq qsig, r3)
  | 7 :: r => do
    let (kb, r1) ← decBytes r
    let (algB, r2) ← decU8 r1
    let alg ← SigAlg.ofSubByte? algB
    let (nextD, r3) ← decOpt decAddr64 r2
    let (seq, r4) ← decU64LE r3
    return (.rotateKey kb alg nextD seq, r4)
  | 8 :: r => do
    let (ep, r1) ← decU64LE r
    let (seq, r2) ← decU64LE r1
    return (.bumpDeviceRevocationEpoch ep seq, r2)
  | _ => none

end IxNSUpdateOp

/-- `IxNSUpdateEnvelope` (`E8 23` `ObjectTag.ixnsUpdateEnvelope`):
    Signed atomic multi-op transition envelope. Never inlines full PQ cert chains —
    references any `EA 00` `DeviceCertV1` strictly by `64 B` `B2M16` `signerCertAddr?`! -/
structure IxNSUpdateEnvelope where
  zoneAid          : Address
  subspaceId       : Address
  expectedEpochSeq : UInt64
  citedEpoch       : UInt64
  policySeq        : UInt64
  signerCertAddr?  : Option Address := none
  ops              : List IxNSUpdateOp
  sig              : PqSignature
  deriving BEq, Repr, Inhabited

namespace IxNSUpdateEnvelope

def unsignedBytes (e : IxNSUpdateEnvelope) : List UInt8 :=
  encAddr64 e.zoneAid ++
    encAddr64 e.subspaceId ++
    encU64LE e.expectedEpochSeq ++
    encU64LE e.citedEpoch ++
    encU64LE e.policySeq ++
    encOpt encAddr64 e.signerCertAddr? ++
    encList IxNSUpdateOp.encodeBytes e.ops

def signingDigest (e : IxNSUpdateEnvelope) : Address :=
  digestToAddress (hashWithPersonal DomainTag.ixNsUpdateMsg.personal
    (ByteArray.mk e.unsignedBytes.toArray))

def encodeCanonical (e : IxNSUpdateEnvelope) : ByteArray :=
  let bs := encTagHeader .ixnsUpdateEnvelope ++ e.unsignedBytes ++ e.sig.encodeBytes
  ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String IxNSUpdateEnvelope := do
  let body ← stripTagHeader .ixnsUpdateEnvelope bytes
  finishDecode "ixnsUpdateEnvelope" (do
    let (zoneAid, r1) ← decAddr64 body
    let (subspaceId, r2) ← decAddr64 r1
    let (expectedEpochSeq, r3) ← decU64LE r2
    let (citedEpoch, r4) ← decU64LE r3
    let (policySeq, r5) ← decU64LE r4
    let (signerCertAddr?, r6) ← decOpt decAddr64 r5
    let (ops, r7) ← decList IxNSUpdateOp.decodeBytes r6
    let (sig, r8) ← PqSignature.decodeBytes r7
    return ({ zoneAid, subspaceId, expectedEpochSeq, citedEpoch, policySeq,
              signerCertAddr?, ops, sig }, r8))

end IxNSUpdateEnvelope

/-- `DeviceCertV1` (`EA 00` `ObjectTag.deviceCertV1`):
    Off-chain device/agent authentication certificate — zero laptop metadata in global `IxNS`! -/
structure DeviceCertV1 where
  ownerAid           : Address
  deviceKeyAddr      : Address
  deviceSigAlg       : SigAlg
  subspaceId         : Address
  issuedAtEpoch      : UInt64
  validUntil         : UInt64
  minRevocationEpoch : UInt64
  allowedPrefix      : NsName
  ownerSig           : PqSignature
  deriving BEq, Repr, Inhabited

namespace DeviceCertV1

def unsignedBytes (c : DeviceCertV1) : List UInt8 :=
  encAddr64 c.ownerAid ++
    encAddr64 c.deviceKeyAddr ++
    [c.deviceSigAlg.subByte] ++
    encAddr64 c.subspaceId ++
    encU64LE c.issuedAtEpoch ++
    encU64LE c.validUntil ++
    encU64LE c.minRevocationEpoch ++
    c.allowedPrefix.encodeBytes

def signingDigest (c : DeviceCertV1) : Address :=
  digestToAddress (hashWithPersonal DomainTag.ixNsAuthMsg.personal
    (ByteArray.mk ([0xD0] ++ c.unsignedBytes).toArray))

def encodeCanonical (c : DeviceCertV1) (ver : IxVersion := IxVersion.current) : ByteArray :=
  let bs := encTagHeader .deviceCertV1 ver ++ c.unsignedBytes ++ c.ownerSig.encodeBytes
  ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String DeviceCertV1 := do
  let body ← stripTagHeader .deviceCertV1 bytes
  finishDecode "deviceCertV1" (do
    let (ownerAid, r1) ← decAddr64 body
    let (deviceKeyAddr, r2) ← decAddr64 r1
    let (algB, r3) ← decU8 r2
    let deviceSigAlg ← SigAlg.ofSubByte? algB
    let (subspaceId, r4) ← decAddr64 r3
    let (issuedAtEpoch, r5) ← decU64LE r4
    let (validUntil, r6) ← decU64LE r5
    let (minRevocationEpoch, r7) ← decU64LE r6
    let (allowedPrefix, r8) ← NsName.decodeBytes r7
    let (ownerSig, r9) ← PqSignature.decodeBytes r8
    return ({ ownerAid, deviceKeyAddr, deviceSigAlg, subspaceId, issuedAtEpoch,
              validUntil, minRevocationEpoch, allowedPrefix, ownerSig }, r9))

def address (c : DeviceCertV1) : Address := Address.b2m16Pure c.encodeCanonical

end DeviceCertV1

/-- One revoked device entry in an `EA 01` `DeviceRevocationList` preserving cited-epoch validity. -/
structure RevokedDeviceEntry where
  deviceKeyAddr  : Address
  revokedAtEpoch : UInt64
  deriving BEq, DecidableEq, Repr, Inhabited

/-- `DeviceRevocationList` (`EA 01` `ObjectTag.deviceRevocationList`):
    Home-node DRL signed by the owner's cold root key. Historical signatures at
    `citedEpoch < revokedAtEpoch` stay valid while `citedEpoch ≥ revokedAtEpoch` fail closed! -/
structure DeviceRevocationList where
  ownerAid        : Address
  revocationEpoch : UInt64
  revokedDevices  : List RevokedDeviceEntry
  ownerSig        : PqSignature
  deriving BEq, Repr, Inhabited

namespace DeviceRevocationList

def encEntry (e : RevokedDeviceEntry) : List UInt8 :=
  encAddr64 e.deviceKeyAddr ++ encU64LE e.revokedAtEpoch

def decEntry (bs : List UInt8) : Option (RevokedDeviceEntry × List UInt8) := do
  let (deviceKeyAddr, r1) ← decAddr64 bs
  let (revokedAtEpoch, r2) ← decU64LE r1
  return ({ deviceKeyAddr, revokedAtEpoch }, r2)

def unsignedBytes (d : DeviceRevocationList) : List UInt8 :=
  encAddr64 d.ownerAid ++ encU64LE d.revocationEpoch ++ encList encEntry d.revokedDevices

def signingDigest (d : DeviceRevocationList) : Address :=
  digestToAddress (hashWithPersonal DomainTag.ixNsAuthMsg.personal
    (ByteArray.mk ([0xD1] ++ d.unsignedBytes).toArray))

def encodeCanonical (d : DeviceRevocationList) (ver : IxVersion := IxVersion.current) : ByteArray :=
  let bs := encTagHeader .deviceRevocationList ver ++ d.unsignedBytes ++ d.ownerSig.encodeBytes
  ByteArray.mk bs.toArray

def decodeCanonical (bytes : ByteArray) : Except String DeviceRevocationList := do
  let body ← stripTagHeader .deviceRevocationList bytes
  finishDecode "deviceRevocationList" (do
    let (ownerAid, r1) ← decAddr64 body
    let (revocationEpoch, r2) ← decU64LE r1
    let (revokedDevices, r3) ← decList decEntry r2
    let (ownerSig, r4) ← PqSignature.decodeBytes r3
    return ({ ownerAid, revocationEpoch, revokedDevices, ownerSig }, r4))

/-- Look up the earliest `revokedAtEpoch` for `deviceKeyAddr` in this DRL, if revoked. -/
def revokedAt? (d : DeviceRevocationList) (deviceKeyAddr : Address) : Option UInt64 :=
  (d.revokedDevices.find? (fun e => e.deviceKeyAddr == deviceKeyAddr)).map (·.revokedAtEpoch)

end DeviceRevocationList

/-! ## 4. Authority-Polymorphic `EpochCheckpointV1` (`EA 07`, Unified with `crates/ixde-git/src/ns.rs`) -/

/-- Smooth 4-stage finality ladder (`docs/0.7-ixns-plan.md` §3.2):
    - `localSelfSigned`  (Stage 0a, `0.7` Solo): offline solo / local swarm
    - `singleNotary`     (Stage 0b, `0.7` Team): trusted blind team `ixde-notary`
    - `witnessQuorum`    (Stage 1,  `0.8` Alpha): t-of-n `BlackQuartz` (`F9 20`) C2SP witnesses
    - `valusCrossTrust`  (Stage 2,  `1.0` Valus): global Valus Handover + `ForcedQueue` + `F8 22` -/
inductive FinalityProof where
  | localSelfSigned (sig : PqSignature)
  | singleNotary    (notaryAid : Address) (sig : PqSignature)
  | witnessQuorum   (quorumId : Address) (bitmap : UInt64) (sigs : List ByteArray)
  | valusCrossTrust (valusSetId : Address) (rootProofAddr : Address)
                    (forcedQueueHead forcedQueueTail : UInt64) (forcedAcc : Address)
  deriving Repr, Inhabited

namespace FinalityProof

private def beqByteArrayList : List ByteArray → List ByteArray → Bool
  | [], [] => true
  | a :: as, b :: bs => a.data == b.data && beqByteArrayList as bs
  | _, _ => false

def beq : FinalityProof → FinalityProof → Bool
  | .localSelfSigned s1, .localSelfSigned s2 => s1 == s2
  | .singleNotary n1 s1, .singleNotary n2 s2 => n1 == n2 && s1 == s2
  | .witnessQuorum q1 b1 ss1, .witnessQuorum q2 b2 ss2 =>
    q1 == q2 && b1 == b2 && beqByteArrayList ss1 ss2
  | .valusCrossTrust v1 r1 h1 t1 a1, .valusCrossTrust v2 r2 h2 t2 a2 =>
    v1 == v2 && r1 == r2 && h1 == h2 && t1 == t2 && a1 == a2
  | _, _ => false

instance : BEq FinalityProof := ⟨FinalityProof.beq⟩

def encodeBytes : FinalityProof → List UInt8
  | .localSelfSigned sig => 0 :: sig.encodeBytes
  | .singleNotary notaryAid sig => 1 :: (encAddr64 notaryAid ++ sig.encodeBytes)
  | .witnessQuorum quorumId bitmap sigs =>
    2 :: (encAddr64 quorumId ++ encU64LE bitmap ++ encList encBytes sigs)
  | .valusCrossTrust valusSetId rootProofAddr fqHead fqTail fqAcc =>
    3 :: (encAddr64 valusSetId ++ encAddr64 rootProofAddr ++
          encU64LE fqHead ++ encU64LE fqTail ++ encAddr64 fqAcc)

def decodeBytes : List UInt8 → Option (FinalityProof × List UInt8)
  | 0 :: r => (PqSignature.decodeBytes r).map fun (s, rest) => (.localSelfSigned s, rest)
  | 1 :: r => do
    let (notaryAid, r1) ← decAddr64 r
    let (sig, r2) ← PqSignature.decodeBytes r1
    return (.singleNotary notaryAid sig, r2)
  | 2 :: r => do
    let (quorumId, r1) ← decAddr64 r
    let (bitmap, r2) ← decU64LE r1
    let (sigs, r3) ← decList decBytes r2
    return (.witnessQuorum quorumId bitmap sigs, r3)
  | 3 :: r => do
    let (valusSetId, r1) ← decAddr64 r
    let (rootProofAddr, r2) ← decAddr64 r1
    let (fqHead, r3) ← decU64LE r2
    let (fqTail, r4) ← decU64LE r3
    let (fqAcc, r5) ← decAddr64 r4
    return (.valusCrossTrust valusSetId rootProofAddr fqHead fqTail fqAcc, r5)
  | _ => none

end FinalityProof

/-- Authority-polymorphic `EpochCheckpointV1` (`Ix.TagRegistry` `EA 07` `epochBundle`).
    Bit-exact wire parity with `crates/ixde-git/src/ns.rs::EpochCheckpointV1`! -/
structure EpochCheckpointV1 where
  version            : UInt16 := 0x0006
  chainId            : UInt64 := 0
  zoneAid            : Address
  epochSeq           : UInt64
  prevCheckpoint     : Option Address := none
  genesisStateRoot   : Address
  stateRoot          : Address
  envRoot            : Option Address := none
  marginRoot         : Option Address := none
  milestoneProofAddr : Option Address := none
  starkVkDigest      : Option Address := none
  marginProof513     : Option ByteArray := none
  finality           : FinalityProof
  deriving Repr, Inhabited

namespace EpochCheckpointV1

def beq (a b : EpochCheckpointV1) : Bool :=
  a.version == b.version &&
  a.chainId == b.chainId &&
  a.zoneAid == b.zoneAid &&
  a.epochSeq == b.epochSeq &&
  a.prevCheckpoint == b.prevCheckpoint &&
  a.genesisStateRoot == b.genesisStateRoot &&
  a.stateRoot == b.stateRoot &&
  a.envRoot == b.envRoot &&
  a.marginRoot == b.marginRoot &&
  a.milestoneProofAddr == b.milestoneProofAddr &&
  a.starkVkDigest == b.starkVkDigest &&
  (match a.marginProof513, b.marginProof513 with
   | none, none => true
   | some x, some y => x.data == y.data
   | _, _ => false) &&
  a.finality == b.finality

instance : BEq EpochCheckpointV1 := ⟨EpochCheckpointV1.beq⟩

/-- Unsigned canonical body covered by `finality` signatures (`DomainTag.ixNsUpdateMsg`). -/
def unsignedBytes (cp : EpochCheckpointV1) : List UInt8 :=
  encU16LE cp.version ++
    encU64LE cp.chainId ++
    encAddr64 cp.zoneAid ++
    encU64LE cp.epochSeq ++
    encOpt encAddr64 cp.prevCheckpoint ++
    encAddr64 cp.genesisStateRoot ++
    encAddr64 cp.stateRoot ++
    encOpt encAddr64 cp.envRoot ++
    encOpt encAddr64 cp.marginRoot ++
    encOpt encAddr64 cp.milestoneProofAddr ++
    encOpt encAddr64 cp.starkVkDigest ++
    encOpt encBytes cp.marginProof513

/-- Domain-separated `64 B` signing digest matching `crates/ixde-git/src/ns.rs::signing_digest`. -/
def signingDigest (cp : EpochCheckpointV1) : Address :=
  digestToAddress (hashWithPersonal DomainTag.ixNsUpdateMsg.personal
    (ByteArray.mk cp.unsignedBytes.toArray))

/-- Canonical binary `EA 07` wire bytes (ZERO JSON), bit-exact with `crates/ixde-git/src/ns.rs`. -/
def encodeCanonical (cp : EpochCheckpointV1)
    (ver : IxVersion := IxVersion.current) : Except String ByteArray :=
  match cp.marginProof513 with
  | some mp =>
    if mp.size > MARGIN_MAX_WIRE_BYTES then
      .error s!"epochCheckpointV1: marginProof513 size {mp.size} exceeds {MARGIN_MAX_WIRE_BYTES} B"
    else
      let bs := encTagHeader .epochBundle ver ++ cp.unsignedBytes ++ cp.finality.encodeBytes
      .ok (ByteArray.mk bs.toArray)
  | none =>
    let bs := encTagHeader .epochBundle ver ++ cp.unsignedBytes ++ cp.finality.encodeBytes
    .ok (ByteArray.mk bs.toArray)

/-- Fail-closed decoder for canonical binary `EA 07` `EpochCheckpointV1`. -/
def decodeCanonical (bytes : ByteArray) : Except String EpochCheckpointV1 := do
  let body ← stripTagHeader .epochBundle bytes
  let cp ← finishDecode "epochCheckpointV1" (do
    let (version, r1) ← decU16LE body
    let (chainId, r2) ← decU64LE r1
    let (zoneAid, r3) ← decAddr64 r2
    let (epochSeq, r4) ← decU64LE r3
    let (prevCheckpoint, r5) ← decOpt decAddr64 r4
    let (genesisStateRoot, r6) ← decAddr64 r5
    let (stateRoot, r7) ← decAddr64 r6
    let (envRoot, r8) ← decOpt decAddr64 r7
    let (marginRoot, r9) ← decOpt decAddr64 r8
    let (milestoneProofAddr, r10) ← decOpt decAddr64 r9
    let (starkVkDigest, r11) ← decOpt decAddr64 r10
    let (marginProof513, r12) ← decOpt decBytes r11
    let (finality, r13) ← FinalityProof.decodeBytes r12
    return ({ version, chainId, zoneAid, epochSeq, prevCheckpoint, genesisStateRoot,
              stateRoot, envRoot, marginRoot, milestoneProofAddr, starkVkDigest,
              marginProof513, finality }, r13))
  if cp.version != 0x0006 && cp.version != 0x0100 then
    throw s!"epochCheckpointV1: unsupported checkpoint version {cp.version}"
  if let some mp := cp.marginProof513 then
    if mp.size > MARGIN_MAX_WIRE_BYTES then
      throw s!"epochCheckpointV1: marginProof513 size {mp.size} exceeds {MARGIN_MAX_WIRE_BYTES} B"
  return cp

/-- Canonical `64 B` `B2M16` address of this signed `EA 07` checkpoint. -/
def address (cp : EpochCheckpointV1) : Except String Address := do
  let raw ← cp.encodeCanonical
  return Address.b2m16Pure raw

end EpochCheckpointV1

end IxDE.IxNS
