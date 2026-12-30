import Ix.Address
import Ix.TagRegistry
import Ix.Version
import Ix.Crypto.Blake2b512
import Cryptix.BlackQuartz
import Cryptix.CertiMLDSA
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
def encodeBytes (s : PqSignature) (ver : IxVersion := IxVersion.current) :
    Except String (List UInt8) := do
  let kBs ← encAddr64 s.signerKeyAddr
  let sBs ← encBytes s.sigBytes
  return [0xF9, s.alg.subByte, ver.major, ver.minor] ++ kBs ++ sBs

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
    Instantiated in production by `mkPqSigVerifier` (`Cryptix.BlackQuartz` `F9 20`/`F9 21`
    + `Cryptix.CertiMLDSA` `F9 22`); NEVER keyless public-input hashing (`P0-1`)! -/
abbrev PqSigVerifier := SigAlg → Address → Address → ByteArray → Bool

/-- Default fail-closed `PqSigVerifier` rejecting every unauthenticated signature (`P0-1`). -/
def failClosedSigVerifier : PqSigVerifier := fun _ _ _ _ => false

/-- Frozen 16-byte pure-mode context bound into every FIPS 205 (`BlackQuartz`) and FIPS 204
    (`ML-DSA-87`) signature produced or verified by `IxNS`. -/
def ixnsPqSigContext : ByteArray := DomainTag.ixNsAuthMsg.personal

/-- Canonical `64 B` key address derived from raw PQ public-key bytes via frozen
    `DomainTag.ixNsPkHash` (matches `validateKeyRotation` bit-for-bit!). -/
def pkToKeyAddr (pkBytes : ByteArray) : Address :=
  digestToAddress (hashWithPersonal DomainTag.ixNsPkHash.personal pkBytes)

/-- Real post-quantum signing keypair (`BlackQuartz` `F9 20`/`F9 21` or `ML-DSA-87` `F9 22`).
    Never derived from a weak seed string; generate strictly from OS CSPRNG entropy (`P0-1`). -/
structure PqKeyPair where
  alg     : SigAlg
  pk      : ByteArray
  sk      : ByteArray
  keyAddr : Address
  deriving BEq, Inhabited

instance : Repr PqKeyPair where
  reprPrec kp _ :=
    s!"PqKeyPair(alg := {repr kp.alg}, keyAddr := {hexOfAddr kp.keyAddr}, pkBytes := {kp.pk.size}, sk := <redacted>)"

/-- Expected public-key byte length for each closed-set production `SigAlg`. -/
def SigAlg.expectedPkBytes : SigAlg → Nat
  | .slhDsaBlake2b256s => Cryptix.BlackQuartz.pkBytes
  | .slhDsaShake256s   => Cryptix.BlackQuartz.pkBytes
  | .mlDsa87CoSig      => Cryptix.CertiMLDSA.mlDsa87.pkSize

/-- Expected secret-key byte length for each closed-set production `SigAlg`. -/
def SigAlg.expectedSkBytes : SigAlg → Nat
  | .slhDsaBlake2b256s => Cryptix.BlackQuartz.skBytes
  | .slhDsaShake256s   => Cryptix.BlackQuartz.skBytes
  | .mlDsa87CoSig      => Cryptix.CertiMLDSA.mlDsa87.skSize

/-- Required OS CSPRNG entropy bytes for `pqKeygenFromEntropy`. -/
def SigAlg.keygenEntropyBytes : SigAlg → Nat
  | .slhDsaBlake2b256s => 3 * Cryptix.BlackQuartz.nBytes  -- 96 B: skSeed || skPrf || pkSeed
  | .slhDsaShake256s   => 3 * Cryptix.BlackQuartz.nBytes  -- 96 B: skSeed || skPrf || pkSeed
  | .mlDsa87CoSig      => 32                              -- 32 B: xi

/-- Generate a real post-quantum keypair (`F9 20` `SLH-DSA-BLAKE2b-256s`, `F9 21`
    `SLH-DSA-SHAKE-256s`, or `F9 22` `ML-DSA-87`) from CSPRNG entropy (`P0-1`). -/
def pqKeygenFromEntropy (alg : SigAlg) (entropy : ByteArray) : Except String PqKeyPair := do
  let reqLen := alg.keygenEntropyBytes
  if entropy.size != reqLen then
    throw s!"pqKeygen: expected {reqLen} bytes of entropy for {repr alg}, got {entropy.size}"
  match alg with
  | .slhDsaBlake2b256s =>
    let kp := Cryptix.BlackQuartz.Blake2b256s.keygenFromSeeds
      (entropy.extract 0 32) (entropy.extract 32 64) (entropy.extract 64 96)
    return { alg, pk := kp.pk, sk := kp.sk, keyAddr := pkToKeyAddr kp.pk }
  | .slhDsaShake256s =>
    let kp := Cryptix.BlackQuartz.Shake256s.keygenFromSeeds
      (entropy.extract 0 32) (entropy.extract 32 64) (entropy.extract 64 96)
    return { alg, pk := kp.pk, sk := kp.sk, keyAddr := pkToKeyAddr kp.pk }
  | .mlDsa87CoSig =>
    match Cryptix.CertiMLDSA.keygen87 entropy with
    | none => throw "pqKeygen: ML-DSA-87 keygen failed"
    | some (pk, sk) => return { alg, pk, sk, keyAddr := pkToKeyAddr pk }

/-- Validate internal consistency of a loaded `PqKeyPair` (lengths + `pkToKeyAddr` + embedded PK). -/
def PqKeyPair.validate (kp : PqKeyPair) : Except String Unit := do
  if kp.pk.size != kp.alg.expectedPkBytes then
    throw s!"pqKeyPair: invalid pk length {kp.pk.size} for {repr kp.alg}"
  if kp.sk.size != kp.alg.expectedSkBytes then
    throw s!"pqKeyPair: invalid sk length {kp.sk.size} for {repr kp.alg}"
  if pkToKeyAddr kp.pk != kp.keyAddr then
    throw "pqKeyPair: keyAddr does not match pkToKeyAddr(pk)"
  match kp.alg with
  | .slhDsaBlake2b256s | .slhDsaShake256s =>
    let embeddedPk := kp.sk.extract (2 * Cryptix.BlackQuartz.nBytes) Cryptix.BlackQuartz.skBytes
    if embeddedPk.data != kp.pk.data then
      throw "pqKeyPair: BlackQuartz sk embedded public key mismatches pk"
  | .mlDsa87CoSig => pure ()
  pure ()

/-- Sign `msgDigest` with a real post-quantum secret key + 32 bytes of CSPRNG hedging entropy
    (with mandatory verify-after-sign fault-injection abort inside `BlackQuartz`, `P0-1`). -/
def pqSignWithEntropy (kp : PqKeyPair) (msgDigest : Address) (optRand : ByteArray) :
    Except String PqSignature := do
  kp.validate
  if msgDigest.hash.size != 64 then
    throw s!"pqSign: malformed msgDigest width {msgDigest.hash.size}"
  if optRand.size != 32 then
    throw s!"pqSign: expected 32 bytes optRand, got {optRand.size}"
  let sigBytes ← match kp.alg with
    | .slhDsaBlake2b256s =>
      match Cryptix.BlackQuartz.Blake2b256s.signWithOptRand kp.sk ixnsPqSigContext msgDigest.hash optRand with
      | .ok s => pure s
      | .error e => throw s!"pqSign(F9 20 BlackQuartz): {repr e}"
    | .slhDsaShake256s =>
      match Cryptix.BlackQuartz.Shake256s.signWithOptRand kp.sk ixnsPqSigContext msgDigest.hash optRand with
      | .ok s => pure s
      | .error e => throw s!"pqSign(F9 21 SLH-DSA-SHAKE): {repr e}"
    | .mlDsa87CoSig =>
      match Cryptix.CertiMLDSA.sign87 kp.sk msgDigest.hash ixnsPqSigContext optRand with
      | some s => pure s
      | none => throw "pqSign(F9 22 ML-DSA-87): signing failed"
  return { alg := kp.alg, signerKeyAddr := kp.keyAddr, sigBytes }

/-- Real cryptographic verification of `(alg, sigBytes)` over `msgDigest` against raw public key
    `pkBytes`, binding `pkToKeyAddr pkBytes == expectedKeyAddr` fail-closed (`P0-1`). -/
def pqVerifyWithPubKey (alg : SigAlg) (pkBytes : ByteArray)
    (expectedKeyAddr msgDigest : Address) (sigBytes : ByteArray) : Bool :=
  if msgDigest.hash.size != 64 || pkBytes.size != alg.expectedPkBytes then
    false
  else if pkToKeyAddr pkBytes != expectedKeyAddr then
    false
  else
    match alg with
    | .slhDsaBlake2b256s =>
      Cryptix.BlackQuartz.Blake2b256s.verify pkBytes ixnsPqSigContext msgDigest.hash sigBytes
    | .slhDsaShake256s =>
      Cryptix.BlackQuartz.Shake256s.verify pkBytes ixnsPqSigContext msgDigest.hash sigBytes
    | .mlDsa87CoSig =>
      Cryptix.CertiMLDSA.verify87 pkBytes msgDigest.hash ixnsPqSigContext sigBytes

/-- Production `PqSigVerifier` backed by an explicit public-key keyring (`keyAddr ↦ pkBytes`).
    Fails closed (`false`) whenever a key is absent, malformed, or fails real PQ verification! -/
def mkPqSigVerifier (pkLookup : Address → Option ByteArray) : PqSigVerifier :=
  fun alg signerKeyAddr msgDigest sigBytes =>
    match pkLookup signerKeyAddr with
    | none => false
    | some pkBytes => pqVerifyWithPubKey alg pkBytes signerKeyAddr msgDigest sigBytes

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
def noticeSigningDigest (pc : PendingClawback) : Except String Address := do
  let pfxBs ← pc.targetPrefix.encodeBytes
  let justBs ← encAddr64 pc.justificationHash
  let newDelBs ← encOpt encAddr64 pc.newDelegateAid
  let govBs ← encAddr64 pc.governanceQuorumAid
  let payload : List UInt8 :=
    [0xC1] ++ pfxBs ++ encU64LE pc.noticeEpoch ++ encU64LE pc.executeAfterEpoch ++
      justBs ++ newDelBs ++ govBs
  return digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

/-- Domain-separated signing digest for executing a mature `PendingClawback` at `execEpoch`. -/
def execSigningDigest (pc : PendingClawback) (execEpoch : UInt64) (newPolicySeq : UInt64) :
    Except String Address := do
  let nDig ← pc.noticeSigningDigest
  let nDigBs ← encAddr64 nDig
  let payload : List UInt8 :=
    [0xC2] ++ nDigBs ++ encU64LE execEpoch ++ encU64LE newPolicySeq
  return digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

def encodeBytes (pc : PendingClawback) : Except String (List UInt8) := do
  let pfxBs ← pc.targetPrefix.encodeBytes
  let justBs ← encAddr64 pc.justificationHash
  let newDelBs ← encOpt encAddr64 pc.newDelegateAid
  let govBs ← encAddr64 pc.governanceQuorumAid
  let sigBs ← pc.quorumSig.encodeBytes
  return pfxBs ++ encU64LE pc.noticeEpoch ++ encU64LE pc.executeAfterEpoch ++
    justBs ++ newDelBs ++ govBs ++ sigBs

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

def encodeBytes : ClaimKindSummary → Except String (List UInt8)
  | .checkClaim zs unc sec => .ok ([0] ++ encBool zs ++ encBool unc ++ [encSecurityLevel sec])
  | .evalClaim d           => (encAddr64 d).map (1 :: ·)
  | .compileClaim vs       => .ok (2 :: encBool vs)
  | .authorityClaim        => .ok [3]
  | .elabClaimV2 zs        => .ok (4 :: encBool zs)
  | .revealBlob            => .ok [5]
  | .customClaim a         => (encAddr64 a).map (6 :: ·)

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

def encodeBytes : SubtreePredicate → Except String (List UInt8)
  | .any => .ok [0]
  | .requireCheck zs unc sec => .ok ([1] ++ encBool zs ++ encBool unc ++ [encSecurityLevel sec])
  | .requireEval d? => (encOpt encAddr64 d?).map (2 :: ·)
  | .requireCompile vs => .ok (3 :: encBool vs)
  | .requireAuthorityOnly => .ok [4]
  | .requireCustom a => (encAddr64 a).map (5 :: ·)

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

/-- Canonical alias for `NsName` (`Lean.Name` segment sequence, `docs/0.7-ixns-plan.md` §2.1 & §6.2). -/
abbrev IxNsName := NsName

/-- Disjoint 12-byte binary sub-magic (`0xFFFFFFFF || "IXNSPOL\x01"`) under `F8 21`
    for canonical standalone `TransitionPolicy` `.ixon` payloads. -/
def TRANSITION_POLICY_MAGIC : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0x49, 0x58, 0x4E, 0x53, 0x50, 0x4F, 0x4C, 0x01]

/-- Disjoint 12-byte binary sub-magic (`0xFFFFFFFF || "IXNSCTX\x01"`) under `F8 21`
    for canonical standalone `TransitionCtx` `.ixon` payloads. -/
def TRANSITION_CTX_MAGIC : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0x49, 0x58, 0x4E, 0x53, 0x43, 0x54, 0x58, 0x01]

/-- Disjoint 12-byte binary sub-magic (`0xFFFFFFFF || "IXNSTRN\x01"`) under `F8 21`
    for canonical standalone `ZoneTransitionEvidence` `.ixon` payloads. -/
def TRANSITION_EVIDENCE_MAGIC : List UInt8 :=
  [0xFF, 0xFF, 0xFF, 0xFF, 0x49, 0x58, 0x4E, 0x53, 0x54, 0x52, 0x4E, 0x01]

def stripMagicPrefix (pfx bs : List UInt8) : Option (List UInt8) :=
  match pfx, bs with
  | [], rest => some rest
  | a :: as, b :: rest => if a == b then stripMagicPrefix as rest else none
  | _ :: _, [] => none

/-- Verification mode for a programmable `.custom` `ZoneTransitionFn` (`docs/0.7-ixns-plan.md` §6.2):
    - `evalClaimStark vkDigest`: succinct `EvalClaim` / Pure Protocol `v7` STARK bound to `vkDigest`
    - `certiWhirF904 vkDigest`: succinct `< 500 KiB` transparent `CertiWHIR` (`F9 04 00 06`)
    - `certiWhirF905 vkDigest`: succinct `< 560 KiB` hiding ZOOK MSB `CertiWHIR` (`F9 05 00 06`)
    - `localFuelBounded maxFuel`: bounded local execution STRICTLY scoped to `.in.<sub...>` local
      overlay (unconditionally rejected on bare `.in` and ALL non-`.in.*` zones!) -/
inductive TransitionProofMode where
  | evalClaimStark   (vkDigest : Address)
  | certiWhirF904    (vkDigest : Address)
  | certiWhirF905    (vkDigest : Address)
  | localFuelBounded (maxFuel : Nat)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace TransitionProofMode

/-- True iff this proof mode executes locally (strictly restricted to `.in.*` local overlay!). -/
def isLocalOnly : TransitionProofMode → Bool
  | .localFuelBounded _ => true
  | _ => false

/-- True iff this proof mode requires an `O(1)`-verifiable succinct STARK/WHIR proof. -/
def requiresSuccinctProof (m : TransitionProofMode) : Bool := !m.isLocalOnly

/-- Pinned verifying-key digest for succinct proof modes (`none` for `.localFuelBounded`). -/
def vkDigest? : TransitionProofMode → Option Address
  | .evalClaimStark vk => some vk
  | .certiWhirF904 vk  => some vk
  | .certiWhirF905 vk  => some vk
  | .localFuelBounded _ => none

/-- Canonical binary encoding (ZERO JSON, fail-closed on malformed widths or `maxFuel ≥ 2^64`). -/
def encodeBytes : TransitionProofMode → Except String (List UInt8)
  | .evalClaimStark vk => (encAddr64 vk).map (0 :: ·)
  | .certiWhirF904 vk  => (encAddr64 vk).map (1 :: ·)
  | .certiWhirF905 vk  => (encAddr64 vk).map (2 :: ·)
  | .localFuelBounded maxFuel =>
    if maxFuel ≥ UInt64.size then
      .error s!"transitionProofMode: maxFuel {maxFuel} exceeds UInt64 max"
    else
      .ok (3 :: encU64LE (UInt64.ofNat maxFuel))

def decodeBytes : List UInt8 → Option (TransitionProofMode × List UInt8)
  | 0 :: r => (decAddr64 r).map fun (vk, rest) => (.evalClaimStark vk, rest)
  | 1 :: r => (decAddr64 r).map fun (vk, rest) => (.certiWhirF904 vk, rest)
  | 2 :: r => (decAddr64 r).map fun (vk, rest) => (.certiWhirF905 vk, rest)
  | 3 :: r => (decU64LE r).map fun (mf, rest) => (.localFuelBounded mf.toNat, rest)
  | _ => none

end TransitionProofMode

/-- Programmable sub-namespace transition policy bound inside `DelegationCovenant`
    (`docs/0.7-ixns-plan.md` §§1.2, 6.2):
    - `.builtinAuth` (DEFAULT): Gate `G3` canonical fast-path (`BlackQuartz` + KERI `nextKeyDigest`
      + `GovernanceMode` + `SubtreePredicate`, 100% wire-compatible with Gate `G3`!)
    - `.custom fnAddr proofMode`: content-addressed pure-Lean `ZoneTransitionFn` verified under
      `proofMode` (conjoined with ancestor `SubtreePredicate`s and governance protections!). -/
inductive TransitionPolicy where
  | builtinAuth
  | custom (fnAddr : Address) (proofMode : TransitionProofMode)
  deriving BEq, DecidableEq, Repr, Inhabited

namespace TransitionPolicy

def isCustom : TransitionPolicy → Bool
  | .builtinAuth => false
  | .custom _ _  => true

def encodeBytes : TransitionPolicy → Except String (List UInt8)
  | .builtinAuth => .ok [0]
  | .custom fnAddr mode => do
    let fBs ← encAddr64 fnAddr
    let mBs ← mode.encodeBytes
    return 1 :: (fBs ++ mBs)

def decodeBytes : List UInt8 → Option (TransitionPolicy × List UInt8)
  | 0 :: r => some (.builtinAuth, r)
  | 1 :: r => do
    let (fnAddr, r1) ← decAddr64 r
    let (mode, r2) ← TransitionProofMode.decodeBytes r1
    return (.custom fnAddr mode, r2)
  | _ => none

def encodeCanonical (p : TransitionPolicy) : Except String ByteArray := do
  let body ← p.encodeBytes
  return ByteArray.mk (encTagHeader .ixnsDelegationProof ++ TRANSITION_POLICY_MAGIC ++ body).toArray

def decodeCanonical (bytes : ByteArray) : Except String TransitionPolicy := do
  let body ← stripTagHeader .ixnsDelegationProof bytes
  let some rest := stripMagicPrefix TRANSITION_POLICY_MAGIC body
    | throw "transitionPolicy: missing disjoint binary magic header"
  finishDecode "transitionPolicy" (decodeBytes rest)

end TransitionPolicy

/-- Covenant bound to an `E8 21` `IxNSDelegationClaim` (defaults `transitionPolicy := .builtinAuth`
    so all Gate `G3` delegations stay 100% wire-compatible!). -/
structure DelegationCovenant where
  governanceMode      : GovernanceMode
  subtreePredicate    : SubtreePredicate := .any
  allowSubDelegation  : Bool := true
  allowLocalTombstone : Bool := false
  maxTtlEpochs        : Option UInt64 := none
  transitionPolicy    : TransitionPolicy := .builtinAuth
  deriving BEq, DecidableEq, Repr, Inhabited

namespace DelegationCovenant

/-- Gate `G3` 5-field base encoding (used inside `E8 21` `IxNSDelegationClaim` to preserve
    bit-exact `G3` wire & `B2M16` address compatibility for `.builtinAuth` delegations!). -/
def encodeBaseBytes (c : DelegationCovenant) : Except String (List UInt8) := do
  let spBs ← c.subtreePredicate.encodeBytes
  return c.governanceMode.encodeBytes ++
    spBs ++
    encBool c.allowSubDelegation ++
    encBool c.allowLocalTombstone ++
    encOptTotal encU64LE c.maxTtlEpochs

def decodeBaseBytes (bs : List UInt8) : Option (DelegationCovenant × List UInt8) := do
  let (governanceMode, r1) ← GovernanceMode.decodeBytes bs
  let (subtreePredicate, r2) ← SubtreePredicate.decodeBytes r1
  let (allowSubDelegation, r3) ← decBool r2
  let (allowLocalTombstone, r4) ← decBool r3
  let (maxTtlEpochs, r5) ← decOpt decU64LE r4
  return ({ governanceMode, subtreePredicate, allowSubDelegation,
            allowLocalTombstone, maxTtlEpochs, transitionPolicy := .builtinAuth }, r5)

/-- Canonical self-delimiting binary encoding of the complete `DelegationCovenant` including
    `transitionPolicy` (ZERO JSON). -/
def encodeBytes (c : DelegationCovenant) : Except String (List UInt8) := do
  let baseBs ← c.encodeBaseBytes
  let tpBs ← c.transitionPolicy.encodeBytes
  return baseBs ++ tpBs

def decodeBytes (bs : List UInt8) : Option (DelegationCovenant × List UInt8) := do
  let (base, r1) ← decodeBaseBytes bs
  let (tp, r2) ← TransitionPolicy.decodeBytes r1
  return ({ base with transitionPolicy := tp }, r2)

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

/-- Domain-separated Proof-of-Possession signing digest required from the incoming key during
    KERI key rotation (`P2-3`). -/
def rotationPopDigest (aid : Address) (keyEpoch : UInt64) (newKeyAddr : Address)
    (newNextKeyDigest : Option Address) (newPolicySeq : UInt64) : Except String Address := do
  let aidBs ← encAddr64 aid
  let nkBs ← encAddr64 newKeyAddr
  let nextBs ← encOpt encAddr64 newNextKeyDigest
  let payload : List UInt8 :=
    [0xA2] ++ aidBs ++ encU64LE keyEpoch ++ nkBs ++ nextBs ++ encU64LE newPolicySeq
  return digestToAddress (hashWithPersonal DomainTag.ixNsAuthMsg.personal (ByteArray.mk payload.toArray))

def encodeCanonical (c : IxNSAuthClaim) : Except String ByteArray := do
  let aidBs ← encAddr64 c.aid
  let akBs ← encAddr64 c.activeKeyAddr
  let nextBs ← encOpt encAddr64 c.nextKeyDigest
  let govBs ← encOpt encAddr64 c.governanceQuorumAid
  let bs : List UInt8 :=
    encTagHeader .ixnsAuthClaim ++
      aidBs ++ akBs ++ [c.activeSigAlg.subByte] ++ nextBs ++ govBs ++
      encU64LE c.keyEpoch ++ encU64LE c.deviceRevocationEpoch ++ encU64LE c.policySeq
  return ByteArray.mk bs.toArray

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

def address (c : IxNSAuthClaim) : Except String Address := do
  let raw ← c.encodeCanonical
  return Address.b2m16Pure raw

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

def encodeCanonical (c : IxNSDelegationClaim) : Except String ByteArray := do
  let pfxBs ← c.prefix_.encodeBytes
  let parBs ← encAddr64 c.parentAid
  let delBs ← encAddr64 c.delegateAid
  let subBs ← encAddr64 c.subspaceId
  let covBs ← c.covenant.encodeBaseBytes
  let nextBs ← encOpt encAddr64 c.nextKeyDigest
  let cbBs ← encOpt PendingClawback.encodeBytes c.pendingClawback
  -- Zero breaking wire change for Gate G3 `.builtinAuth`: omit trailer when `.builtinAuth`,
  -- append unique `0x01 || fnAddr[64] || proofMode` trailer when `.custom`!
  let tpTail ← match c.covenant.transitionPolicy with
    | .builtinAuth => .ok []
    | .custom _ _ => c.covenant.transitionPolicy.encodeBytes
  let bs : List UInt8 :=
    encTagHeader .ixnsDelegationClaim ++
      pfxBs ++ parBs ++ delBs ++ subBs ++
      encU64LE c.policySeq ++ encU64LE c.validFrom ++
      encOptTotal encU64LE c.validUntil ++
      encOptTotal encU64LE c.revokedAtEpoch ++
      covBs ++ nextBs ++ cbBs ++ tpTail
  return ByteArray.mk bs.toArray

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
    let (baseCov, r9) ← DelegationCovenant.decodeBaseBytes r8
    let (nextKeyDigest, r10) ← decOpt decAddr64 r9
    let (pendingClawback, r11) ← decOpt PendingClawback.decodeBytes r10
    let (tp, r12) ← match r11 with
      | [] => some (.builtinAuth, [])
      | 1 :: _ =>
        match TransitionPolicy.decodeBytes r11 with
        | some (p@(.custom _ _), rest) => some (p, rest)
        | _ => none
      | _ => none  -- Reject non-canonical explicit `[0]` trailer or garbage!
    let covenant := { baseCov with transitionPolicy := tp }
    return ({ prefix_, parentAid, delegateAid, subspaceId, policySeq, validFrom,
              validUntil, revokedAtEpoch, covenant, nextKeyDigest, pendingClawback }, r12))

def address (c : IxNSDelegationClaim) : Except String Address := do
  let raw ← c.encodeCanonical
  return Address.b2m16Pure raw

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

def encodeCanonical (c : IxNSRootClaim) : Except String ByteArray := do
  let prevRBs ← encOpt encAddr64 c.prevRootProofAddr
  let prevSBs ← encAddr64 c.prevStateRoot
  let nextSBs ← encAddr64 c.nextStateRoot
  let faccBs ← encAddr64 c.forcedAcc
  let vkBs ← encOpt encAddr64 c.starkVkDigest
  let bs : List UInt8 :=
    encTagHeader .ixnsRootClaim ++
      encU64LE c.chainId ++ encU64LE c.epochSeq ++
      prevRBs ++ prevSBs ++ nextSBs ++
      encU64LE c.forcedQueueHead ++ encU64LE c.forcedQueueTail ++
      faccBs ++ vkBs
  return ByteArray.mk bs.toArray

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

def address (c : IxNSRootClaim) : Except String Address := do
  let raw ← c.encodeCanonical
  return Address.b2m16Pure raw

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
              (newPolicySeq : UInt64) (newKeyPoPSig : PqSignature)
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
  | .rotateKey k1 a1 d1 s1 p1, .rotateKey k2 a2 d2 s2 p2 =>
    k1.data == k2.data && a1 == a2 && d1 == d2 && s1 == s2 && p1 == p2
  | .bumpDeviceRevocationEpoch e1 s1, .bumpDeviceRevocationEpoch e2 s2 => e1 == e2 && s1 == s2
  | _, _ => false

instance : BEq IxNSUpdateOp := ⟨IxNSUpdateOp.beq⟩

def encodeBytes : IxNSUpdateOp → Except String (List UInt8)
  | .bind name addr ck => do
    let nBs ← name.encodeBytes
    let aBs ← encAddr64 addr
    let kBs ← ck.encodeBytes
    return 0 :: (nBs ++ aBs ++ kBs)
  | .unbind name => name.encodeBytes.map (1 :: ·)
  | .rename oldN newN => do
    let oBs ← oldN.encodeBytes
    let nBs ← newN.encodeBytes
    return 2 :: (oBs ++ nBs)
  | .setDelegation c => do
    let raw ← c.encodeCanonical
    let cBs ← encBytes raw
    return 3 :: cBs
  | .revokeDelegation p revEp seq => do
    let pBs ← p.encodeBytes
    return 4 :: (pBs ++ encU64LE revEp ++ encU64LE seq)
  | .initiateClawback p pc => do
    let pBs ← p.encodeBytes
    let pcBs ← pc.encodeBytes
    return 5 :: (pBs ++ pcBs)
  | .executeClawback p seq qsig => do
    let pBs ← p.encodeBytes
    let qBs ← qsig.encodeBytes
    return 6 :: (pBs ++ encU64LE seq ++ qBs)
  | .rotateKey kb alg nextD seq popSig => do
    let kBs ← encBytes kb
    let nBs ← encOpt encAddr64 nextD
    let pBs ← popSig.encodeBytes
    return 7 :: (kBs ++ [alg.subByte] ++ nBs ++ encU64LE seq ++ pBs)
  | .bumpDeviceRevocationEpoch ep seq => .ok (8 :: (encU64LE ep ++ encU64LE seq))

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
    let (popSig, r5) ← PqSignature.decodeBytes r4
    return (.rotateKey kb alg nextD seq popSig, r5)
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

def unsignedBytes (e : IxNSUpdateEnvelope) : Except String (List UInt8) := do
  let zBs ← encAddr64 e.zoneAid
  let sBs ← encAddr64 e.subspaceId
  let cBs ← encOpt encAddr64 e.signerCertAddr?
  let oBs ← encList IxNSUpdateOp.encodeBytes e.ops
  return zBs ++ sBs ++ encU64LE e.expectedEpochSeq ++ encU64LE e.citedEpoch ++
    encU64LE e.policySeq ++ cBs ++ oBs

def signingDigest (e : IxNSUpdateEnvelope) : Except String Address := do
  let ub ← e.unsignedBytes
  return digestToAddress (hashWithPersonal DomainTag.ixNsUpdateMsg.personal
    (ByteArray.mk ub.toArray))

def encodeCanonical (e : IxNSUpdateEnvelope) : Except String ByteArray := do
  let ub ← e.unsignedBytes
  let sBs ← e.sig.encodeBytes
  return ByteArray.mk (encTagHeader .ixnsUpdateEnvelope ++ ub ++ sBs).toArray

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

def unsignedBytes (c : DeviceCertV1) : Except String (List UInt8) := do
  let oBs ← encAddr64 c.ownerAid
  let dBs ← encAddr64 c.deviceKeyAddr
  let sBs ← encAddr64 c.subspaceId
  let pBs ← c.allowedPrefix.encodeBytes
  return oBs ++ dBs ++ [c.deviceSigAlg.subByte] ++ sBs ++
    encU64LE c.issuedAtEpoch ++ encU64LE c.validUntil ++
    encU64LE c.minRevocationEpoch ++ pBs

def signingDigest (c : DeviceCertV1) : Except String Address := do
  let ub ← c.unsignedBytes
  return digestToAddress (hashWithPersonal DomainTag.ixNsAuthMsg.personal
    (ByteArray.mk ([0xD0] ++ ub).toArray))

def encodeCanonical (c : DeviceCertV1) (ver : IxVersion := IxVersion.current) :
    Except String ByteArray := do
  let ub ← c.unsignedBytes
  let sigBs ← c.ownerSig.encodeBytes
  return ByteArray.mk (encTagHeader .deviceCertV1 ver ++ ub ++ sigBs).toArray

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

def address (c : DeviceCertV1) : Except String Address := do
  let raw ← c.encodeCanonical
  return Address.b2m16Pure raw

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

def encEntry (e : RevokedDeviceEntry) : Except String (List UInt8) := do
  let kBs ← encAddr64 e.deviceKeyAddr
  return kBs ++ encU64LE e.revokedAtEpoch

def decEntry (bs : List UInt8) : Option (RevokedDeviceEntry × List UInt8) := do
  let (deviceKeyAddr, r1) ← decAddr64 bs
  let (revokedAtEpoch, r2) ← decU64LE r1
  return ({ deviceKeyAddr, revokedAtEpoch }, r2)

def unsignedBytes (d : DeviceRevocationList) : Except String (List UInt8) := do
  let oBs ← encAddr64 d.ownerAid
  let rBs ← encList encEntry d.revokedDevices
  return oBs ++ encU64LE d.revocationEpoch ++ rBs

def signingDigest (d : DeviceRevocationList) : Except String Address := do
  let ub ← d.unsignedBytes
  return digestToAddress (hashWithPersonal DomainTag.ixNsAuthMsg.personal
    (ByteArray.mk ([0xD1] ++ ub).toArray))

def encodeCanonical (d : DeviceRevocationList) (ver : IxVersion := IxVersion.current) :
    Except String ByteArray := do
  let ub ← d.unsignedBytes
  let sigBs ← d.ownerSig.encodeBytes
  return ByteArray.mk (encTagHeader .deviceRevocationList ver ++ ub ++ sigBs).toArray

def decodeCanonical (bytes : ByteArray) : Except String DeviceRevocationList := do
  let body ← stripTagHeader .deviceRevocationList bytes
  finishDecode "deviceRevocationList" (do
    let (ownerAid, r1) ← decAddr64 body
    let (revocationEpoch, r2) ← decU64LE r1
    let (revokedDevices, r3) ← decList decEntry r2
    let (ownerSig, r4) ← PqSignature.decodeBytes r3
    return ({ ownerAid, revocationEpoch, revokedDevices, ownerSig }, r4))

/-- Look up the **earliest** (minimum) `revokedAtEpoch` across ALL matching entries for
    `deviceKeyAddr` in this DRL (`P1-5`: never stops at the first entry!). -/
def revokedAt? (d : DeviceRevocationList) (deviceKeyAddr : Address) : Option UInt64 :=
  d.revokedDevices.foldl (fun best e =>
    if e.deviceKeyAddr == deviceKeyAddr then
      match best with
      | none => some e.revokedAtEpoch
      | some prev => some (min prev e.revokedAtEpoch)
    else best) none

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

def encodeBytes : FinalityProof → Except String (List UInt8)
  | .localSelfSigned sig => sig.encodeBytes.map (0 :: ·)
  | .singleNotary notaryAid sig => do
    let nBs ← encAddr64 notaryAid
    let sBs ← sig.encodeBytes
    return 1 :: (nBs ++ sBs)
  | .witnessQuorum quorumId bitmap sigs => do
    let qBs ← encAddr64 quorumId
    let ssBs ← encList encBytes sigs
    return 2 :: (qBs ++ encU64LE bitmap ++ ssBs)
  | .valusCrossTrust valusSetId rootProofAddr fqHead fqTail fqAcc => do
    let vBs ← encAddr64 valusSetId
    let rBs ← encAddr64 rootProofAddr
    let aBs ← encAddr64 fqAcc
    return 3 :: (vBs ++ rBs ++ encU64LE fqHead ++ encU64LE fqTail ++ aBs)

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
def unsignedBytes (cp : EpochCheckpointV1) : Except String (List UInt8) := do
  let zBs ← encAddr64 cp.zoneAid
  let prevBs ← encOpt encAddr64 cp.prevCheckpoint
  let genBs ← encAddr64 cp.genesisStateRoot
  let stBs ← encAddr64 cp.stateRoot
  let envBs ← encOpt encAddr64 cp.envRoot
  let mRootBs ← encOpt encAddr64 cp.marginRoot
  let mileBs ← encOpt encAddr64 cp.milestoneProofAddr
  let vkBs ← encOpt encAddr64 cp.starkVkDigest
  let mpBs ← encOpt encBytes cp.marginProof513
  return encU16LE cp.version ++ encU64LE cp.chainId ++ zBs ++ encU64LE cp.epochSeq ++
    prevBs ++ genBs ++ stBs ++ envBs ++ mRootBs ++ mileBs ++ vkBs ++ mpBs

/-- Domain-separated `64 B` signing digest matching `crates/ixde-git/src/ns.rs::signing_digest`. -/
def signingDigest (cp : EpochCheckpointV1) : Except String Address := do
  let ub ← cp.unsignedBytes
  return digestToAddress (hashWithPersonal DomainTag.ixNsUpdateMsg.personal
    (ByteArray.mk ub.toArray))

/-- Canonical binary `EA 07` wire bytes (ZERO JSON), bit-exact with `crates/ixde-git/src/ns.rs`. -/
def encodeCanonical (cp : EpochCheckpointV1)
    (ver : IxVersion := IxVersion.current) : Except String ByteArray := do
  if let some mp := cp.marginProof513 then
    if mp.size > MARGIN_MAX_WIRE_BYTES then
      throw s!"epochCheckpointV1: marginProof513 size {mp.size} exceeds {MARGIN_MAX_WIRE_BYTES} B"
  let ub ← cp.unsignedBytes
  let finBs ← cp.finality.encodeBytes
  return ByteArray.mk (encTagHeader .epochBundle ver ++ ub ++ finBs).toArray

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

/-! ## 5. Phase-2 Programmable `TransitionCtx`, `ZoneTransitionFn`, & `ZoneTransitionEvidence` -/

/-- Extract the authoritative forced-queue root from a parent `EA 07` checkpoint:
    - Under `.valusCrossTrust _ _ _ _ forcedAcc`, unconditionally returns `some forcedAcc`.
    - Under earlier finality stages (`0.7` / `0.8`), uses optional explicit `override?`. -/
def expectedForcedQueueRoot (parentCp : EpochCheckpointV1)
    (override? : Option Address := none) : Option Address :=
  match parentCp.finality with
  | .valusCrossTrust _ _ _ _ forcedAcc => some forcedAcc
  | _ => override?

/-- Deterministic parent-certified context passed into pure-Lean `ZoneTransitionFn`s
    and threaded through blind `ixde-notary` / Valus sequencing (`docs/0.7-ixns-plan.md` §§1.2, 6.2). -/
structure TransitionCtx where
  parentZoneAid         : Address
  parentEpoch           : UInt64
  parentCheckpointAddr  : Address
  parentForcedQueueRoot : Option Address := none
  inheritedPredicate    : SubtreePredicate := .any
  zonePrefix            : IxNsName
  deriving BEq, DecidableEq, Repr, Inhabited

namespace TransitionCtx

/-- Construct the authoritative `TransitionCtx` directly from a verified parent `EA 07` checkpoint. -/
def fromParentCheckpoint (parentCp : EpochCheckpointV1)
    (inheritedPredicate : SubtreePredicate) (zonePrefix : IxNsName)
    (forcedQueueOverride? : Option Address := none) : Except String TransitionCtx := do
  let parentCpAddr ← parentCp.address
  return {
    parentZoneAid := parentCp.zoneAid
    parentEpoch := parentCp.epochSeq
    parentCheckpointAddr := parentCpAddr
    parentForcedQueueRoot := expectedForcedQueueRoot parentCp forcedQueueOverride?
    inheritedPredicate
    zonePrefix
  }

def encodeBytes (ctx : TransitionCtx) : Except String (List UInt8) := do
  let pzBs ← encAddr64 ctx.parentZoneAid
  let pcBs ← encAddr64 ctx.parentCheckpointAddr
  let fqBs ← encOpt encAddr64 ctx.parentForcedQueueRoot
  let predBs ← ctx.inheritedPredicate.encodeBytes
  let pfxBs ← ctx.zonePrefix.encodeBytes
  return pzBs ++ encU64LE ctx.parentEpoch ++ pcBs ++ fqBs ++ predBs ++ pfxBs

def decodeBytes (bs : List UInt8) : Option (TransitionCtx × List UInt8) := do
  let (parentZoneAid, r1) ← decAddr64 bs
  let (parentEpoch, r2) ← decU64LE r1
  let (parentCheckpointAddr, r3) ← decAddr64 r2
  let (parentForcedQueueRoot, r4) ← decOpt decAddr64 r3
  let (inheritedPredicate, r5) ← SubtreePredicate.decodeBytes r4
  let (zonePrefix, r6) ← NsName.decodeBytes r5
  return ({ parentZoneAid, parentEpoch, parentCheckpointAddr,
            parentForcedQueueRoot, inheritedPredicate, zonePrefix }, r6)

def encodeCanonical (ctx : TransitionCtx) : Except String ByteArray := do
  let body ← ctx.encodeBytes
  return ByteArray.mk (encTagHeader .ixnsDelegationProof ++ TRANSITION_CTX_MAGIC ++ body).toArray

def decodeCanonical (bytes : ByteArray) : Except String TransitionCtx := do
  let body ← stripTagHeader .ixnsDelegationProof bytes
  let some rest := stripMagicPrefix TRANSITION_CTX_MAGIC body
    | throw "transitionCtx: missing disjoint binary magic header"
  finishDecode "transitionCtx" (decodeBytes rest)

def address (ctx : TransitionCtx) : Except String Address := do
  let raw ← ctx.encodeCanonical
  return Address.b2m16Pure raw

end TransitionCtx

/-- Canonical signature of ANY programmable pure-Lean sub-namespace state-transition function
    (content-addressed in IxON by `fnAddr : Address`, kernel-checked total Lean 4). -/
abbrev ZoneTransitionFn :=
  TransitionCtx → (oldState : Address) → (newState : Address) → (witness : ByteArray) → Bool

/-- Verifiable proof envelope or `.in.*`-only local execution trace carried inside
    `ZoneTransitionEvidence` (ZERO JSON). -/
inductive TransitionProofEnvelope where
  | evalClaimStark      (proofBytes : ByteArray)
  | certiWhirF904       (envelopeBytes : ByteArray)
  | certiWhirF905       (envelopeBytes : ByteArray)
  | localExecutionTrace (witnessBytes : ByteArray) (fuelUsed : Nat)
  deriving Repr, Inhabited

namespace TransitionProofEnvelope

def beq : TransitionProofEnvelope → TransitionProofEnvelope → Bool
  | .evalClaimStark a, .evalClaimStark b => a.data == b.data
  | .certiWhirF904 a, .certiWhirF904 b => a.data == b.data
  | .certiWhirF905 a, .certiWhirF905 b => a.data == b.data
  | .localExecutionTrace w1 f1, .localExecutionTrace w2 f2 => w1.data == w2.data && f1 == f2
  | _, _ => false

instance : BEq TransitionProofEnvelope := ⟨TransitionProofEnvelope.beq⟩

/-- True iff the envelope variant matches the required `TransitionProofMode`. -/
def matchesMode : TransitionProofMode → TransitionProofEnvelope → Bool
  | .evalClaimStark _,   .evalClaimStark _        => true
  | .certiWhirF904 _,    .certiWhirF904 _         => true
  | .certiWhirF905 _,    .certiWhirF905 _         => true
  | .localFuelBounded _, .localExecutionTrace _ _ => true
  | _, _ => false

def encodeBytes : TransitionProofEnvelope → Except String (List UInt8)
  | .evalClaimStark bs => (encBytes bs).map (0 :: ·)
  | .certiWhirF904 bs  => (encBytes bs).map (1 :: ·)
  | .certiWhirF905 bs  => (encBytes bs).map (2 :: ·)
  | .localExecutionTrace w fuelUsed => do
    if fuelUsed ≥ UInt64.size then
      throw s!"transitionProofEnvelope: fuelUsed {fuelUsed} exceeds UInt64 max"
    let wBs ← encBytes w
    return 3 :: (wBs ++ encU64LE (UInt64.ofNat fuelUsed))

def decodeBytes : List UInt8 → Option (TransitionProofEnvelope × List UInt8)
  | 0 :: r => (decBytes r).map fun (bs, rest) => (.evalClaimStark bs, rest)
  | 1 :: r => (decBytes r).map fun (bs, rest) => (.certiWhirF904 bs, rest)
  | 2 :: r => (decBytes r).map fun (bs, rest) => (.certiWhirF905 bs, rest)
  | 3 :: r => do
    let (w, r1) ← decBytes r
    let (fu, r2) ← decU64LE r1
    return (.localExecutionTrace w fu.toNat, r2)
  | _ => none

end TransitionProofEnvelope

/-- Canonical `64 B` `B2M16`-width statement digest binding
    `(fnAddr, ctx, oldState, newState, witnessHash, result := true)` under frozen
    `DomainTag.ixNsDelegMsg` with disjoint sub-tag `0xC4` (strictly disjoint from `0xC1`
    clawback notice and `0xC2` clawback exec). Succinct `EvalClaim` / `CertiWHIR` (`F9 04`/`F9 05`)
    proofs commit directly to this exact 64-byte digest as their `claimDigest64`! -/
def transitionStatementDigest
    (fnAddr : Address) (ctx : TransitionCtx)
    (oldState newState witnessHash : Address) : Except String Address := do
  let fnBs ← encAddr64 fnAddr
  let ctxBs ← ctx.encodeBytes
  let oldBs ← encAddr64 oldState
  let newBs ← encAddr64 newState
  let witBs ← encAddr64 witnessHash
  let payload : List UInt8 := [0xC4] ++ fnBs ++ ctxBs ++ oldBs ++ newBs ++ witBs ++ [1]
  return digestToAddress (hashWithPersonal DomainTag.ixNsDelegMsg.personal (ByteArray.mk payload.toArray))

/-- Verifiable programmable zone transition evidence binding `fnAddr`, parent-certified `ctx`,
    `oldState → newState`, `witnessHash`, and its proof envelope / `.in.*`-only local execution trace. -/
structure ZoneTransitionEvidence where
  fnAddr        : Address
  ctx           : TransitionCtx
  oldState      : Address
  newState      : Address
  witnessHash   : Address
  proofEnvelope : TransitionProofEnvelope
  deriving Repr, Inhabited

namespace ZoneTransitionEvidence

def beq (a b : ZoneTransitionEvidence) : Bool :=
  a.fnAddr == b.fnAddr &&
  a.ctx == b.ctx &&
  a.oldState == b.oldState &&
  a.newState == b.newState &&
  a.witnessHash == b.witnessHash &&
  a.proofEnvelope == b.proofEnvelope

instance : BEq ZoneTransitionEvidence := ⟨ZoneTransitionEvidence.beq⟩

/-- Canonical `64 B` statement digest proving `fnAddr ctx oldState newState witness = true`. -/
def statementDigest (ev : ZoneTransitionEvidence) : Except String Address :=
  transitionStatementDigest ev.fnAddr ev.ctx ev.oldState ev.newState ev.witnessHash

def encodeBytes (ev : ZoneTransitionEvidence) : Except String (List UInt8) := do
  let fnBs ← encAddr64 ev.fnAddr
  let ctxBs ← ev.ctx.encodeBytes
  let oldBs ← encAddr64 ev.oldState
  let newBs ← encAddr64 ev.newState
  let witBs ← encAddr64 ev.witnessHash
  let envBs ← ev.proofEnvelope.encodeBytes
  return fnBs ++ ctxBs ++ oldBs ++ newBs ++ witBs ++ envBs

def decodeBytes (bs : List UInt8) : Option (ZoneTransitionEvidence × List UInt8) := do
  let (fnAddr, r1) ← decAddr64 bs
  let (ctx, r2) ← TransitionCtx.decodeBytes r1
  let (oldState, r3) ← decAddr64 r2
  let (newState, r4) ← decAddr64 r3
  let (witnessHash, r5) ← decAddr64 r4
  let (proofEnvelope, r6) ← TransitionProofEnvelope.decodeBytes r5
  return ({ fnAddr, ctx, oldState, newState, witnessHash, proofEnvelope }, r6)

def encodeCanonical (ev : ZoneTransitionEvidence) : Except String ByteArray := do
  let body ← ev.encodeBytes
  return ByteArray.mk (encTagHeader .ixnsDelegationProof ++ TRANSITION_EVIDENCE_MAGIC ++ body).toArray

def decodeCanonical (bytes : ByteArray) : Except String ZoneTransitionEvidence := do
  let body ← stripTagHeader .ixnsDelegationProof bytes
  let some rest := stripMagicPrefix TRANSITION_EVIDENCE_MAGIC body
    | throw "zoneTransitionEvidence: missing disjoint binary magic header"
  finishDecode "zoneTransitionEvidence" (decodeBytes rest)

def address (ev : ZoneTransitionEvidence) : Except String Address := do
  let raw ← ev.encodeCanonical
  return Address.b2m16Pure raw

end ZoneTransitionEvidence

end IxDE.IxNS
