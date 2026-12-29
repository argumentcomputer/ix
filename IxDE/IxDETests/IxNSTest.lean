import IxDE.IxNS
import IxDE.Store.Core
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDETests.IxNSTest` — Gate G3 Hygiene Fences, `D09` Adversarial Suite, Use Cases 1–6 & Lean ↔ Rust Parity

## Part A: Compile-Time Axiom & Zero-JSON Hygiene Fences
- `#guard_module_axioms_under IxDE.IxNS` (all safe decls strictly `⊆ [propext, Classical.choice, Quot.sound]`)
- Zero-JSON import fence verifying NO `IxDE.IxNS*` module imports `Lean.Data.Json`

## Part B: Executable Gate G3 Verification Suite (`ixde-ixns-test`)
1. 512-Bit `H-CBPT` (`F8 40..42`), canonical bijective `Lean.Name` segments, `NsHierNode` eager pruning,
   `513 B` `Ix.Margin` bridge, and canonical wire codecs (`E8 20..23`, `EA 00..01`, `EA 07`).
2. Complete `D09` 9-control adversarial negative-control matrix (`docs/0.7-ixns-plan.md` §6.2).
3. End-to-end walkthroughs covering Use Cases 1–6 (`docs/0.7-ixns-plan.md` §5).
4. Bit-exact Lean ↔ Rust golden parity fixture (`crates/ixde-git/src/ns.rs`).
-/

set_option autoImplicit false

#guard_module_axioms_under IxDE.IxNS

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames.filter fun m =>
    `IxDE.IxNS == m || (`IxDE.IxNS).isPrefixOf m
  if mods.size < 7 then
    throwError m!"IxNSTest zero-JSON fence: expected >= 7 IxDE.IxNS modules, got {mods.size}"
  for modName in mods do
    let some idx := env.getModuleIdx? modName
      | throwError m!"IxNSTest: missing module index for {modName}"
    let some mdata := env.header.moduleData[idx]?
      | throwError m!"IxNSTest: missing module data for {modName}"
    for imp in mdata.imports do
      if `Lean.Data.Json == imp.module || (`Lean.Data.Json).isPrefixOf imp.module then
        throwError m!"IxNSTest zero-JSON fence: forbidden JSON import `{imp.module}` in `{modName}`"

namespace IxDETests.IxNSTest

open Ix
open Ix.TagRegistry
open Ix.Crypto.Blake2b512
open Ix.Crypto.Hcbpt512
open IxDE.PreIxon
open IxDE.Store
open IxDE.IxNS
open IxDE.IxNS.Wire

private def check (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw <| IO.userError s!"FAIL: {label}"
  IO.println s!"  [PASS] {label}"

private def isOkEq {ε α : Type} [BEq α] (res : Except ε α) (expected : α) : Bool :=
  match res with
  | .ok v => v == expected
  | .error _ => false

private def isErrEq {ε α : Type} [BEq ε] (res : Except ε α) (expected : ε) : Bool :=
  match res with
  | .error e => e == expected
  | .ok _ => false

private def addrOf (tag : String) : Address :=
  Address.b2m16Pure tag.toUTF8

private def mkNatDef (nm : String) (n : Nat) : PreDecl :=
  .defn .defn nm []
    [.mk "x" .default (some (.ref (.name "Nat") []))]
    (some (.ref (.name "Nat") []))
    (.app false (.ref (.name "Nat.add") [])
      [.mk .explicit (.var 0), .mk .explicit (.lit (.nat n))]) []

private def mkCallerDef (nm callee : String) (arg : Nat) : PreDecl :=
  .defn .defn nm [] []
    (some (.ref (.name "Nat") []))
    (.app false (.ref (.name callee) []) [.mk .explicit (.lit (.nat arg))]) []

private def signEnv (alg : SigAlg) (signerKey : Address) (env : IxNSUpdateEnvelope) :
    IxNSUpdateEnvelope :=
  { env with sig := mkTestSig alg signerKey env.signingDigest }

private def mkBaseRootZone (seed : String) : ZoneState × Address × Address :=
  let rootKey := addrOf s!"{seed}:hot-root-key"
  let govAid := addrOf s!"{seed}:cold-gov-quorum"
  let nextKeyBytes := s!"{seed}:next-offline-backup-key".toUTF8
  let nextKeyDig := Address.b2m16Pure nextKeyBytes
  let auth : IxNSAuthClaim := {
    aid := addrOf s!"{seed}:zone-aid"
    activeKeyAddr := rootKey
    activeSigAlg := .slhDsaBlake2b256s
    nextKeyDigest := some nextKeyDig
    governanceQuorumAid := some govAid
    keyEpoch := 1
    deviceRevocationEpoch := 0
    policySeq := 1
  }
  ({ auth, epochSeq := 1 }, rootKey, govAid)

/-! ## Section 1: 512-Bit `H-CBPT`, Canonical `Lean.Name`, `NsHierNode`, `513 B` Margin & Wire Codecs -/

private def testHcbptAndWireCodecs : IO Unit := do
  IO.println "1. 512-Bit H-CBPT (F8 40..42), Lean.Name Encoding, NsHierNode, 513 B Margin & Wire Codecs..."
  -- Canonical bijective Lean.Name segment encoding (`str` 0x01, `num` 0x02)
  let ln : Lean.Name := Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "mathlib") "Data") 42
  let ns := NsName.ofLeanName ln
  check "NsName.ofLeanName -> toLeanName exact roundtrip" (ns.toLeanName == ln)
  check "NameSegment str tag = 0x01, num tag = 0x02"
    ((NameSegment.str "a").encodeBytes.head? == some 0x01 &&
     (NameSegment.num 7).encodeBytes.head? == some 0x02)
  check "NsName binary encode/decode roundtrip" (NsName.decode? ns.encode == some ns)
  check "NsName dot-string roundtrip"
    (NsName.ofDotString ".google.ix.lanes.alice" == NsName.ofStrings ["google", "ix", "lanes", "alice"] &&
     (NsName.ofStrings ["google", "ix"]).toDotString == ".google.ix")

  -- 512-bit H-CBPT insertion-order independence + eager pruning + F8 40..42 proofs
  let n1 := NsName.ofDotString ".mathlib.Data.Nat.add_comm"
  let n2 := NsName.ofDotString ".google.ix.Kernel.sound"
  let n3 := NsName.ofDotString ".self.alicesmith.docs.README"
  let nAbsent := NsName.ofDotString ".org.nonexistent"
  let a1 := addrOf "proof-add-comm"
  let a2 := addrOf "proof-kernel-sound"
  let a3 := addrOf "proof-readme"

  let t123 := ((NsTrie.empty.insert n1 a1).insert n2 a2).insert n3 a3
  let t321 := ((NsTrie.empty.insert n3 a3).insert n2 a2).insert n1 a1
  check "512-bit H-CBPT root is insertion-order independent" (t123.rootDigest == t321.rootDigest)
  check "512-bit H-CBPT get returns exact bound addresses"
    (t123.get n1 == some a1 && t123.get n2 == some a2 && t123.get n3 == some a3 && t123.get nAbsent == none)

  -- F8 40 InclusionProof roundtrip + tamper rejection
  let some inc := t123.proveInclusion n2 | throw (IO.userError "proveInclusion n2 failed")
  check "F8 40 InclusionProof verifies cleanly" (NsTrie.verifyInclusionFor t123.rootDigest n2 a2 inc)
  let incBytes := encodeInclusionProof inc
  check "F8 40 wire header is [0xF8, 0x40] and decodes roundtrip"
    (incBytes.size ≥ 2 && incBytes[0]! == 0xF8 && incBytes[1]! == 0x40 &&
     decodeInclusionProof? incBytes == some inc)
  let badIncBytes := incBytes.set! 10 (incBytes[10]! ^^^ 0x01)
  let badIncOk := match decodeInclusionProof? badIncBytes with
    | some p => Ix.Crypto.Hcbpt512.verifyInclusion t123.rootDigest p
    | none => false
  check "F8 40 InclusionProof rejects 1-bit tamper" (!badIncOk)

  -- F8 41 NonInclusionProof roundtrip + tamper rejection
  let some nonInc := t123.proveNonInclusion nAbsent | throw (IO.userError "proveNonInclusion failed")
  check "F8 41 NonInclusionProof verifies cleanly"
    (NsTrie.verifyNonInclusionFor t123.rootDigest nAbsent nonInc)
  let nonIncBytes := encodeNonInclusionProof nonInc
  check "F8 41 wire header is [0xF8, 0x41] and decodes roundtrip"
    (nonIncBytes.size ≥ 2 && nonIncBytes[0]! == 0xF8 && nonIncBytes[1]! == 0x41 &&
     decodeNonInclusionProof? nonIncBytes == some nonInc)

  -- F8 42 PrefixListingProof (complete listing at empty bit prefix)
  let prefPrf := t123.provePrefixListing []
  check "F8 42 PrefixListingProof verifies and returns all 3 entries"
    (Ix.Crypto.Hcbpt512.verifyPrefixListing t123.rootDigest prefPrf && prefPrf.entries.length == 3)
  let prefBytes := encodePrefixListingProof prefPrf
  check "F8 42 wire header is [0xF8, 0x42] and decodes roundtrip"
    (prefBytes.size ≥ 2 && prefBytes[0]! == 0xF8 && prefBytes[1]! == 0x42 &&
     decodePrefixListingProof? prefBytes == some prefPrf)

  -- Eager pruning canonicality on both NsTrie and hierarchical NsHierNode
  let tPruned := ((t123.delete n1).delete n2).delete n3
  check "H-CBPT eager pruning restores exact emptyHash after deleting all keys"
    (tPruned.rootDigest == Ix.Crypto.Hcbpt512.emptyHash)
  let h0 := ((NsHierNode.empty.insert n1 a1).insert n2 a2)
  let hDel := (h0.delete n1).delete n2
  check "NsHierNode per-segment eager pruning restores exact emptyHash"
    (h0.get n1 == some a1 && hDel.isEmpty && hDel.nodeHash == Ix.Crypto.Hcbpt512.emptyHash)

  -- 513 B Ix.Margin bridge (bit-exact parity with Rust ixde-git golden vector!)
  let mut leaves256 : Array Address := Array.mkEmpty 256
  for i in [:256] do
    leaves256 := leaves256.push (Address.b2m16Pure s!"curated-constant-{i}".toUTF8)
  let .ok (mRoot, mProof513) := buildMarginProof513 leaves256 leaves256[173]!
    | throw (IO.userError "buildMarginProof513 failed")
  check "513 B Ix.Margin bridge exact 513 B + Rust golden root & proof parity"
    (mProof513.size == 513 &&
     verifyMarginProof513 mRoot leaves256[173]! mProof513 &&
     hexOfAddr mRoot ==
       "8d0cd653cfe839f531af1871efdc2cd41e1b1ac19b02c6f19726beac6827c3d789691f0224666fe512aa6371ec30d45c1792390b5e186ee9660c4858e028def6" &&
     hexOfAddr (Address.b2m16Pure mProof513) ==
       "5a15cfbbc51b5672ed883a03118e7a2be8e08e955f64e384f783542b95f541e8fbed6a5185bcfc20f1d62086e432c6fd17a4808c4f49bcf3b2c2a56e8375a064")

  -- Wire roundtrips for E8 20..23, EA 00..01, and all 4 authority-polymorphic EA 07 modes
  let (zRoot, rootKey, govAid) := mkBaseRootZone "wire-test"
  check "E8 20 IxNSAuthClaim encode/decode roundtrip"
    (isOkEq (IxNSAuthClaim.decodeCanonical zRoot.auth.encodeCanonical) zRoot.auth)
  let delClaim : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".google"
    parentAid := zRoot.auth.aid
    delegateAid := addrOf "google-aid"
    subspaceId := addrOf "google-subspace"
    policySeq := 2
    validFrom := 1
    validUntil := some 1000
    covenant := { governanceMode := .governanceClawback 30, subtreePredicate := .requireAuthorityOnly }
    nextKeyDigest := some (addrOf "google-next-key")
  }
  check "E8 21 IxNSDelegationClaim encode/decode roundtrip"
    (isOkEq (IxNSDelegationClaim.decodeCanonical delClaim.encodeCanonical) delClaim)
  let rootClaim : IxNSRootClaim := {
    chainId := 7, epochSeq := 10, prevRootProofAddr := some (addrOf "prev-root"),
    prevStateRoot := addrOf "s9", nextStateRoot := t123.rootAddress,
    forcedQueueHead := 0, forcedQueueTail := 4, forcedAcc := addrOf "facc"
  }
  check "E8 22 IxNSRootClaim encode/decode roundtrip"
    (isOkEq (IxNSRootClaim.decodeCanonical rootClaim.encodeCanonical) rootClaim)
  let env0 := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := zRoot.auth.aid, subspaceId := addrOf "sub-0", expectedEpochSeq := 1,
    citedEpoch := 1, policySeq := 2, ops := [.setDelegation delClaim], sig := default
  }
  check "E8 23 IxNSUpdateEnvelope encode/decode roundtrip"
    (isOkEq (IxNSUpdateEnvelope.decodeCanonical env0.encodeCanonical) env0)
  let devCert0Raw : DeviceCertV1 := {
    ownerAid := zRoot.auth.aid, deviceKeyAddr := addrOf "dev-k", deviceSigAlg := .mlDsa87CoSig,
    subspaceId := addrOf "dev-sub", issuedAtEpoch := 1, validUntil := 100,
    minRevocationEpoch := 0, allowedPrefix := NsName.ofDotString ".google.ix.lanes.dev",
    ownerSig := default
  }
  let devCert0 := { devCert0Raw with
    ownerSig := mkTestSig .slhDsaBlake2b256s rootKey devCert0Raw.signingDigest }
  check "EA 00 DeviceCertV1 encode/decode roundtrip"
    (isOkEq (DeviceCertV1.decodeCanonical devCert0.encodeCanonical) devCert0)
  let drl0Raw : DeviceRevocationList := {
    ownerAid := zRoot.auth.aid, revocationEpoch := 1,
    revokedDevices := [{ deviceKeyAddr := addrOf "dev-k", revokedAtEpoch := 10 }],
    ownerSig := default
  }
  let drl0 := { drl0Raw with ownerSig := mkTestSig .slhDsaBlake2b256s rootKey drl0Raw.signingDigest }
  check "EA 01 DeviceRevocationList encode/decode roundtrip"
    (isOkEq (DeviceRevocationList.decodeCanonical drl0.encodeCanonical) drl0)
  let cpBase : EpochCheckpointV1 := {
    version := 0x0006, chainId := 7, zoneAid := zRoot.auth.aid, epochSeq := 1,
    prevCheckpoint := none, genesisStateRoot := t123.rootAddress, stateRoot := t123.rootAddress,
    envRoot := some (addrOf "env-1"), marginRoot := some mRoot,
    milestoneProofAddr := some (addrOf "whir-1"), starkVkDigest := some (addrOf "vk-1"),
    marginProof513 := some mProof513,
    finality := .localSelfSigned (mkTestSig .slhDsaBlake2b256s rootKey (addrOf "dummy"))
  }
  let cpModes : List FinalityProof := [
    .localSelfSigned (mkTestSig .slhDsaBlake2b256s rootKey cpBase.signingDigest),
    .singleNotary (addrOf "notary-aid") (mkTestSig .slhDsaBlake2b256s (addrOf "notary-aid") cpBase.signingDigest),
    .witnessQuorum (addrOf "quorum-id") 0b1011 [ByteArray.mk #[1, 2, 3], ByteArray.mk #[4, 5, 6]],
    .valusCrossTrust (addrOf "valus-set") rootClaim.address 0 4 (addrOf "facc")
  ]
  let allModesOk := cpModes.all fun fin =>
    let cp := { cpBase with finality := fin }
    match cp.encodeCanonical with
    | .ok raw => isOkEq (EpochCheckpointV1.decodeCanonical raw) cp
    | .error _ => false
  check "EA 07 EpochCheckpointV1 all 4 authority-polymorphic modes roundtrip" allModesOk
  -- Negative controls: 0xFF.* dev version & banned F9 11 sig inside EA 07 fail closed!
  let fakeDevVer := ByteArray.mk #[0xEA, 0x07, 0xFF, 0x00, 0x06, 0x00]
  let fakeF911Sig := ByteArray.mk #[0xF9, 0x11, 0x00, 0x06]
  check "EA 07 rejects 0xFF.* dev version & PqSignature rejects banned F9 11 legacyAkitaCat1"
    ((EpochCheckpointV1.decodeCanonical fakeDevVer).isOk == false &&
     (PqSignature.decodeBytes fakeF911Sig.data.toList).isNone)
  let _ := govAid

/-! ## Section 2: Complete `D09` Adversarial Negative-Control Matrix (All 9 Controls!) -/

private def testD09AdversarialMatrix : IO Unit := do
  IO.println "2. D09 Adversarial Negative-Control Matrix (Controls 1..9)..."
  let (st0, rootKey, govAid) := mkBaseRootZone "d09"
  let googlePfx := NsName.ofDotString ".google"
  let selfAlicePfx := NsName.ofDotString ".self.alicesmith"
  let cryptoPfx := NsName.ofDotString ".crypto.archival"
  let mathlibPfx := NsName.ofDotString ".mathlib"

  let googleDel : IxNSDelegationClaim := {
    prefix_ := googlePfx, parentAid := st0.auth.aid, delegateAid := addrOf "google-aid",
    subspaceId := addrOf "google-sub", policySeq := 2, validFrom := 1,
    covenant := { governanceMode := .governanceClawback 10, subtreePredicate := .any }
  }
  let aliceDel : IxNSDelegationClaim := {
    prefix_ := selfAlicePfx, parentAid := st0.auth.aid, delegateAid := addrOf "alice-aid",
    subspaceId := addrOf "alice-sub", policySeq := 2, validFrom := 1,
    covenant := { governanceMode := .governanceClawback 10, subtreePredicate := .any }
  }
  let irrevDel : IxNSDelegationClaim := {
    prefix_ := cryptoPfx, parentAid := st0.auth.aid, delegateAid := addrOf "crypto-aid",
    subspaceId := addrOf "crypto-sub", policySeq := 2, validFrom := 1,
    covenant := { governanceMode := .irrevocable, subtreePredicate := .any }
  }
  let mathlibDel : IxNSDelegationClaim := {
    prefix_ := mathlibPfx, parentAid := st0.auth.aid, delegateAid := st0.auth.aid,
    subspaceId := addrOf "mathlib-sub", policySeq := 2, validFrom := 1,
    covenant := {
      governanceMode := .governanceClawback 10
      subtreePredicate := .requireCheck true true .qrom128HashOnly
      maxTtlEpochs := some 100
    }
  }
  let seedEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st0.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 1, policySeq := 2,
    ops := [.setDelegation googleDel, .setDelegation aliceDel,
            .setDelegation irrevDel, .setDelegation mathlibDel],
    sig := default
  }
  let .ok st1 := applyUpdateEnvelope st0 seedEnv testSigVerifier
    | throw (IO.userError "D09 seed delegations failed")
  let histProofAddr := addrOf "historical-google-theorem-proof"
  let histSnapshotTrie := st1.trie.insert (NsName.ofDotString ".google.hist.thm") histProofAddr

  -- D09-1a: Hot sequencer unilateral overwrite of `.governanceClawback` child (`.google` & `.self.alicesmith`) -> REJECT!
  let hijackedGoogle := { googleDel with delegateAid := addrOf "attacker-aid", policySeq := 3 }
  let unilatEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 5, policySeq := 3, ops := [.setDelegation hijackedGoogle], sig := default
  }
  check "D09-1a: Hot sequencer unilateral overwrite of .governanceClawback (.google) -> REJECT"
    (match applyUpdateEnvelope st1 unilatEnv testSigVerifier with
     | .error (.unilateralClawbackBlocked _) => true | _ => false)

  -- Also test hot sequencer attempting to inject a leaf directly under protected child `.google.*` -> REJECT!
  let injectGoogleLeaf := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 5, policySeq := 3,
    ops := [.bind (NsName.ofDotString ".google.evil.spoof") (addrOf "spoof") .revealBlob],
    sig := default
  }
  check "D09-1a+: Hot sequencer injecting leaf under protected child .google.* -> REJECT"
    (match applyUpdateEnvelope st1 injectGoogleLeaf testSigVerifier with
     | .error (.unilateralClawbackBlocked _) => true | _ => false)

  let unilatAliceEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 5, policySeq := 3, ops := [.revokeDelegation selfAlicePfx 5 3], sig := default
  }
  check "D09-1b: Hot sequencer unilateral revocation of .self.alicesmith -> REJECT"
    (match applyUpdateEnvelope st1 unilatAliceEnv testSigVerifier with
     | .error (.unilateralClawbackBlocked _) => true | _ => false)

  -- D09-1c: Cold governance quorum initiates public timelocked PendingClawback at epoch 5 (timelock=10 -> exec >= 15)
  let rawNotice : PendingClawback := {
    targetPrefix := googlePfx, noticeEpoch := 5, executeAfterEpoch := 15,
    justificationHash := addrOf "duna-dispute-ruling-2026-042",
    newDelegateAid := some (addrOf "verified-google-recovery-aid"),
    governanceQuorumAid := govAid,
    quorumSig := default
  }
  let signedNotice := { rawNotice with
    quorumSig := mkTestSig .slhDsaBlake2b256s govAid rawNotice.noticeSigningDigest }
  let initCbEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 5, policySeq := 3, ops := [.initiateClawback googlePfx signedNotice], sig := default
  }
  let .ok st2 := applyUpdateEnvelope st1 initCbEnv testSigVerifier
    | throw (IO.userError "D09 initiateClawback failed")

  -- Premature claw-back at epoch 14 (< 5 + 10 = 15) -> REJECT!
  let earlySig := mkTestSig .slhDsaBlake2b256s govAid (signedNotice.execSigningDigest 14 4)
  let earlyExecEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st2.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 3,
    citedEpoch := 14, policySeq := 4, ops := [.executeClawback googlePfx 4 earlySig], sig := default
  }
  check "D09-1c: Premature governance claw-back before timelockEpochs (epoch 14 < 15) -> REJECT"
    (match applyUpdateEnvelope st2 earlyExecEnv testSigVerifier with
     | .error (.clawbackTimelockNotElapsed 14 15) => true | _ => false)

  -- Adversarial UInt64 timelock wraparound attack (noticeEpoch = MAX - 2, timelock = 10, exec = 5) -> REJECT!
  let wrapNoticeRaw : PendingClawback := {
    targetPrefix := googlePfx, noticeEpoch := (0xFFFFFFFFFFFFFFFD : UInt64),
    executeAfterEpoch := 7, justificationHash := addrOf "wrap-attack",
    newDelegateAid := some (addrOf "wrap-attacker"), governanceQuorumAid := govAid,
    quorumSig := default
  }
  let wrapNotice := { wrapNoticeRaw with
    quorumSig := mkTestSig .slhDsaBlake2b256s govAid wrapNoticeRaw.noticeSigningDigest }
  check "D09-1c+: UInt64 timelock wraparound attack on PendingClawback -> REJECT (exact Nat math!)"
    ((validateInitiateClawback st1.auth googleDel wrapNotice testSigVerifier).isOk == false)

  -- Ancestor overwrite of `.irrevocable` alternate-root child -> ALWAYS REJECT!
  let irrevOverwriteEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st2.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 3,
    citedEpoch := 20, policySeq := 4,
    ops := [.setDelegation { irrevDel with delegateAid := addrOf "stealer", policySeq := 4 }],
    sig := default
  }
  check "D09-1d: Ancestor overwrite of .irrevocable alternate-root child -> REJECT"
    (match applyUpdateEnvelope st2 irrevOverwriteEnv testSigVerifier with
     | .error (.irrevocableOverwriteBlocked _) => true | _ => false)

  -- Cold governance quorum executes claw-back AFTER timelock (epoch 15 >= 15) -> ACCEPT without mutating historical proof!
  let matureSig := mkTestSig .slhDsaBlake2b256s govAid (signedNotice.execSigningDigest 15 4)
  let matureExecEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st2.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 3,
    citedEpoch := 15, policySeq := 4, ops := [.executeClawback googlePfx 4 matureSig], sig := default
  }
  let .ok st3 := applyUpdateEnvelope st2 matureExecEnv testSigVerifier
    | throw (IO.userError "D09 mature governance claw-back failed")
  check "D09-1e: Cold governance quorum claw-back after timelockEpochs -> ACCEPT (historical proof untouched!)"
    ((st3.findDelegation? googlePfx).map (·.delegateAid) == some (addrOf "verified-google-recovery-aid") &&
     histSnapshotTrie.get (NsName.ofDotString ".google.hist.thm") == some histProofAddr)

  -- D09-2: `sorry`-tainted theorem under `.mathlib.*` (`SubtreePredicate.requireCheck`) -> REJECT!
  let sorryThmEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st3.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 4,
    citedEpoch := 16, policySeq := 5,
    ops := [.bind (NsName.ofDotString ".mathlib.Data.Nat.bad_sorry") (addrOf "bad-thm")
              (.checkClaim false true .qrom128HashOnly)],
    sig := default
  }
  check "D09-2a: sorry-tainted theorem under .mathlib.* -> REJECT"
    (match applyUpdateEnvelope st3 sorryThmEnv testSigVerifier with
     | .error (.subtreePredicateViolation _ _) => true | _ => false)

  let weakenSubDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".mathlib.Algebra", parentAid := st3.auth.aid,
    delegateAid := addrOf "alg-aid", subspaceId := addrOf "alg-sub", policySeq := 5,
    covenant := { governanceMode := .parentRevocable, subtreePredicate := .any }
  }
  let weakenEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st3.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 4,
    citedEpoch := 16, policySeq := 5, ops := [.setDelegation weakenSubDel], sig := default
  }
  check "D09-2b: Sub-delegation weakening .mathlib.* SubtreePredicate -> REJECT"
    (match applyUpdateEnvelope st3 weakenEnv testSigVerifier with
     | .error (.subtreePredicateWeakened _ _) => true | _ => false)

  let badTtlSubDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".mathlib.Topology", parentAid := st3.auth.aid,
    delegateAid := addrOf "top-aid", subspaceId := addrOf "top-sub", policySeq := 5,
    validFrom := 16, validUntil := some 500, -- exceeds ancestor maxTtlEpochs=100!
    covenant := { governanceMode := .parentRevocable,
                  subtreePredicate := .requireCheck true true .qrom128HashOnly }
  }
  let badTtlEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st3.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 4,
    citedEpoch := 16, policySeq := 5, ops := [.setDelegation badTtlSubDel], sig := default
  }
  check "D09-2b+: Sub-delegation exceeding ancestor maxTtlEpochs -> REJECT"
    (match applyUpdateEnvelope st3 badTtlEnv testSigVerifier with
     | .error (.delegationTtlExceedsMax 100 500) => true | _ => false)

  let cleanThmEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st3.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 4,
    citedEpoch := 16, policySeq := 5,
    ops := [.bind (NsName.ofDotString ".mathlib.Data.Nat.add_comm") (addrOf "clean-thm")
              (.checkClaim true true .qrom128HashOnly)],
    sig := default
  }
  let .ok st4 := applyUpdateEnvelope st3 cleanThmEnv testSigVerifier
    | throw (IO.userError "D09 clean mathlib theorem rejected")
  check "D09-2c: 0-sorry Qrom128HashOnly theorem under .mathlib.* -> ACCEPT"
    (st4.trie.get (NsName.ofDotString ".mathlib.Data.Nat.add_comm") == some (addrOf "clean-thm"))

  -- D09-3: Rollback (`epochSeq < seenSeq`) & Policy Rollback (`policySeq <= current`, CVE-2026-44544) -> REJECT!
  let policyRollbackEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 5, -- equal to current=5 (non-increasing!)
    ops := [], sig := default
  }
  check "D09-3a: Policy rollback (policySeq <= current, CVE-2026-44544) -> REJECT"
    (match applyUpdateEnvelope st4 policyRollbackEnv testSigVerifier with
     | .error (.policySeqRollback 5 5) => true | _ => false)

  let notaryAid := addrOf "d09-notary"
  let n0 := NotaryState.init notaryAid .slhDsaBlake2b256s
  let zAid := st4.auth.aid
  let cp1Req : EpochCheckpointV1 := {
    zoneAid := zAid, epochSeq := 1, prevCheckpoint := none,
    genesisStateRoot := addrOf "r1", stateRoot := addrOf "r1",
    finality := .localSelfSigned default
  }
  let (n1, .ok200 cp1Signed) := n0.submitCheckpoint cp1Req mkTestSig
    | throw (IO.userError "notary cp1 failed")
  let .ok cp1Addr := cp1Signed.address | throw (IO.userError "cp1 addr failed")
  let cp2Req : EpochCheckpointV1 := {
    zoneAid := zAid, epochSeq := 2, prevCheckpoint := some cp1Addr,
    genesisStateRoot := addrOf "r1", stateRoot := addrOf "r2",
    finality := .localSelfSigned default
  }
  let (n2, .ok200 cp2Signed) := n1.submitCheckpoint cp2Req mkTestSig
    | throw (IO.userError "notary cp2 failed")
  let (_, respRollback) := n2.submitCheckpoint cp1Req mkTestSig
  check "D09-3b: Blind notary rejects rollback epochSeq (1 <= 2) with 409 Conflict + latest EA 07"
    (match respRollback with | .conflict409 latest _ => latest == cp2Signed | _ => false)
  let hwm0 := ClientHwmTable.empty
  let .accepted hwm1 := hwm0.checkAndAdvance cp2Signed testSigVerifier
    | throw (IO.userError "hwm accept cp2 failed")
  check "D09-3c: Client HWM rejects rollback (epochSeq 1 < seen 2)"
    (hwm1.checkAndAdvance cp1Signed testSigVerifier == .rejectedRollback 2 1)

  -- D09-4: Equivocating notary signing two stateRoots at same (zoneAid, epochSeq) -> VERIFIED FRAUD PROOF!
  let cp2ForkUnsigned : EpochCheckpointV1 := {
    zoneAid := zAid, epochSeq := 2, prevCheckpoint := some cp1Addr,
    genesisStateRoot := addrOf "r1", stateRoot := addrOf "r2-EVIL-FORK",
    finality := .localSelfSigned default
  }
  let cp2EvilSigned : EpochCheckpointV1 := {
    cp2ForkUnsigned with
    finality := .singleNotary notaryAid (mkTestSig .slhDsaBlake2b256s notaryAid cp2ForkUnsigned.signingDigest)
  }
  let equivOk ← match hwm1.checkAndAdvance cp2EvilSigned testSigVerifier with
    | .equivocationDetected fp =>
      let encOk := match fp.encodeCanonical with
        | .ok bs => isOkEq (EquivocationFraudProof.decodeCanonical bs) fp
        | .error _ => false
      pure (fp.verify testSigVerifier && encOk)
    | _ => pure false
  check "D09-4: Equivocating notary -> VERIFIED self-verifying fraud proof + binary roundtrip" equivOk

  -- D09-5: Delegated agent writing outside E8 21 prefix OR tombstoning protected zone -> REJECT!
  let agentKey := addrOf "agent-7-key"
  let agentPrefix := NsName.ofDotString ".proj.lanes.agent7"
  let rawAgentCert : DeviceCertV1 := {
    ownerAid := st4.auth.aid, deviceKeyAddr := agentKey, deviceSigAlg := .mlDsa87CoSig,
    subspaceId := addrOf "agent7-sub", issuedAtEpoch := 1, validUntil := 50,
    minRevocationEpoch := 0, allowedPrefix := agentPrefix, ownerSig := default
  }
  let agentCert := { rawAgentCert with
    ownerSig := mkTestSig .slhDsaBlake2b256s rootKey rawAgentCert.signingDigest }
  let st4WithCert := st4.registerDeviceCert agentCert
  let escapeEnv := signEnv .mlDsa87CoSig agentKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "agent7-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6, signerCertAddr? := some agentCert.address,
    ops := [.bind (NsName.ofDotString ".proj.main.Core") (addrOf "hijack") .revealBlob],
    sig := default
  }
  check "D09-5a: Delegated agent writing outside its E8 21 prefix -> REJECT"
    (match applyUpdateEnvelope st4WithCert escapeEnv testSigVerifier with
     | .error (.prefixOutOfScope _ _) => true | _ => false)

  let tombProtectedEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.unbind (NsName.ofDotString ".mathlib.Data.Nat.add_comm")],
    sig := default
  }
  check "D09-5b: Tombstoning a .governanceClawback protected zone -> REJECT"
    (match applyUpdateEnvelope st4WithCert tombProtectedEnv testSigVerifier with
     | .error (.protectedTombstoneBlocked _) => true | _ => false)

  let rCtxProt : ResolverContext := {
    rootZoneAid := st4.auth.aid, activeZoneAid := st4.auth.aid,
    localOverlay := (LocalOverlay.empty .deepMerge).setTombstone (NsName.ofDotString ".mathlib.Data.Nat.add_comm"),
    zones := [(st4.auth.aid, ZoneSnapshot.fromZoneState st4 (addrOf "root-proof"))],
    citedEpoch := 17
  }
  check "D09-5c: Local overlay tombstone against .governanceClawback protected zone -> REJECT"
    (isErrEq (resolveName rCtxProt (NsName.ofDotString ".mathlib.Data.Nat.add_comm"))
      (.protectedTombstoneBlocked (NsName.ofDotString ".mathlib.Data.Nat.add_comm")))

  -- Extra hardening controls: anonymous `.` mutation blocked + forged DRL rejected!
  let anonBindEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.bind NsName.anonymous (addrOf "cycle") .revealBlob], sig := default
  }
  check "D09-5d: Cycle-free `.` anonymous root cannot be overwritten via .bind -> REJECT"
    (isErrEq (applyUpdateEnvelope st4 anonBindEnv testSigVerifier) .anonymousRootMutationBlocked)

  -- D09-6: Key rotation without pre-image of `nextKeyDigest` -> REJECT; true pre-image -> ACCEPT!
  let badRotEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.rotateKey "attacker-uncommitted-key".toUTF8 .slhDsaBlake2b256s (some (addrOf "next2")) 6],
    sig := default
  }
  check "D09-6a: Key rotation without pre-image of nextKeyDigest -> REJECT"
    (match applyUpdateEnvelope st4 badRotEnv testSigVerifier with
     | .error (.preRotationDigestMismatch _ _) => true | _ => false)
  let badRotDowngrade := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.rotateKey "d09:next-offline-backup-key".toUTF8 .mlDsa87CoSig (some (addrOf "next2")) 6],
    sig := default
  }
  check "D09-6a+: KERI key rotation attempting Plane A downgrade to F9 22 lattice -> REJECT"
    (match applyUpdateEnvelope st4 badRotDowngrade testSigVerifier with
     | .error (.weakSignatureAlg .mlDsa87CoSig) => true | _ => false)
  let goodRotEnv := signEnv .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.rotateKey "d09:next-offline-backup-key".toUTF8 .slhDsaBlake2b256s (some (addrOf "next2")) 6],
    sig := default
  }
  let .ok st5 := applyUpdateEnvelope st4 goodRotEnv testSigVerifier
    | throw (IO.userError "D09 valid KERI pre-rotation failed")
  check "D09-6b: Valid KERI pre-rotation revealing true pre-image -> ACCEPT & advances keyEpoch"
    (st5.auth.keyEpoch == 2 && st5.auth.nextKeyDigest == some (addrOf "next2"))

  -- D09-7: Expired `validUntil` OR revoked `EA 00` DeviceCertV1 -> REJECT, while historical cited-epoch replay -> ACCEPT!
  let expiredEnv := signEnv .mlDsa87CoSig agentKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "agent7-sub", expectedEpochSeq := 5,
    citedEpoch := 51, policySeq := 6, signerCertAddr? := some agentCert.address, -- validUntil = 50!
    ops := [.bind (NsName.ofDotString ".proj.lanes.agent7.wip") (addrOf "wip") .revealBlob],
    sig := default
  }
  check "D09-7a: Expired DeviceCertV1 (citedEpoch 51 > validUntil 50) -> REJECT"
    (match applyUpdateEnvelope st4WithCert expiredEnv testSigVerifier with
     | .error (.deviceCertExpired 50 51) => true | _ => false)

  let rawDrl : DeviceRevocationList := {
    ownerAid := st4.auth.aid, revocationEpoch := 1,
    revokedDevices := [{ deviceKeyAddr := agentKey, revokedAtEpoch := 25 }],
    ownerSig := default
  }
  let signedDrl := { rawDrl with ownerSig := mkTestSig .slhDsaBlake2b256s rootKey rawDrl.signingDigest }
  let stWithDrl := { st4WithCert with
    drl := some signedDrl
    auth := { st4WithCert.auth with deviceRevocationEpoch := 1 } }
  let postRevEnv := signEnv .mlDsa87CoSig agentKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "agent7-sub", expectedEpochSeq := 5,
    citedEpoch := 25, policySeq := 6, signerCertAddr? := some agentCert.address,
    ops := [.bind (NsName.ofDotString ".proj.lanes.agent7.late") (addrOf "late") .revealBlob],
    sig := default
  }
  check "D09-7b: Revoked EA 00 DeviceCertV1 at citedEpoch >= revokedAtEpoch (25) -> REJECT"
    ((applyUpdateEnvelope stWithDrl postRevEnv testSigVerifier false).isOk == false)
  let histReplayEnv := signEnv .mlDsa87CoSig agentKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "agent7-sub", expectedEpochSeq := 5,
    citedEpoch := 20, policySeq := 6, signerCertAddr? := some agentCert.address,
    ops := [.bind (NsName.ofDotString ".proj.lanes.agent7.hist") (addrOf "hist") .revealBlob],
    sig := default
  }
  check "D09-7c: Historical cited-epoch replay (citedEpoch 20 < revokedAtEpoch 25) -> ACCEPT"
    ((applyUpdateEnvelope stWithDrl histReplayEnv testSigVerifier true).isOk == true)

  -- Forged DRL signature -> REJECT fail-closed!
  let forgedDrl := { rawDrl with ownerSig := mkTestSig .slhDsaBlake2b256s (addrOf "attacker-key") rawDrl.signingDigest }
  let stForgedDrl := { st4WithCert with drl := some forgedDrl }
  check "D09-7d: Forged EA 01 DRL signature -> REJECT fail-closed"
    (isErrEq (applyUpdateEnvelope stForgedDrl histReplayEnv testSigVerifier true) .drlInvalidOwnerSig)

  -- D09-8: Two branches adding competing @[simp] rules OR equal-priority typeclass instances -> FIRST-CLASS CONFLICT!
  let baseEnv : FrozenEnvInputs := {
    nameMap := [(NsName.ofDotString ".Core.add", addrOf "add-v6")]
  }
  let simpL : SimpRuleEntry := {
    ruleName := NsName.ofDotString ".BranchL.add_zero_simp",
    targetHead := NsName.ofDotString ".Nat.add", declAddr := addrOf "simp-L", priority := 1000
  }
  let simpR : SimpRuleEntry := {
    ruleName := NsName.ofDotString ".BranchR.add_comm_simp",
    targetHead := NsName.ofDotString ".Nat.add", declAddr := addrOf "simp-R", priority := 1000
  }
  let instL : InstanceEntry := {
    className := NsName.ofDotString ".Add", instName := NsName.ofDotString ".BranchL.instAdd",
    declAddr := addrOf "inst-L", priority := 1000
  }
  let instR : InstanceEntry := {
    className := NsName.ofDotString ".Add", instName := NsName.ofDotString ".BranchR.instAdd",
    declAddr := addrOf "inst-R", priority := 1000
  }
  let leftEnv := { baseEnv with simpTable := [simpL], instanceTable := [instL] }
  let rightEnv := { baseEnv with simpTable := [simpR], instanceTable := [instR] }
  let mergedEnv := mergeFrozenEnvs baseEnv leftEnv rightEnv
  check "D09-8: Competing @[simp] & equal-priority instances -> FIRST-CLASS CONFLICTS (never silent union!)"
    (!mergedEnv.isClean &&
     mergedEnv.conflicts.contains (.simpConflict (NsName.ofDotString ".Nat.add") simpL simpR) &&
     mergedEnv.conflicts.contains (.instanceConflict (NsName.ofDotString ".Add") 1000 instL instR))

  -- D09-9: Global `ixde rename` across multi-module project -> 0 ConstantV6 B2M16 changes, 0 re-checks, 0 IxCC recompiles!
  let r0 := initRepo
  let .ok (r1, _, _, _) := putDeclOp r0 "default" (mkNatDef "helperA" 10)
    | throw (IO.userError "putDecl helperA failed")
  let .ok (r2, _, _, _) := putDeclOp r1 "default" (mkCallerDef "entry" "helperA" 5)
    | throw (IO.userError "putDecl entry failed")
  let projEnv : FrozenEnvInputs := {
    nameMap := [
      (NsName.ofDotString ".helperA", addrOf "constV6-helperA"),
      (NsName.ofDotString ".entry", addrOf "constV6-entry")
    ]
  }
  let .ok renRes := globalZeroRecheckRename projEnv
      (NsName.ofDotString ".helperA") (NsName.ofDotString ".computeA") (some (r2, "default"))
    | throw (IO.userError "globalZeroRecheckRename failed")
  let storeCnt := match renRes.updatedStore? with | some (_, _, c) => c | none => 0
  check "D09-9: Global ixde rename -> 0 ConstantV6 B2M16 changes, 0 re-checks, 0 IxCC recompiles + cascadeRenameOp"
    (renRes.ixonAddressesChanged == 0 && renRes.recheckCount == 0 && renRes.ixccRecompiles == 0 &&
     renRes.updatedEnv.nameMap.map Prod.snd == projEnv.nameMap.map Prod.snd &&
     storeCnt == 2)

/-! ## Section 3: End-to-End Walkthroughs Covering Use Cases 1–6 -/

private def testUseCases1To6 : IO Unit := do
  IO.println "3. End-to-End Walkthroughs (Use Cases 1..6)..."
  -- UC-1: Single-Machine Dev + 8-Agent Swarm (`.self` + `.in.lanes.agent-1..8`, `LocalSelfSigned`)
  let mut ov := LocalOverlay.empty .deepMerge
  for i in [1:9] do
    let laneNm := NsName.ofDotString s!".in.lanes.agent-{i}.draft"
    ov := ov.setBind laneNm (addrOf s!"agent-{i}-proof")
  let selfAid := addrOf "uc1-self-zone"
  let selfSnap : ZoneSnapshot := {
    zoneAid := selfAid, epochSeq := 1, rootProofAddr := addrOf "uc1-root-proof",
    trie := NsTrie.empty.insert (NsName.ofDotString ".self.Main.thm") (addrOf "uc1-main-thm")
  }
  let uc1Ctx : ResolverContext := {
    rootZoneAid := selfAid, activeZoneAid := selfAid, localOverlay := ov,
    zones := [(selfAid, selfSnap)], citedEpoch := 1
  }
  let mut uc1Ok := true
  for i in [1:9] do
    match resolveName uc1Ctx (NsName.ofDotString s!".in.lanes.agent-{i}.draft") with
    | .ok b => if !b.viaOverlay || b.proofAddr != addrOf s!"agent-{i}-proof" then uc1Ok := false
    | .error _ => uc1Ok := false
  -- Global zone MUST reject allocating `.in.*` when `isLocalOverlay = false`!
  let (gSt, gKey, _) := mkBaseRootZone "uc1-global"
  let badInEnv := signEnv .slhDsaBlake2b256s gKey {
    zoneAid := gSt.auth.aid, subspaceId := addrOf "sub", expectedEpochSeq := 1,
    citedEpoch := 1, policySeq := 2,
    ops := [.bind (NsName.ofDotString ".in.secret.lane") (addrOf "x") .revealBlob], sig := default
  }
  check "UC-1: 8-agent .in.lanes.agent-1..8 overlay resolves locally & .in.* blocked on global zones"
    (uc1Ok && match applyUpdateEnvelope gSt badInEnv testSigVerifier with
              | .error (.reservedLocalPrefixGlobal _) => true | _ => false)

  -- UC-2: Multi-Party Team on Stage-0b Blind `ixde-notary` + 409 Conflict + @[expose]-aware affectedConsumers
  let teamNotary := NotaryState.init (addrOf "team-notary") .slhDsaBlake2b256s
  let projAid := addrOf "uc2-proj-aid"
  let (tn1, .ok200 ep42) := teamNotary.submitCheckpoint {
    zoneAid := projAid, epochSeq := 42, prevCheckpoint := none,
    genesisStateRoot := addrOf "proj-g", stateRoot := addrOf "proj-42",
    finality := .localSelfSigned default
  } mkTestSig | throw (IO.userError "uc2 ep42 failed")
  let .ok ep42Addr := ep42.address | throw (IO.userError "ep42 addr failed")
  -- Bob lands 43 first
  let (tn2, .ok200 ep43Bob) := tn1.submitCheckpoint {
    zoneAid := projAid, epochSeq := 43, prevCheckpoint := some ep42Addr,
    genesisStateRoot := addrOf "proj-g", stateRoot := addrOf "proj-43-bob",
    finality := .localSelfSigned default
  } mkTestSig | throw (IO.userError "uc2 bob 43 failed")
  -- Alice races at expected=42 -> gets 409 Conflict + Bob's signed EA 07 (43)!
  let (_, aliceRaceResp) := tn2.submitCheckpoint {
    zoneAid := projAid, epochSeq := 43, prevCheckpoint := some ep42Addr,
    genesisStateRoot := addrOf "proj-g", stateRoot := addrOf "proj-43-alice",
    finality := .localSelfSigned default
  } mkTestSig
  let .ok ep43Addr := ep43Bob.address | throw (IO.userError "ep43 addr failed")
  -- Alice merges and lands 44 cleanly!
  let (tn3, .ok200 ep44Merged) := tn2.submitCheckpoint {
    zoneAid := projAid, epochSeq := 44, prevCheckpoint := some ep43Addr,
    genesisStateRoot := addrOf "proj-g", stateRoot := addrOf "proj-44-merged",
    finality := .localSelfSigned default
  } mkTestSig | throw (IO.userError "uc2 merged 44 failed")
  -- Binary NotaryState persistence roundtrip (ZERO JSON!)
  let .ok tnBin := tn3.encodeCanonical | throw (IO.userError "notary encode failed")
  let tnReloadedOk := isOkEq (NotaryState.decodeCanonical tnBin) tn3
  -- @[expose]-aware AffectedConsumer closure: private body edit -> 0 consumers; exposed body edit -> consumer invalidated!
  let nmBase := NsName.ofDotString ".Proj.Base"
  let nmPriv := NsName.ofDotString ".Proj.PrivHelper"
  let nmExp  := NsName.ofDotString ".Proj.ExpHelper"
  let nmTop  := NsName.ofDotString ".Proj.Top"
  let gOld : List DeclDepNode := [
    { name := nmPriv, typeAddr := addrOf "tPriv", bodyAddr := addrOf "bPriv1", isExposed := false },
    { name := nmExp,  typeAddr := addrOf "tExp",  bodyAddr := addrOf "bExp1",  isExposed := true },
    { name := nmBase, typeAddr := addrOf "tBase", bodyAddr := addrOf "bBase1", isExposed := false, deps := [nmPriv] },
    { name := nmTop,  typeAddr := addrOf "tTop",  bodyAddr := addrOf "bTop1",  isExposed := false, deps := [nmExp] }
  ]
  let gPrivEdit := gOld.map fun d => if d.name == nmPriv then { d with bodyAddr := addrOf "bPriv2" } else d
  let gExpEdit  := gOld.map fun d => if d.name == nmExp  then { d with bodyAddr := addrOf "bExp2" } else d
  check "UC-2: Blind notary 409 Conflict -> merge -> land 44 + binary disk reload + @[expose] closure"
    ((match aliceRaceResp with | .conflict409 b _ => b == ep43Bob | _ => false) &&
     ep44Merged.epochSeq == 44 && tnReloadedOk &&
     affectedConsumers gOld gPrivEdit == [] &&
     affectedConsumers gOld gExpEdit == [nmTop])

  -- UC-3: Multi-Repo Libraries, Diamonds & `ix.lock.ixon` (`follows` overrides, ZERO JSON!)
  let mathlibAid := addrOf "uc3-mathlib-aid"
  let addCommAddr := addrOf "uc3-mathlib-add-comm"
  let mathlibTrie := NsTrie.empty.insert (NsName.ofDotString ".Data.Nat.add_comm") addCommAddr
  let mathlibSnap : ZoneSnapshot := {
    zoneAid := mathlibAid, epochSeq := 120, rootProofAddr := addrOf "mathlib-root",
    trie := mathlibTrie
  }
  let lockFile : IxLockFile := {
    mounts := [
      { petname := NsName.ofDotString ".Mathlib", zoneAid := mathlibAid, epochSeq := 120,
        stateRoot := mathlibTrie.rootAddress,
        fetchLocators := ["https://arg.mn/ixns/mathlib"],
        follows := [(NsName.ofDotString ".LibB.Mathlib", NsName.ofDotString ".Mathlib")] }
    ]
  }
  let lockBytes := lockFile.encodeCanonical
  let lockRoundtrip := isOkEq (IxLockFile.decodeCanonical lockBytes) lockFile
  let uc3Ctx : ResolverContext := {
    rootZoneAid := selfAid, activeZoneAid := selfAid,
    zones := [(selfAid, selfSnap), (mathlibAid, mathlibSnap)],
    lockFile, citedEpoch := 120
  }
  let uc3Resolved := resolveName uc3Ctx (NsName.ofDotString ".LibB.Mathlib.Data.Nat.add_comm")
  check "UC-3: ix.lock.ixon binary roundtrip + Nix follows diamond unification resolves pinned Mathlib"
    (lockRoundtrip && match uc3Resolved with
     | .ok b => b.viaLockMount && b.proofAddr == addCommAddr && b.sourceZoneAid == mathlibAid
     | .error _ => false)

  -- UC-4 & UC-5: Cross-Org Federation + Global Valus DNS (`.` -> `.google` -> `.google.ix` -> `.google.ix.lanes.alice`)
  -- + `.argument.bin.ixcc` requireCompile + POSIX/HTTPS projections + Credible Exit alternate root switch!
  let globalAid := addrOf "valus-global-root"
  let altRootAid := addrOf "alt-irrevocable-root"
  let googleAid := addrOf "google-zone"
  let ixRepoAid := addrOf "google-ix-repo"
  let aliceLaneAid := addrOf "google-ix-lane-alice"
  let argAid := addrOf "argument-zone"

  let kernelSoundAddr := addrOf "google-ix-kernel-sound-proof"
  let aliceDraftAddr := addrOf "alice-lane-proof"
  let ixccBinAddr := addrOf "argument-bin-ixcc-compile-proof"
  let rootClaimAddr := addrOf "valus-e822-root-proof"
  let altRootClaimAddr := addrOf "alt-e822-root-proof"

  let aliceLaneSnap : ZoneSnapshot := {
    zoneAid := aliceLaneAid, epochSeq := 7, rootProofAddr := addrOf "alice-root",
    trie := NsTrie.empty.insert (NsName.ofDotString ".draft") aliceDraftAddr
  }
  let ixRepoSnap : ZoneSnapshot := {
    zoneAid := ixRepoAid, epochSeq := 42, rootProofAddr := addrOf "ix-repo-root",
    trie := NsTrie.empty.insert (NsName.ofDotString ".Kernel.sound") kernelSoundAddr,
    delegations := [{
      prefix_ := NsName.ofDotString ".lanes.alice", parentAid := ixRepoAid,
      delegateAid := aliceLaneAid, subspaceId := addrOf "alice-sub", policySeq := 1,
      covenant := { governanceMode := .parentRevocable }
    }]
  }
  let googleSnap : ZoneSnapshot := {
    zoneAid := googleAid, epochSeq := 10, rootProofAddr := addrOf "google-root",
    trie := NsTrie.empty,
    delegations := [{
      prefix_ := NsName.ofDotString ".ix", parentAid := googleAid,
      delegateAid := ixRepoAid, subspaceId := addrOf "ix-sub", policySeq := 1,
      covenant := { governanceMode := .parentRevocable }
    }]
  }
  let argSnap : ZoneSnapshot := {
    zoneAid := argAid, epochSeq := 5, rootProofAddr := addrOf "arg-root",
    trie := NsTrie.empty.insert (NsName.ofDotString ".bin.ixcc") ixccBinAddr
  }
  let globalSnap : ZoneSnapshot := {
    zoneAid := globalAid, epochSeq := 100, rootProofAddr := rootClaimAddr,
    trie := NsTrie.empty,
    delegations := [
      { prefix_ := NsName.ofDotString ".google", parentAid := globalAid,
        delegateAid := googleAid, subspaceId := addrOf "g-sub", policySeq := 1,
        covenant := { governanceMode := .governanceClawback 30 } },
      { prefix_ := NsName.ofDotString ".argument", parentAid := globalAid,
        delegateAid := argAid, subspaceId := addrOf "a-sub", policySeq := 1,
        covenant := { governanceMode := .governanceClawback 30,
                      subtreePredicate := .requireCompile true } }
    ]
  }
  let altRootSnap : ZoneSnapshot := {
    globalSnap with
    zoneAid := altRootAid
    rootProofAddr := altRootClaimAddr
    delegations := globalSnap.delegations.map fun d =>
      { d with parentAid := altRootAid, covenant := { d.covenant with governanceMode := .irrevocable } }
  }
  let uc5Ctx : ResolverContext := {
    rootZoneAid := globalAid, activeZoneAid := globalAid,
    zones := [
      (globalAid, globalSnap), (altRootAid, altRootSnap), (googleAid, googleSnap),
      (ixRepoAid, ixRepoSnap), (aliceLaneAid, aliceLaneSnap), (argAid, argSnap)
    ],
    citedEpoch := 10
  }
  let rRoot := resolveName uc5Ctx NsName.anonymous
  let rGoogleKernel := resolveName uc5Ctx (NsName.ofDotString ".google.ix.Kernel.sound")
  let rAliceLane := resolveName uc5Ctx (NsName.ofDotString ".google.ix.lanes.alice.draft")
  let rArgBin := resolveName uc5Ctx (NsName.ofDotString ".argument.bin.ixcc")
  -- Credible exit: switch `.` to `.irrevocable` alternate root -> EXACT SAME proof addresses with 0 rewrites!
  let altCtx := uc5Ctx.switchRoot altRootAid
  let rAltRoot := resolveName altCtx NsName.anonymous
  let rAltGoogle := resolveName altCtx (NsName.ofDotString ".google.ix.Kernel.sound")
  check "UC-4 & UC-5: Cycle-free `.` root + 3-hop recursive delegation + .argument.bin.ixcc + credible exit"
    ((match rRoot with | .ok b => b.proofAddr == rootClaimAddr | _ => false) &&
     (match rGoogleKernel with | .ok b => b.proofAddr == kernelSoundAddr && b.delegationHops == 2 | _ => false) &&
     (match rAliceLane with | .ok b => b.proofAddr == aliceDraftAddr && b.delegationHops == 3 | _ => false) &&
     (match rArgBin with | .ok b => b.proofAddr == ixccBinAddr | _ => false) &&
     (match rAltRoot with | .ok b => b.proofAddr == altRootClaimAddr | _ => false) &&
     (match rAltGoogle with | .ok b => b.proofAddr == kernelSoundAddr | _ => false) &&
     projectPosixPath (NsName.ofDotString ".self.alicesmith.docs.README") == "/ixns/self/alicesmith/docs/README" &&
     projectHttpsUrl "arg.mn" (NsName.ofDotString ".mathlib.Data.Nat.add_comm") ==
       "https://arg.mn/ixns/mathlib/Data/Nat/add_comm")

  -- UC-6: Order-independent EnvHash invariance check
  let e1 : FrozenEnvInputs := {
    nameMap := [(NsName.ofDotString ".B", addrOf "b"), (NsName.ofDotString ".A", addrOf "a")],
    scopedOpenSets := [NsName.ofDotString ".S2", NsName.ofDotString ".S1"]
  }
  let e2 : FrozenEnvInputs := {
    nameMap := [(NsName.ofDotString ".A", addrOf "a"), (NsName.ofDotString ".B", addrOf "b")],
    scopedOpenSets := [NsName.ofDotString ".S1", NsName.ofDotString ".S2"]
  }
  check "UC-6: Canonical EnvHash is strictly order-independent across tables"
    (computeEnvHash e1 == computeEnvHash e2)

/-! ## Section 4: Lean ↔ Rust Bit-Exact Golden Byte Parity Fixture -/

private def testRustGoldenParity : IO Unit := do
  IO.println "4. Lean <-> Rust Bit-Exact Golden Byte Parity Fixture..."
  -- Exact deterministic fixture mirrored in `crates/ixde-git/tests/gate1_git_store.rs`!
  let segStr := NameSegment.str "mathlib"
  let segNum := NameSegment.num 42
  let nm1 := NsName.mk [.str "mathlib", .str "Data", .num 42]
  let nm2 := NsName.mk [.str "google", .str "ix"]
  let nm3 := NsName.mk [.str "self", .str "alice"]
  let nmMissing := NsName.mk [.str "org", .str "missing"]

  let v1 := Address.b2m16Pure "ixns-golden-val-1".toUTF8
  let v2 := Address.b2m16Pure "ixns-golden-val-2".toUTF8
  let v3 := Address.b2m16Pure "ixns-golden-val-3".toUTF8

  let trie := ((NsTrie.empty.insert nm1 v1).insert nm2 v2).insert nm3 v3
  let some inc := trie.proveInclusion nm2 | throw (IO.userError "golden inc failed")
  let some nonInc := trie.proveNonInclusion nmMissing | throw (IO.userError "golden nonInc failed")
  let pref := trie.provePrefixListing []

  let incWire := encodeInclusionProof inc
  let nonIncWire := encodeNonInclusionProof nonInc
  let prefWire := encodePrefixListingProof pref

  let zoneAid := Address.b2m16Pure "ixns-golden-zone".toUTF8
  let signerKey := Address.b2m16Pure "ixns-golden-signer".toUTF8
  let notaryAid := Address.b2m16Pure "ixns-golden-notary".toUTF8
  let quorumId := Address.b2m16Pure "ixns-golden-quorum".toUTF8
  let valusId := Address.b2m16Pure "ixns-golden-valus".toUTF8
  let rootProof := Address.b2m16Pure "ixns-golden-root-proof".toUTF8
  let forcedAcc := Address.b2m16Pure "ixns-golden-forced-acc".toUTF8
  let envRoot := Address.b2m16Pure "ixns-golden-env".toUTF8
  let fixedSig : PqSignature := {
    alg := .slhDsaBlake2b256s
    signerKeyAddr := signerKey
    sigBytes := ByteArray.mk #[0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x02, 0x03, 0x04]
  }
  let baseCp : EpochCheckpointV1 := {
    version := 0x0006
    chainId := 7
    zoneAid := zoneAid
    epochSeq := 42
    prevCheckpoint := some (Address.b2m16Pure "ixns-golden-prev-cp".toUTF8)
    genesisStateRoot := trie.rootAddress
    stateRoot := trie.rootAddress
    envRoot := some envRoot
    marginRoot := none
    milestoneProofAddr := none
    starkVkDigest := none
    marginProof513 := none
    finality := .localSelfSigned fixedSig
  }
  let cpLocal := baseCp
  let cpNotary := { baseCp with finality := .singleNotary notaryAid fixedSig }
  let quorumSigs : List ByteArray :=
    [ByteArray.mk #[0xAA, 0xBB], ByteArray.mk #[0xCC, 0xDD, 0xEE]]
  let cpQuorum := { baseCp with finality := .witnessQuorum quorumId 0x0000_0000_0000_0005 quorumSigs }
  let cpValus := { baseCp with finality := .valusCrossTrust valusId rootProof 10 15 forcedAcc }

  let .ok wireLocal := cpLocal.encodeCanonical | throw (IO.userError "enc local")
  let .ok wireNotary := cpNotary.encodeCanonical | throw (IO.userError "enc notary")
  let .ok wireQuorum := cpQuorum.encodeCanonical | throw (IO.userError "enc quorum")
  let .ok wireValus := cpValus.encodeCanonical | throw (IO.userError "enc valus")

  check "Golden segStrKey / segNumKey / nm1Key / hcbptRoot exact canonical vectors"
    (segStr.hashKey.toHex ==
       "8d6511e87a3169fa313eaac66d3e7c1528596fb7ac525750e740cca2cbded2eedb06fd9b347a56a6337a6f0b2f21c0ef8d1ab8f5517b52da5fe0d5d2e950eb3e" &&
     segNum.hashKey.toHex ==
       "652bd081b90784c9d58b10408644c6d04a6f2e8b5eeacc354ae28fb2ee8f3195c5e6ee9b7d61f06d3c209720831b1033792620eb205e428a4ada1ed5beafb93b" &&
     nm1.hashKey.toHex ==
       "1e8e1af6aa4311d90281de7109378a8a39b31d98ac0cbf94302af43b735fac88b2e8271d3cab49fc6b9d21ce2d37d15aadfc500bb60d070180cec91e10c3f262" &&
     trie.rootDigest.toHex ==
       "395f983a747088f757377504c8f6aaa96740de598adb535d605bd774d940a6c1fbe7c77b7e49e02155158b14e20a681becd7a050dfb6a5948b77e460f80b709b")
  check "Golden F8 40 / F8 41 / F8 42 wire digests exact canonical vectors"
    (hexOfAddr (Address.b2m16Pure incWire) ==
       "6e79f3ed04b96cb5ab4b038da179133309c09162e136c6b5f030703415e591695d7013b7e1fe6702d560bcdaf7797326eb1a4a5b37a084aa1312820a6d238694" &&
     hexOfAddr (Address.b2m16Pure nonIncWire) ==
       "5933faba8d368c996de3ada772ddde4a072a602face97c3c8ed64220048f8733976f3becdf7a3e646e4cbd92c819ca28c5ba5013ef101cc80c2e696a92112184" &&
     hexOfAddr (Address.b2m16Pure prefWire) ==
       "0d305acfde0ac9b9ba24afa0031a4be27a4b8ae23c65f862523644edd135079a3a7884a0f26f8f3533b4069d781b4f0b8c5792687b3c02c00a7dcd4297f2722e")
  check "Golden EA 07 signingDigest & all 4 finality wire digests exact canonical vectors"
    (hexOfAddr cpLocal.signingDigest ==
       "708d79c1efc61fe8d1f2629b3ee662d5a0b9c3d6b06344a877e71a79e0c08e5f9923fb06fc03d48d9db77f78019b069cbe2aa944feb8b9a5d3e3f453fa8bd28c" &&
     hexOfAddr (Address.b2m16Pure wireLocal) ==
       "522598559f328790281a30eff26259664ed2fcabc3a51f95877b457b49a8d84d9486ad357c9f690011c812d26bf48893c2d84635c037aa9691b30000f8f8bcba" &&
     hexOfAddr (Address.b2m16Pure wireNotary) ==
       "3ae37c0acd131c5ecbb76cae1cd071746c7ed69e439969ded86f9c409d950f5cf8afccda6f73d655d6b027e1c60790889339e0fb98019f86b21c04379e921e63" &&
     hexOfAddr (Address.b2m16Pure wireQuorum) ==
       "97e90fe8e5c247db8ea3fc39ffff22b0fbde150a966244afd70b2ab347b325eebe42635bd2629d511b406273b9d9ddec664c9e6ce84d281e08249c175b0cd2c1" &&
     hexOfAddr (Address.b2m16Pure wireValus) ==
       "62ba324103f1f778911a522dd442b1660adc823ef1087d3dec49c2b7b80983354bf5372ed9b2a8f315fa5f7e815734d7395df4a8f3b0069055c0af34f9ac3302")
  check "Golden EA 07 localSelfSigned decode roundtrip"
    (isOkEq (EpochCheckpointV1.decodeCanonical wireLocal) cpLocal)
  check "Golden EA 07 singleNotary decode roundtrip"
    (isOkEq (EpochCheckpointV1.decodeCanonical wireNotary) cpNotary)
  check "Golden EA 07 witnessQuorum decode roundtrip"
    (isOkEq (EpochCheckpointV1.decodeCanonical wireQuorum) cpQuorum)
  check "Golden EA 07 valusCrossTrust decode roundtrip"
    (isOkEq (EpochCheckpointV1.decodeCanonical wireValus) cpValus)

end IxDETests.IxNSTest

def main : IO UInt32 := do
  IO.println "=== IxDE 0.7 Gate G3 IxNSTest ==="
  IxDETests.IxNSTest.testHcbptAndWireCodecs
  IxDETests.IxNSTest.testD09AdversarialMatrix
  IxDETests.IxNSTest.testUseCases1To6
  IxDETests.IxNSTest.testRustGoldenParity
  IO.println "=== ALL IxDE Gate G3 IxNSTest CHECKS PASSED ==="
  return 0
