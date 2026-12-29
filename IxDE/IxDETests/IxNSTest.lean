import IxDE.IxNS
import IxDE.Store.Core
import IxCK.Kernel.Audit.Axioms

/-!
# `IxDETests.IxNSTest` — Gate G3 Hygiene Fences, `D09` Adversarial Suite, Use Cases 1–6 & P0/P1/P2 Regressions

## Part A: Compile-Time Axiom & Zero-JSON Hygiene Fences
- `#guard_module_axioms_under IxDE.IxNS` (all safe decls strictly `⊆ [propext, Classical.choice, Quot.sound]`)
- Zero-JSON import fence verifying NO `IxDE.IxNS*` module imports `Lean.Data.Json`

## Part B: Executable Gate G3 Verification Suite (`ixde-ixns-test`)
1. 512-Bit `H-CBPT` (`F8 40..42`), canonical bijective `Lean.Name` segments, `NsHierNode` eager pruning,
   `513 B` `Ix.Margin` bridge, and canonical wire codecs (`E8 20..23`, `EA 00..01`, `EA 07`).
2. Complete `D09` 9-control adversarial negative-control matrix (`docs/0.7-ixns-plan.md` §6.2).
3. End-to-end walkthroughs covering Use Cases 1–6 (`docs/0.7-ixns-plan.md` §5).
4. Bit-exact golden byte parity fixture.
5. Comprehensive adversarial regression suite closing **P0-1, P0-2, P1-2..P1-8, and P2-1..P2-5**
   including REAL `Cryptix.BlackQuartz` (`F9 20` `SLH-DSA-BLAKE2b-256s`) & `ML-DSA-87` (`F9 22`) crypto!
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

private def expectOk {ε α : Type} [Repr ε] (label : String) (res : Except ε α) : IO α :=
  match res with
  | .ok v => pure v
  | .error e => throw <| IO.userError s!"FAIL ({label}): {repr e}"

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

/-- Test-ONLY deterministic fast signature simulator (strictly private to `IxNSTest.lean`,
    NEVER exported or used in production `IxDE.IxNS.*` or `ixde-notary`, `P0-1`!). -/
private def mkTestOnlySig (alg : SigAlg) (signerKeyAddr msgDigest : Address) : PqSignature :=
  let raw := hashWithPersonal DomainTag.ixNsAuthMsg.personal
    (ByteArray.mk ([alg.subByte] ++ signerKeyAddr.hash.data.toList ++ msgDigest.hash.data.toList).toArray)
  { alg, signerKeyAddr, sigBytes := raw.toBytes }

private def testOnlySigVerifier : PqSigVerifier := fun alg keyAddr msgDigest sigBytes =>
  let expected := (mkTestOnlySig alg keyAddr msgDigest).sigBytes
  sigBytes.data == expected.data

private def testOnlyNotarySigner : NotarySigner := fun alg aid dig =>
  .ok (mkTestOnlySig alg aid dig)

private def testOnlyClaimVerifier : ClaimKindVerifier := fun _ _ => true

private def mkTestPubKey64 (seed : String) : ByteArray :=
  (Address.b2m16Pure s!"test-pk64:{seed}".toUTF8).hash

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

private def signEnvIO (alg : SigAlg) (signerKey : Address) (env : IxNSUpdateEnvelope) :
    IO IxNSUpdateEnvelope := do
  let dig ← expectOk "env.signingDigest" env.signingDigest
  return { env with sig := mkTestOnlySig alg signerKey dig }

private def signCpLocalIO (alg : SigAlg) (ownerKeyAddr : Address) (cp : EpochCheckpointV1) :
    IO EpochCheckpointV1 := do
  let dig ← expectOk "cp.signingDigest" cp.signingDigest
  return { cp with finality := .localSelfSigned (mkTestOnlySig alg ownerKeyAddr dig) }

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
  let ln : Lean.Name := Lean.Name.num (Lean.Name.str (Lean.Name.str .anonymous "mathlib") "Data") 42
  let ns ← expectOk "NsName.ofLeanName" (NsName.ofLeanName ln)
  check "NsName.ofLeanName -> toLeanName exact roundtrip" (ns.toLeanName == ln)
  let segABs ← expectOk "enc str" (NameSegment.str "a").encodeBytes
  let seg7Bs ← expectOk "enc num" (NameSegment.num 7).encodeBytes
  check "NameSegment str tag = 0x01, num tag = 0x02"
    (segABs.head? == some 0x01 && seg7Bs.head? == some 0x02)
  let nsEnc ← expectOk "NsName.encode" ns.encode
  check "NsName binary encode/decode roundtrip" (NsName.decode? nsEnc == some ns)
  check "NsName dot-string roundtrip"
    (NsName.ofDotString ".google.ix.lanes.alice" == NsName.ofStrings ["google", "ix", "lanes", "alice"] &&
     (NsName.ofStrings ["google", "ix"]).toDotString == ".google.ix")

  let n1 := NsName.ofDotString ".mathlib.Data.Nat.add_comm"
  let n2 := NsName.ofDotString ".google.ix.Kernel.sound"
  let n3 := NsName.ofDotString ".self.alicesmith.docs.README"
  let nAbsent := NsName.ofDotString ".org.nonexistent"
  let a1 := addrOf "proof-add-comm"
  let a2 := addrOf "proof-kernel-sound"
  let a3 := addrOf "proof-readme"

  let t123 ← expectOk "t123" (do
    let t ← NsTrie.empty.insert n1 a1
    let t ← t.insert n2 a2
    t.insert n3 a3)
  let t321 ← expectOk "t321" (do
    let t ← NsTrie.empty.insert n3 a3
    let t ← t.insert n2 a2
    t.insert n1 a1)
  check "512-bit H-CBPT root is insertion-order independent" (t123.rootDigest == t321.rootDigest)
  check "512-bit H-CBPT get returns exact bound addresses"
    (t123.get n1 == some a1 && t123.get n2 == some a2 && t123.get n3 == some a3 && t123.get nAbsent == none)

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

  let some nonInc := t123.proveNonInclusion nAbsent | throw (IO.userError "proveNonInclusion failed")
  check "F8 41 NonInclusionProof verifies cleanly"
    (NsTrie.verifyNonInclusionFor t123.rootDigest nAbsent nonInc)
  let nonIncBytes := encodeNonInclusionProof nonInc
  check "F8 41 wire header is [0xF8, 0x41] and decodes roundtrip"
    (nonIncBytes.size ≥ 2 && nonIncBytes[0]! == 0xF8 && nonIncBytes[1]! == 0x41 &&
     decodeNonInclusionProof? nonIncBytes == some nonInc)

  let prefPrf := t123.provePrefixListing []
  check "F8 42 PrefixListingProof verifies and returns all 3 entries"
    (Ix.Crypto.Hcbpt512.verifyPrefixListing t123.rootDigest prefPrf && prefPrf.entries.length == 3)
  let prefBytes := encodePrefixListingProof prefPrf
  check "F8 42 wire header is [0xF8, 0x42] and decodes roundtrip"
    (prefBytes.size ≥ 2 && prefBytes[0]! == 0xF8 && prefBytes[1]! == 0x42 &&
     decodePrefixListingProof? prefBytes == some prefPrf)

  let tPruned := ((t123.delete n1).delete n2).delete n3
  check "H-CBPT eager pruning restores exact emptyHash after deleting all keys"
    (tPruned.rootDigest == Ix.Crypto.Hcbpt512.emptyHash)
  let h0 ← expectOk "hier insert" (do
    let h ← NsHierNode.empty.insert n1 a1
    h.insert n2 a2)
  let hDel := (h0.delete n1).delete n2
  check "NsHierNode per-segment eager pruning restores exact emptyHash"
    (h0.get n1 == some a1 && hDel.isEmpty &&
     (match hDel.nodeHash with | .ok d => d == Ix.Crypto.Hcbpt512.emptyHash | .error _ => false))

  let mut leaves256 : Array Address := Array.mkEmpty 256
  for i in [:256] do
    leaves256 := leaves256.push (Address.b2m16Pure s!"curated-constant-{i}".toUTF8)
  let (mRoot, mProof513) ← expectOk "buildMarginProof513" (buildMarginProof513 leaves256 leaves256[173]!)
  check "513 B Ix.Margin bridge exact 513 B + golden root & proof parity"
    (mProof513.size == 513 &&
     verifyMarginProof513 mRoot leaves256[173]! mProof513 &&
     hexOfAddr mRoot ==
       "8d0cd653cfe839f531af1871efdc2cd41e1b1ac19b02c6f19726beac6827c3d789691f0224666fe512aa6371ec30d45c1792390b5e186ee9660c4858e028def6" &&
     hexOfAddr (Address.b2m16Pure mProof513) ==
       "5a15cfbbc51b5672ed883a03118e7a2be8e08e955f64e384f783542b95f541e8fbed6a5185bcfc20f1d62086e432c6fd17a4808c4f49bcf3b2c2a56e8375a064")

  let (zRoot, rootKey, govAid) := mkBaseRootZone "wire-test"
  let authRaw ← expectOk "auth enc" zRoot.auth.encodeCanonical
  check "E8 20 IxNSAuthClaim encode/decode roundtrip"
    (isOkEq (IxNSAuthClaim.decodeCanonical authRaw) zRoot.auth)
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
  let delRaw ← expectOk "del enc" delClaim.encodeCanonical
  check "E8 21 IxNSDelegationClaim encode/decode roundtrip"
    (isOkEq (IxNSDelegationClaim.decodeCanonical delRaw) delClaim)
  let rootClaim : IxNSRootClaim := {
    chainId := 7, epochSeq := 10, prevRootProofAddr := some (addrOf "prev-root"),
    prevStateRoot := addrOf "s9", nextStateRoot := t123.rootAddress,
    forcedQueueHead := 0, forcedQueueTail := 4, forcedAcc := addrOf "facc"
  }
  let rootRaw ← expectOk "root enc" rootClaim.encodeCanonical
  let rootClaimAddr ← expectOk "root addr" rootClaim.address
  check "E8 22 IxNSRootClaim encode/decode roundtrip"
    (isOkEq (IxNSRootClaim.decodeCanonical rootRaw) rootClaim)
  let env0 ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := zRoot.auth.aid, subspaceId := addrOf "sub-0", expectedEpochSeq := 1,
    citedEpoch := 1, policySeq := 2, ops := [.setDelegation delClaim], sig := default
  }
  let env0Raw ← expectOk "env enc" env0.encodeCanonical
  check "E8 23 IxNSUpdateEnvelope encode/decode roundtrip"
    (isOkEq (IxNSUpdateEnvelope.decodeCanonical env0Raw) env0)
  let devCert0Raw : DeviceCertV1 := {
    ownerAid := zRoot.auth.aid, deviceKeyAddr := addrOf "dev-k", deviceSigAlg := .mlDsa87CoSig,
    subspaceId := addrOf "dev-sub", issuedAtEpoch := 1, validUntil := 100,
    minRevocationEpoch := 0, allowedPrefix := NsName.ofDotString ".google.ix.lanes.dev",
    ownerSig := default
  }
  let dcDig ← expectOk "dc dig" devCert0Raw.signingDigest
  let devCert0 := { devCert0Raw with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey dcDig }
  let devCert0Bytes ← expectOk "dc enc" devCert0.encodeCanonical
  check "EA 00 DeviceCertV1 encode/decode roundtrip"
    (isOkEq (DeviceCertV1.decodeCanonical devCert0Bytes) devCert0)
  let drl0Raw : DeviceRevocationList := {
    ownerAid := zRoot.auth.aid, revocationEpoch := 1,
    revokedDevices := [{ deviceKeyAddr := addrOf "dev-k", revokedAtEpoch := 10 }],
    ownerSig := default
  }
  let drlDig ← expectOk "drl dig" drl0Raw.signingDigest
  let drl0 := { drl0Raw with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey drlDig }
  let drl0Bytes ← expectOk "drl enc" drl0.encodeCanonical
  check "EA 01 DeviceRevocationList encode/decode roundtrip"
    (isOkEq (DeviceRevocationList.decodeCanonical drl0Bytes) drl0)
  let cpBase : EpochCheckpointV1 := {
    version := 0x0006, chainId := 7, zoneAid := zRoot.auth.aid, epochSeq := 1,
    prevCheckpoint := none, genesisStateRoot := t123.rootAddress, stateRoot := t123.rootAddress,
    envRoot := some (addrOf "env-1"), marginRoot := some mRoot,
    milestoneProofAddr := some (addrOf "whir-1"), starkVkDigest := some (addrOf "vk-1"),
    marginProof513 := some mProof513,
    finality := .localSelfSigned (mkTestOnlySig .slhDsaBlake2b256s rootKey (addrOf "dummy"))
  }
  let cpBaseDig ← expectOk "cpBase dig" cpBase.signingDigest
  let cpModes : List FinalityProof := [
    .localSelfSigned (mkTestOnlySig .slhDsaBlake2b256s rootKey cpBaseDig),
    .singleNotary (addrOf "notary-aid") (mkTestOnlySig .slhDsaBlake2b256s (addrOf "notary-aid") cpBaseDig),
    .witnessQuorum (addrOf "quorum-id") 0b1011 [ByteArray.mk #[1, 2, 3], ByteArray.mk #[4, 5, 6]],
    .valusCrossTrust (addrOf "valus-set") rootClaimAddr 0 4 (addrOf "facc")
  ]
  let allModesOk := cpModes.all fun fin =>
    let cp := { cpBase with finality := fin }
    match cp.encodeCanonical with
    | .ok raw => isOkEq (EpochCheckpointV1.decodeCanonical raw) cp
    | .error _ => false
  check "EA 07 EpochCheckpointV1 all 4 authority-polymorphic modes roundtrip" allModesOk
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
  let seedEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st0.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 1, policySeq := 2,
    ops := [.setDelegation googleDel, .setDelegation aliceDel,
            .setDelegation irrevDel, .setDelegation mathlibDel],
    sig := default
  }
  let st1 ← expectOk "D09 seed"
    (applyUpdateEnvelope st0 seedEnv 1 testOnlySigVerifier testOnlyClaimVerifier)
  let histProofAddr := addrOf "historical-google-theorem-proof"
  let histSnapshotTrie ← expectOk "hist insert"
    (st1.trie.insert (NsName.ofDotString ".google.hist.thm") histProofAddr)

  -- D09-1a: Hot sequencer unilateral overwrite of `.governanceClawback` child -> REJECT!
  let hijackedGoogle := { googleDel with delegateAid := addrOf "attacker-aid", policySeq := 3 }
  let unilatEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 5, policySeq := 3, ops := [.setDelegation hijackedGoogle], sig := default
  }
  check "D09-1a: Hot sequencer unilateral overwrite of .governanceClawback (.google) -> REJECT"
    (match applyUpdateEnvelope st1 unilatEnv 5 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.unilateralClawbackBlocked _) => true | _ => false)

  let injectGoogleLeaf ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 5, policySeq := 3,
    ops := [.bind (NsName.ofDotString ".google.evil.spoof") (addrOf "spoof") .revealBlob],
    sig := default
  }
  check "D09-1a+: Hot sequencer injecting leaf under protected child .google.* -> REJECT"
    (match applyUpdateEnvelope st1 injectGoogleLeaf 5 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.unilateralClawbackBlocked _) => true | _ => false)

  let unilatAliceEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 5, policySeq := 3, ops := [.revokeDelegation selfAlicePfx 5 3], sig := default
  }
  check "D09-1b: Hot sequencer unilateral revocation of .self.alicesmith -> REJECT"
    (match applyUpdateEnvelope st1 unilatAliceEnv 5 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.unilateralClawbackBlocked _) => true | _ => false)

  -- D09-1c: Cold governance quorum initiates public timelocked PendingClawback at epoch 5 (timelock=10 -> exec >= 15)
  let rawNotice : PendingClawback := {
    targetPrefix := googlePfx, noticeEpoch := 5, executeAfterEpoch := 15,
    justificationHash := addrOf "duna-dispute-ruling-2026-042",
    newDelegateAid := some (addrOf "verified-google-recovery-aid"),
    governanceQuorumAid := govAid,
    quorumSig := default
  }
  let noticeDig ← expectOk "noticeDig" rawNotice.noticeSigningDigest
  let signedNotice := { rawNotice with quorumSig := mkTestOnlySig .slhDsaBlake2b256s govAid noticeDig }
  let initCbEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 5, policySeq := 3, ops := [.initiateClawback googlePfx signedNotice], sig := default
  }
  let st2 ← expectOk "D09 initiateClawback"
    (applyUpdateEnvelope st1 initCbEnv 5 testOnlySigVerifier testOnlyClaimVerifier)

  let earlyExecDig ← expectOk "earlyExecDig" (signedNotice.execSigningDigest 14 4)
  let earlySig := mkTestOnlySig .slhDsaBlake2b256s govAid earlyExecDig
  let earlyExecEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st2.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 3,
    citedEpoch := 14, policySeq := 4, ops := [.executeClawback googlePfx 4 earlySig], sig := default
  }
  check "D09-1c: Premature governance claw-back before timelockEpochs (epoch 14 < 15) -> REJECT"
    (match applyUpdateEnvelope st2 earlyExecEnv 14 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.clawbackTimelockNotElapsed 14 15) => true | _ => false)

  let wrapNoticeRaw : PendingClawback := {
    targetPrefix := googlePfx, noticeEpoch := (0xFFFFFFFFFFFFFFFD : UInt64),
    executeAfterEpoch := 7, justificationHash := addrOf "wrap-attack",
    newDelegateAid := some (addrOf "wrap-attacker"), governanceQuorumAid := govAid,
    quorumSig := default
  }
  let wrapDig ← expectOk "wrapDig" wrapNoticeRaw.noticeSigningDigest
  let wrapNotice := { wrapNoticeRaw with quorumSig := mkTestOnlySig .slhDsaBlake2b256s govAid wrapDig }
  check "D09-1c+: UInt64 timelock wraparound attack on PendingClawback -> REJECT (exact Nat math!)"
    ((validateInitiateClawback st1.auth googleDel 5 wrapNotice testOnlySigVerifier).isOk == false)

  let irrevOverwriteEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st2.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 3,
    citedEpoch := 20, policySeq := 4,
    ops := [.setDelegation { irrevDel with delegateAid := addrOf "stealer", policySeq := 4 }],
    sig := default
  }
  check "D09-1d: Ancestor overwrite of .irrevocable alternate-root child -> REJECT"
    (match applyUpdateEnvelope st2 irrevOverwriteEnv 20 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.irrevocableOverwriteBlocked _) => true | _ => false)

  let matureExecDig ← expectOk "matureExecDig" (signedNotice.execSigningDigest 15 4)
  let matureSig := mkTestOnlySig .slhDsaBlake2b256s govAid matureExecDig
  let matureExecEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st2.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 3,
    citedEpoch := 15, policySeq := 4, ops := [.executeClawback googlePfx 4 matureSig], sig := default
  }
  let st3 ← expectOk "D09 mature clawback"
    (applyUpdateEnvelope st2 matureExecEnv 15 testOnlySigVerifier testOnlyClaimVerifier)
  check "D09-1e: Cold governance quorum claw-back after timelockEpochs -> ACCEPT (historical proof untouched!)"
    ((st3.findDelegation? googlePfx).map (·.delegateAid) == some (addrOf "verified-google-recovery-aid") &&
     histSnapshotTrie.get (NsName.ofDotString ".google.hist.thm") == some histProofAddr)

  -- D09-2: `sorry`-tainted theorem under `.mathlib.*` -> REJECT!
  let sorryThmEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st3.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 4,
    citedEpoch := 16, policySeq := 5,
    ops := [.bind (NsName.ofDotString ".mathlib.Data.Nat.bad_sorry") (addrOf "bad-thm")
              (.checkClaim false true .qrom128HashOnly)],
    sig := default
  }
  check "D09-2a: sorry-tainted theorem under .mathlib.* -> REJECT"
    (match applyUpdateEnvelope st3 sorryThmEnv 16 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.subtreePredicateViolation _ _) => true | _ => false)

  let weakenSubDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".mathlib.Algebra", parentAid := st3.auth.aid,
    delegateAid := addrOf "alg-aid", subspaceId := addrOf "alg-sub", policySeq := 5,
    covenant := { governanceMode := .parentRevocable, subtreePredicate := .any }
  }
  let weakenEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st3.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 4,
    citedEpoch := 16, policySeq := 5, ops := [.setDelegation weakenSubDel], sig := default
  }
  check "D09-2b: Sub-delegation weakening .mathlib.* SubtreePredicate -> REJECT"
    (match applyUpdateEnvelope st3 weakenEnv 16 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.subtreePredicateWeakened _ _) => true | _ => false)

  let badTtlSubDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".mathlib.Topology", parentAid := st3.auth.aid,
    delegateAid := addrOf "top-aid", subspaceId := addrOf "top-sub", policySeq := 5,
    validFrom := 16, validUntil := some 500,
    covenant := { governanceMode := .parentRevocable,
                  subtreePredicate := .requireCheck true true .qrom128HashOnly }
  }
  let badTtlEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st3.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 4,
    citedEpoch := 16, policySeq := 5, ops := [.setDelegation badTtlSubDel], sig := default
  }
  check "D09-2b+: Sub-delegation exceeding ancestor maxTtlEpochs -> REJECT"
    (match applyUpdateEnvelope st3 badTtlEnv 16 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.delegationTtlExceedsMax 100 500) => true | _ => false)

  let cleanThmEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st3.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 4,
    citedEpoch := 16, policySeq := 5,
    ops := [.bind (NsName.ofDotString ".mathlib.Data.Nat.add_comm") (addrOf "clean-thm")
              (.checkClaim true true .qrom128HashOnly)],
    sig := default
  }
  let st4 ← expectOk "D09 clean mathlib"
    (applyUpdateEnvelope st3 cleanThmEnv 16 testOnlySigVerifier testOnlyClaimVerifier)
  check "D09-2c: 0-sorry Qrom128HashOnly theorem under .mathlib.* -> ACCEPT"
    (st4.trie.get (NsName.ofDotString ".mathlib.Data.Nat.add_comm") == some (addrOf "clean-thm"))

  -- D09-3: Rollback & Policy Rollback -> REJECT!
  let policyRollbackEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 5, ops := [], sig := default
  }
  check "D09-3a: Policy rollback (policySeq <= current, CVE-2026-44544) -> REJECT"
    (match applyUpdateEnvelope st4 policyRollbackEnv 17 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.policySeqRollback 5 5) => true | _ => false)

  let notaryPk := mkTestPubKey64 "d09-notary"
  let zoneOwnerPk := mkTestPubKey64 "d09-zone-owner"
  let zoneOwnerKeyAddr := pkToKeyAddr zoneOwnerPk
  let n0Init ← expectOk "notary init" (NotaryState.init notaryPk .slhDsaBlake2b256s)
  let zAid := st4.auth.aid
  let n0 ← expectOk "notary reg" (n0Init.registerZone zAid zoneOwnerPk)
  let notaryAid := n0.notaryAid
  let cp1Req ← signCpLocalIO .slhDsaBlake2b256s zoneOwnerKeyAddr {
    zoneAid := zAid, epochSeq := 1, prevCheckpoint := none,
    genesisStateRoot := addrOf "r1", stateRoot := addrOf "r1",
    finality := .localSelfSigned default
  }
  let (n1, .ok200 cp1Signed) := n0.submitCheckpoint cp1Req testOnlySigVerifier testOnlyNotarySigner
    | throw (IO.userError "notary cp1 failed")
  let cp1Addr ← expectOk "cp1 addr" cp1Signed.address
  let cp2Req ← signCpLocalIO .slhDsaBlake2b256s zoneOwnerKeyAddr {
    zoneAid := zAid, epochSeq := 2, prevCheckpoint := some cp1Addr,
    genesisStateRoot := addrOf "r1", stateRoot := addrOf "r2",
    finality := .localSelfSigned default
  }
  let (n2, .ok200 cp2Signed) := n1.submitCheckpoint cp2Req testOnlySigVerifier testOnlyNotarySigner
    | throw (IO.userError "notary cp2 failed")
  let (_, respRollback) := n2.submitCheckpoint cp1Req testOnlySigVerifier testOnlyNotarySigner
  check "D09-3b: Blind notary rejects rollback epochSeq (1 <= 2) with 409 Conflict + latest EA 07"
    (match respRollback with | .conflict409 latest _ => latest == cp2Signed | _ => false)
  let hwm0 := ClientHwmTable.empty
  let .accepted hwm1 := hwm0.checkAndAdvance cp2Signed testOnlySigVerifier
    | throw (IO.userError "hwm accept cp2 failed")
  check "D09-3c: Client HWM rejects rollback (epochSeq 1 < seen 2)"
    (hwm1.checkAndAdvance cp1Signed testOnlySigVerifier == .rejectedRollback 2 1)

  -- D09-4: Equivocating notary -> VERIFIED FRAUD PROOF!
  let cp2ForkUnsigned : EpochCheckpointV1 := {
    zoneAid := zAid, epochSeq := 2, prevCheckpoint := some cp1Addr,
    genesisStateRoot := addrOf "r1", stateRoot := addrOf "r2-EVIL-FORK",
    finality := .localSelfSigned default
  }
  let cp2ForkDig ← expectOk "fork dig" cp2ForkUnsigned.signingDigest
  let cp2EvilSigned : EpochCheckpointV1 := {
    cp2ForkUnsigned with
    finality := .singleNotary notaryAid (mkTestOnlySig .slhDsaBlake2b256s notaryAid cp2ForkDig)
  }
  let equivOk ← match hwm1.checkAndAdvance cp2EvilSigned testOnlySigVerifier with
    | .equivocationDetected fp =>
      let encOk := match fp.encodeCanonical with
        | .ok bs => isOkEq (EquivocationFraudProof.decodeCanonical bs) fp
        | .error _ => false
      pure (fp.verify testOnlySigVerifier && encOk)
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
  let agCertDig ← expectOk "agCertDig" rawAgentCert.signingDigest
  let agentCert := { rawAgentCert with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey agCertDig }
  let agentCertAddr ← expectOk "agentCertAddr" agentCert.address
  let st4WithCert ← expectOk "reg cert" (st4.registerDeviceCert agentCert)
  let escapeEnv ← signEnvIO .mlDsa87CoSig agentKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "agent7-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6, signerCertAddr? := some agentCertAddr,
    ops := [.bind (NsName.ofDotString ".proj.main.Core") (addrOf "hijack") .revealBlob],
    sig := default
  }
  check "D09-5a: Delegated agent writing outside its E8 21 prefix -> REJECT"
    (match applyUpdateEnvelope st4WithCert escapeEnv 17 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.prefixOutOfScope _ _) => true | _ => false)

  let tombProtectedEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.unbind (NsName.ofDotString ".mathlib.Data.Nat.add_comm")],
    sig := default
  }
  check "D09-5b: Tombstoning a .governanceClawback protected zone -> REJECT"
    (match applyUpdateEnvelope st4WithCert tombProtectedEnv 17 testOnlySigVerifier testOnlyClaimVerifier with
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

  let anonBindEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.bind NsName.anonymous (addrOf "cycle") .revealBlob], sig := default
  }
  check "D09-5d: Cycle-free `.` anonymous root cannot be overwritten via .bind -> REJECT"
    (isErrEq (applyUpdateEnvelope st4 anonBindEnv 17 testOnlySigVerifier testOnlyClaimVerifier)
      .anonymousRootMutationBlocked)

  -- D09-6: Key rotation with KERI pre-rotation + Proof-of-Possession (P2-3)!
  let nextKeyBytes := "d09:next-offline-backup-key".toUTF8
  let nextKeyAddr := pkToKeyAddr nextKeyBytes
  let popDig ← expectOk "popDig"
    (IxNSAuthClaim.rotationPopDigest st4.auth.aid st4.auth.keyEpoch nextKeyAddr (some (addrOf "next2")) 6)
  let validPopSig := mkTestOnlySig .slhDsaBlake2b256s nextKeyAddr popDig

  let badRotEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.rotateKey "attacker-uncommitted-key".toUTF8 .slhDsaBlake2b256s (some (addrOf "next2")) 6 validPopSig],
    sig := default
  }
  check "D09-6a: Key rotation without pre-image of nextKeyDigest -> REJECT"
    (match applyUpdateEnvelope st4 badRotEnv 17 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.preRotationDigestMismatch _ _) => true | _ => false)
  let badRotDowngrade ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.rotateKey nextKeyBytes .mlDsa87CoSig (some (addrOf "next2")) 6 validPopSig],
    sig := default
  }
  check "D09-6a+: KERI key rotation attempting Plane A downgrade to F9 22 lattice -> REJECT"
    (match applyUpdateEnvelope st4 badRotDowngrade 17 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.weakSignatureAlg .mlDsa87CoSig) => true | _ => false)
  let badPopSig := mkTestOnlySig .slhDsaBlake2b256s nextKeyAddr (addrOf "wrong-pop-msg")
  let badPopEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.rotateKey nextKeyBytes .slhDsaBlake2b256s (some (addrOf "next2")) 6 badPopSig],
    sig := default
  }
  check "P2-3: KERI key rotation without valid Proof-of-Possession from newKey -> REJECT"
    (isErrEq (applyUpdateEnvelope st4 badPopEnv 17 testOnlySigVerifier testOnlyClaimVerifier) .invalidSignature)
  let goodRotEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 5,
    citedEpoch := 17, policySeq := 6,
    ops := [.rotateKey nextKeyBytes .slhDsaBlake2b256s (some (addrOf "next2")) 6 validPopSig],
    sig := default
  }
  let st5 ← expectOk "D09 valid rotation"
    (applyUpdateEnvelope st4 goodRotEnv 17 testOnlySigVerifier testOnlyClaimVerifier)
  check "D09-6b: Valid KERI pre-rotation revealing true pre-image + PoP -> ACCEPT & advances keyEpoch"
    (st5.auth.keyEpoch == 2 && st5.auth.nextKeyDigest == some (addrOf "next2"))

  -- D09-7: Expired `validUntil` OR revoked `EA 00` DeviceCertV1 -> REJECT; historical replay -> ACCEPT!
  let expiredEnv ← signEnvIO .mlDsa87CoSig agentKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "agent7-sub", expectedEpochSeq := 5,
    citedEpoch := 51, policySeq := 6, signerCertAddr? := some agentCertAddr,
    ops := [.bind (NsName.ofDotString ".proj.lanes.agent7.wip") (addrOf "wip") .revealBlob],
    sig := default
  }
  check "D09-7a: Expired DeviceCertV1 (currentEpoch 51 > validUntil 50) -> REJECT"
    (match applyUpdateEnvelope st4WithCert expiredEnv 51 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.deviceCertExpired 50 51) => true | _ => false)

  let rawDrl : DeviceRevocationList := {
    ownerAid := st4.auth.aid, revocationEpoch := 1,
    revokedDevices := [{ deviceKeyAddr := agentKey, revokedAtEpoch := 25 }],
    ownerSig := default
  }
  let drlD ← expectOk "drlD" rawDrl.signingDigest
  let signedDrl := { rawDrl with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey drlD }
  let stWithDrl := { st4WithCert with
    drl := some signedDrl
    auth := { st4WithCert.auth with deviceRevocationEpoch := 1 } }
  let postRevEnv ← signEnvIO .mlDsa87CoSig agentKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "agent7-sub", expectedEpochSeq := 5,
    citedEpoch := 25, policySeq := 6, signerCertAddr? := some agentCertAddr,
    ops := [.bind (NsName.ofDotString ".proj.lanes.agent7.late") (addrOf "late") .revealBlob],
    sig := default
  }
  check "D09-7b: Revoked EA 00 DeviceCertV1 at currentEpoch >= revokedAtEpoch (25) -> REJECT"
    ((applyUpdateEnvelope stWithDrl postRevEnv 25 testOnlySigVerifier testOnlyClaimVerifier false).isOk == false)
  let histReplayEnv ← signEnvIO .mlDsa87CoSig agentKey {
    zoneAid := st4.auth.aid, subspaceId := addrOf "agent7-sub", expectedEpochSeq := 5,
    citedEpoch := 20, policySeq := 6, signerCertAddr? := some agentCertAddr,
    ops := [.bind (NsName.ofDotString ".proj.lanes.agent7.hist") (addrOf "hist") .revealBlob],
    sig := default
  }
  check "D09-7c: Historical cited-epoch replay (citedEpoch 20 < revokedAtEpoch 25) -> ACCEPT"
    ((applyUpdateEnvelope stWithDrl histReplayEnv 100 testOnlySigVerifier testOnlyClaimVerifier true).isOk == true)

  let forgedDrl := { rawDrl with ownerSig := mkTestOnlySig .slhDsaBlake2b256s (addrOf "attacker-key") drlD }
  let stForgedDrl := { st4WithCert with drl := some forgedDrl }
  check "D09-7d: Forged EA 01 DRL signature -> REJECT fail-closed"
    (isErrEq (applyUpdateEnvelope stForgedDrl histReplayEnv 100 testOnlySigVerifier testOnlyClaimVerifier true)
      .drlInvalidOwnerSig)

  -- D09-8: Competing @[simp] & equal-priority instances -> FIRST-CLASS CONFLICT!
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

  -- D09-9: Global `ixde rename` -> 0 ConstantV6 B2M16 changes, 0 re-checks, 0 IxCC recompiles!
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
  let renRes ← expectOk "globalRename"
    (globalZeroRecheckRename projEnv (NsName.ofDotString ".helperA") (NsName.ofDotString ".computeA")
      (some (r2, "default")))
  let storeCnt := match renRes.updatedStore? with | some (_, _, c) => c | none => 0
  check "D09-9: Global ixde rename -> 0 ConstantV6 B2M16 changes, 0 re-checks, 0 IxCC recompiles + cascadeRenameOp"
    (renRes.ixonAddressesChanged == 0 && renRes.recheckCount == 0 && renRes.ixccRecompiles == 0 &&
     renRes.updatedEnv.nameMap.map Prod.snd == projEnv.nameMap.map Prod.snd &&
     storeCnt == 2)

/-! ## Section 3: End-to-End Walkthroughs Covering Use Cases 1–6 -/

private def testUseCases1To6 : IO Unit := do
  IO.println "3. End-to-End Walkthroughs (Use Cases 1..6)..."
  let mut ov := LocalOverlay.empty .deepMerge
  for i in [1:9] do
    let laneNm := NsName.ofDotString s!".in.lanes.agent-{i}.draft"
    ov := ov.setBind laneNm (addrOf s!"agent-{i}-proof")
  let selfAid := addrOf "uc1-self-zone"
  let selfTrie ← expectOk "selfTrie"
    (NsTrie.empty.insert (NsName.ofDotString ".self.Main.thm") (addrOf "uc1-main-thm"))
  let selfSnap : ZoneSnapshot := {
    zoneAid := selfAid, epochSeq := 1, rootProofAddr := addrOf "uc1-root-proof", trie := selfTrie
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
  let (gSt, gKey, _) := mkBaseRootZone "uc1-global"
  let badInEnv ← signEnvIO .slhDsaBlake2b256s gKey {
    zoneAid := gSt.auth.aid, subspaceId := addrOf "sub", expectedEpochSeq := 1,
    citedEpoch := 1, policySeq := 2,
    ops := [.bind (NsName.ofDotString ".in.secret.lane") (addrOf "x") .revealBlob], sig := default
  }
  check "UC-1: 8-agent .in.lanes.agent-1..8 overlay resolves locally & .in.* blocked on global zones"
    (uc1Ok && match applyUpdateEnvelope gSt badInEnv 1 testOnlySigVerifier testOnlyClaimVerifier with
              | .error (.reservedLocalPrefixGlobal _) => true | _ => false)

  -- UC-2: Multi-Party Team on Stage-0b Blind `ixde-notary` + 409 Conflict + @[expose]-aware affectedConsumers
  let teamNotaryPk := mkTestPubKey64 "team-notary"
  let projOwnerPk := mkTestPubKey64 "uc2-proj-owner"
  let projOwnerAddr := pkToKeyAddr projOwnerPk
  let projAid := addrOf "uc2-proj-aid"
  let tnInit ← expectOk "tn init" (NotaryState.init teamNotaryPk .slhDsaBlake2b256s)
  let teamNotary ← expectOk "tn reg" (tnInit.registerZone projAid projOwnerPk)
  let ep42Req ← signCpLocalIO .slhDsaBlake2b256s projOwnerAddr {
    zoneAid := projAid, epochSeq := 42, prevCheckpoint := none,
    genesisStateRoot := addrOf "proj-g", stateRoot := addrOf "proj-42",
    finality := .localSelfSigned default
  }
  let (tn1, .ok200 ep42) :=
    teamNotary.submitCheckpoint ep42Req testOnlySigVerifier testOnlyNotarySigner true
    | throw (IO.userError "uc2 ep42 failed")
  let ep42Addr ← expectOk "ep42 addr" ep42.address
  let ep43BobReq ← signCpLocalIO .slhDsaBlake2b256s projOwnerAddr {
    zoneAid := projAid, epochSeq := 43, prevCheckpoint := some ep42Addr,
    genesisStateRoot := addrOf "proj-g", stateRoot := addrOf "proj-43-bob",
    finality := .localSelfSigned default
  }
  let (tn2, .ok200 ep43Bob) := tn1.submitCheckpoint ep43BobReq testOnlySigVerifier testOnlyNotarySigner
    | throw (IO.userError "uc2 bob 43 failed")
  let ep43AliceReq ← signCpLocalIO .slhDsaBlake2b256s projOwnerAddr {
    zoneAid := projAid, epochSeq := 43, prevCheckpoint := some ep42Addr,
    genesisStateRoot := addrOf "proj-g", stateRoot := addrOf "proj-43-alice",
    finality := .localSelfSigned default
  }
  let (_, aliceRaceResp) := tn2.submitCheckpoint ep43AliceReq testOnlySigVerifier testOnlyNotarySigner
  let ep43Addr ← expectOk "ep43 addr" ep43Bob.address
  let ep44Req ← signCpLocalIO .slhDsaBlake2b256s projOwnerAddr {
    zoneAid := projAid, epochSeq := 44, prevCheckpoint := some ep43Addr,
    genesisStateRoot := addrOf "proj-g", stateRoot := addrOf "proj-44-merged",
    finality := .localSelfSigned default
  }
  let (tn3, .ok200 ep44Merged) := tn2.submitCheckpoint ep44Req testOnlySigVerifier testOnlyNotarySigner
    | throw (IO.userError "uc2 merged 44 failed")
  let tnBin ← expectOk "notary encode" tn3.encodeCanonical
  let tnReloadedOk := isOkEq (NotaryState.decodeCanonical tnBin (some testOnlySigVerifier)) tn3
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

  -- UC-3: Multi-Repo Libraries, Diamonds & `ix.lock.ixon` (per-mount scoped `follows`, `P1-6`!)
  let mathlibAid := addrOf "uc3-mathlib-aid"
  let libBAid := addrOf "uc3-libb-aid"
  let addCommAddr := addrOf "uc3-mathlib-add-comm"
  let mathlibTrie ← expectOk "mathlibTrie"
    (NsTrie.empty.insert (NsName.ofDotString ".Data.Nat.add_comm") addCommAddr)
  let mathlibSnap : ZoneSnapshot := {
    zoneAid := mathlibAid, epochSeq := 120, rootProofAddr := addrOf "mathlib-root",
    trie := mathlibTrie
  }
  let libBSnap : ZoneSnapshot := {
    zoneAid := libBAid, epochSeq := 12, rootProofAddr := addrOf "libb-root",
    trie := NsTrie.empty
  }
  let lockFile : IxLockFile := {
    mounts := [
      { petname := NsName.ofDotString ".Mathlib", zoneAid := mathlibAid, epochSeq := 120,
        stateRoot := mathlibTrie.rootAddress,
        fetchLocators := ["https://arg.mn/ixns/mathlib"] },
      -- Scoped per-mount Nix `follows`: `.LibB` redirects ONLY its own `.LibB.Mathlib` -> `.Mathlib`!
      { petname := NsName.ofDotString ".LibB", zoneAid := libBAid, epochSeq := 12,
        stateRoot := NsTrie.empty.rootAddress,
        follows := [(NsName.ofDotString ".LibB.Mathlib", NsName.ofDotString ".Mathlib")] }
    ]
  }
  let lockBytes ← expectOk "lock enc" lockFile.encodeCanonical
  let lockRoundtrip := isOkEq (IxLockFile.decodeCanonical lockBytes) lockFile
  let uc3Ctx : ResolverContext := {
    rootZoneAid := selfAid, activeZoneAid := selfAid,
    zones := [(selfAid, selfSnap), (mathlibAid, mathlibSnap), (libBAid, libBSnap)],
    lockFile, citedEpoch := 120
  }
  let uc3Resolved := resolveName uc3Ctx (NsName.ofDotString ".LibB.Mathlib.Data.Nat.add_comm")
  check "UC-3: ix.lock.ixon binary roundtrip + scoped Nix follows diamond unification resolves pinned Mathlib"
    (lockRoundtrip && match uc3Resolved with
     | .ok b => b.viaLockMount && b.proofAddr == addCommAddr && b.sourceZoneAid == mathlibAid
     | .error _ => false)

  -- UC-4 & UC-5: Cross-Org Federation + Global Valus DNS + Credible Exit + Projections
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

  let aliceLaneTrie ← expectOk "aliceTrie"
    (NsTrie.empty.insert (NsName.ofDotString ".draft") aliceDraftAddr)
  let ixRepoTrie ← expectOk "ixRepoTrie"
    (NsTrie.empty.insert (NsName.ofDotString ".Kernel.sound") kernelSoundAddr)
  let argTrie ← expectOk "argTrie"
    (NsTrie.empty.insert (NsName.ofDotString ".bin.ixcc") ixccBinAddr)

  let aliceLaneSnap : ZoneSnapshot := {
    zoneAid := aliceLaneAid, epochSeq := 7, rootProofAddr := addrOf "alice-root",
    trie := aliceLaneTrie
  }
  let ixRepoSnap : ZoneSnapshot := {
    zoneAid := ixRepoAid, epochSeq := 42, rootProofAddr := addrOf "ix-repo-root",
    trie := ixRepoTrie,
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
    zoneAid := argAid, epochSeq := 5, rootProofAddr := addrOf "arg-root", trie := argTrie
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
     (match projectPosixPath (NsName.ofDotString ".self.alicesmith.docs.README") with
      | .ok p => p == "/ixns/self/alicesmith/docs/README" | .error _ => false) &&
     (match projectHttpsUrl "arg.mn" (NsName.ofDotString ".mathlib.Data.Nat.add_comm") with
      | .ok u => u == "https://arg.mn/ixns/mathlib/Data/Nat/add_comm" | .error _ => false))

  -- UC-6: Order-independent EnvHash invariance check (with frozen RFC 7693 DomainTag, `P2-4`)
  let e1 : FrozenEnvInputs := {
    nameMap := [(NsName.ofDotString ".B", addrOf "b"), (NsName.ofDotString ".A", addrOf "a")],
    scopedOpenSets := [NsName.ofDotString ".S2", NsName.ofDotString ".S1"]
  }
  let e2 : FrozenEnvInputs := {
    nameMap := [(NsName.ofDotString ".A", addrOf "a"), (NsName.ofDotString ".B", addrOf "b")],
    scopedOpenSets := [NsName.ofDotString ".S1", NsName.ofDotString ".S2"]
  }
  let h1 ← expectOk "envHash e1" (computeEnvHash e1)
  let h2 ← expectOk "envHash e2" (computeEnvHash e2)
  check "UC-6: Canonical EnvHash is strictly order-independent across tables" (h1 == h2)

/-! ## Section 4: Canonical Golden Byte Parity Fixture -/

private def testRustGoldenParity : IO Unit := do
  IO.println "4. Canonical Golden Byte Parity Fixture..."
  let segStr := NameSegment.str "mathlib"
  let segNum := NameSegment.num 42
  let nm1 := NsName.mk [.str "mathlib", .str "Data", .num 42]
  let nm2 := NsName.mk [.str "google", .str "ix"]
  let nm3 := NsName.mk [.str "self", .str "alice"]
  let nmMissing := NsName.mk [.str "org", .str "missing"]

  let v1 := Address.b2m16Pure "ixns-golden-val-1".toUTF8
  let v2 := Address.b2m16Pure "ixns-golden-val-2".toUTF8
  let v3 := Address.b2m16Pure "ixns-golden-val-3".toUTF8

  let trie ← expectOk "golden trie" (do
    let t ← NsTrie.empty.insert nm1 v1
    let t ← t.insert nm2 v2
    t.insert nm3 v3)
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
    version := 0x0006, chainId := 7, zoneAid := zoneAid, epochSeq := 42,
    prevCheckpoint := some (Address.b2m16Pure "ixns-golden-prev-cp".toUTF8),
    genesisStateRoot := trie.rootAddress, stateRoot := trie.rootAddress,
    envRoot := some envRoot, marginRoot := none, milestoneProofAddr := none,
    starkVkDigest := none, marginProof513 := none,
    finality := .localSelfSigned fixedSig
  }
  let cpLocal := baseCp
  let cpNotary := { baseCp with finality := .singleNotary notaryAid fixedSig }
  let quorumSigs : List ByteArray :=
    [ByteArray.mk #[0xAA, 0xBB], ByteArray.mk #[0xCC, 0xDD, 0xEE]]
  let cpQuorum := { baseCp with finality := .witnessQuorum quorumId 0x0000_0000_0000_0005 quorumSigs }
  let cpValus := { baseCp with finality := .valusCrossTrust valusId rootProof 10 15 forcedAcc }

  let wireLocal ← expectOk "enc local" cpLocal.encodeCanonical
  let wireNotary ← expectOk "enc notary" cpNotary.encodeCanonical
  let wireQuorum ← expectOk "enc quorum" cpQuorum.encodeCanonical
  let wireValus ← expectOk "enc valus" cpValus.encodeCanonical
  let segStrK ← expectOk "segStrK" segStr.hashKey
  let segNumK ← expectOk "segNumK" segNum.hashKey
  let nm1K ← expectOk "nm1K" nm1.hashKey
  let cpLocalDig ← expectOk "cpLocalDig" cpLocal.signingDigest

  check "Golden segStrKey / segNumKey / nm1Key / hcbptRoot exact canonical vectors"
    (segStrK.toHex ==
       "8d6511e87a3169fa313eaac66d3e7c1528596fb7ac525750e740cca2cbded2eedb06fd9b347a56a6337a6f0b2f21c0ef8d1ab8f5517b52da5fe0d5d2e950eb3e" &&
     segNumK.toHex ==
       "652bd081b90784c9d58b10408644c6d04a6f2e8b5eeacc354ae28fb2ee8f3195c5e6ee9b7d61f06d3c209720831b1033792620eb205e428a4ada1ed5beafb93b" &&
     nm1K.toHex ==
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
    (hexOfAddr cpLocalDig ==
       "708d79c1efc61fe8d1f2629b3ee662d5a0b9c3d6b06344a877e71a79e0c08e5f9923fb06fc03d48d9db77f78019b069cbe2aa944feb8b9a5d3e3f453fa8bd28c" &&
     hexOfAddr (Address.b2m16Pure wireLocal) ==
       "522598559f328790281a30eff26259664ed2fcabc3a51f95877b457b49a8d84d9486ad357c9f690011c812d26bf48893c2d84635c037aa9691b30000f8f8bcba" &&
     hexOfAddr (Address.b2m16Pure wireNotary) ==
       "3ae37c0acd131c5ecbb76cae1cd071746c7ed69e439969ded86f9c409d950f5cf8afccda6f73d655d6b027e1c60790889339e0fb98019f86b21c04379e921e63" &&
     hexOfAddr (Address.b2m16Pure wireQuorum) ==
       "97e90fe8e5c247db8ea3fc39ffff22b0fbde150a966244afd70b2ab347b325eebe42635bd2629d511b406273b9d9ddec664c9e6ce84d281e08249c175b0cd2c1" &&
     hexOfAddr (Address.b2m16Pure wireValus) ==
       "62ba324103f1f778911a522dd442b1660adc823ef1087d3dec49c2b7b80983354bf5372ed9b2a8f315fa5f7e815734d7395df4a8f3b0069055c0af34f9ac3302")
  check "Golden EA 07 localSelfSigned / singleNotary / witnessQuorum / valusCrossTrust roundtrips"
    (isOkEq (EpochCheckpointV1.decodeCanonical wireLocal) cpLocal &&
     isOkEq (EpochCheckpointV1.decodeCanonical wireNotary) cpNotary &&
     isOkEq (EpochCheckpointV1.decodeCanonical wireQuorum) cpQuorum &&
     isOkEq (EpochCheckpointV1.decodeCanonical wireValus) cpValus)

/-! ## Section 5: Adversarial Security Regressions (P0-1, P0-2, P1-2..P1-8, P2-1..P2-5) -/

private def testAdversarialP0P1P2Regressions : IO Unit := do
  IO.println "5. Adversarial Security Regressions (P0-1, P0-2, P1-2..P1-8, P2-1..P2-5)..."

  -- === P0-1: Real PQ Crypto (`F9 20` BlackQuartz SLH-DSA-BLAKE2b-256s & `F9 22` ML-DSA-87) + 0600 keyfile ===
  let mlEntropy ← expectOk "csprng 32" (← readOsCsprngBytes 32)
  let mlKp ← expectOk "ml-dsa-87 keygen" (pqKeygenFromEntropy .mlDsa87CoSig mlEntropy)
  let mlRand ← expectOk "csprng rand" (← readOsCsprngBytes 32)
  let msgDig := addrOf "real-pq-message-digest"
  let mlSig ← expectOk "ml-dsa-87 sign" (pqSignWithEntropy mlKp msgDig mlRand)
  let mlVer := mkPqSigVerifier fun a => if a == mlKp.keyAddr then some mlKp.pk else none
  let mlSigTampered := mlSig.sigBytes.set! 12 (mlSig.sigBytes[12]! ^^^ 0x01)
  check "P0-1a: Real FIPS 204 ML-DSA-87 (F9 22) CSPRNG keygen/sign/verify + 1-bit tamper rejection"
    (mlVer .mlDsa87CoSig mlKp.keyAddr msgDig mlSig.sigBytes &&
     !mlVer .mlDsa87CoSig mlKp.keyAddr msgDig mlSigTampered &&
     !mlVer .mlDsa87CoSig mlKp.keyAddr (addrOf "other-msg") mlSig.sigBytes &&
     !failClosedSigVerifier .mlDsa87CoSig mlKp.keyAddr msgDig mlSig.sigBytes)

  -- Real `F9 20` BlackQuartz (`SLH-DSA-BLAKE2b-256s`) CSPRNG keygen + hedged sign + verify + 0600 keyfile!
  let bqEntropy ← expectOk "csprng 96" (← readOsCsprngBytes 96)
  let bqKp ← expectOk "blackquartz keygen" (pqKeygenFromEntropy .slhDsaBlake2b256s bqEntropy)
  let bqRand ← expectOk "csprng bq rand" (← readOsCsprngBytes 32)
  let bqSig ← expectOk "blackquartz sign" (pqSignWithEntropy bqKp msgDig bqRand)
  let bqVer := mkPqSigVerifier fun a => if a == bqKp.keyAddr then some bqKp.pk else none
  let bqTampered := bqSig.sigBytes.set! 100 (bqSig.sigBytes[100]! ^^^ 0x01)
  check "P0-1b: Real F9 20 BlackQuartz (SLH-DSA-BLAKE2b-256s) keygen/sign/verify + 1-bit tamper rejection"
    (bqSig.sigBytes.size == Cryptix.BlackQuartz.sigBytes &&
     bqVer .slhDsaBlake2b256s bqKp.keyAddr msgDig bqSig.sigBytes &&
     !bqVer .slhDsaBlake2b256s bqKp.keyAddr msgDig bqTampered &&
     !bqVer .slhDsaBlake2b256s bqKp.keyAddr (addrOf "forged") bqSig.sigBytes &&
     !(NotaryState.init ByteArray.empty .slhDsaBlake2b256s).isOk)

  -- 0600 keyfile permission enforcement + loose 0644 rejection!
  let nanos ← IO.monoNanosNow
  let tmpDir : System.FilePath := s!"/tmp/ixns-p01-test-{nanos}"
  IO.FS.createDirAll tmpDir
  let keyPath := tmpDir / "notary.key"
  let _ ← expectOk "save key 0600" (← saveNotaryKeyFile0600 keyPath bqKp)
  let loadedKp ← expectOk "load key 0600" (← loadNotaryKeyFile keyPath)
  check "P0-1c: 0600 notary secret key file roundtrips & refuses overwrite"
    (loadedKp == bqKp && !(← saveNotaryKeyFile0600 keyPath bqKp).isOk)
  let _ ← IO.Process.output { cmd := "chmod", args := #["0644", keyPath.toString] }
  check "P0-1d: loadNotaryKeyFile fails closed on loose 0644 key permissions"
    (!(← loadNotaryKeyFile keyPath).isOk)

  -- === P0-2: Trusted `currentEpoch` defeats attacker-chosen `env.citedEpoch` & backdated clawback ===
  let (stP02, rootKey, govAid) := mkBaseRootZone "p02"
  let devKey := addrOf "p02-compromised-device"
  let devCertRaw : DeviceCertV1 := {
    ownerAid := stP02.auth.aid, deviceKeyAddr := devKey, deviceSigAlg := .mlDsa87CoSig,
    subspaceId := addrOf "p02-sub", issuedAtEpoch := 1, validUntil := 100,
    minRevocationEpoch := 0, allowedPrefix := NsName.ofDotString ".dev.lane",
    ownerSig := default
  }
  let devCertDig ← expectOk "p02 dc dig" devCertRaw.signingDigest
  let devCert := { devCertRaw with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey devCertDig }
  let devCertAddr ← expectOk "p02 dc addr" devCert.address
  let drlRaw : DeviceRevocationList := {
    ownerAid := stP02.auth.aid, revocationEpoch := 0,
    revokedDevices := [{ deviceKeyAddr := devKey, revokedAtEpoch := 50 }],
    ownerSig := default
  }
  let drlD ← expectOk "p02 drl dig" drlRaw.signingDigest
  let drlSigned := { drlRaw with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey drlD }
  let stP02Ready ← expectOk "p02 reg cert" (stP02.registerDeviceCert devCert)
  let stP02Live := { stP02Ready with drl := some drlSigned, epochSeq := 500 }

  -- Attack 1: Attacker cites `citedEpoch := 10` on live zone at `currentEpoch = 500`!
  let citedEpochSpoofEnv ← signEnvIO .mlDsa87CoSig devKey {
    zoneAid := stP02Live.auth.aid, subspaceId := addrOf "p02-sub", expectedEpochSeq := 500,
    citedEpoch := 10, policySeq := 2, signerCertAddr? := some devCertAddr,
    ops := [.bind (NsName.ofDotString ".dev.lane.evil") (addrOf "evil") .revealBlob], sig := default
  }
  check "P0-2a: Live applyUpdateEnvelope rejects backdated env.citedEpoch=10 at currentEpoch=500"
    (match applyUpdateEnvelope stP02Live citedEpochSpoofEnv 500 testOnlySigVerifier testOnlyClaimVerifier false 0 with
     | .error (.citedEpochOutOfWindow 500 10) => true | _ => false)
  check "P0-2b: Even with wide skew window, live verifyDeviceCertAtEpoch checks currentEpoch=500 (expired/revoked!)"
    (match applyUpdateEnvelope stP02Live citedEpochSpoofEnv 500 testOnlySigVerifier testOnlyClaimVerifier false 1000 with
     | .error (.deviceCertExpired 100 500) => true | _ => false)
  -- Also check non-expired cert (`validUntil = 1000`) revoked at epoch 50: at `currentEpoch = 80`, citing `10` STILL fails!
  let longCertRaw := { devCertRaw with validUntil := 1000 }
  let longCertDig ← expectOk "longCertDig" longCertRaw.signingDigest
  let longCert := { longCertRaw with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey longCertDig }
  let longCertAddr ← expectOk "longCertAddr" longCert.address
  let stP02Drl ← expectOk "reg long" (stP02Live.registerDeviceCert longCert)
  let spoofDrlEnv ← signEnvIO .mlDsa87CoSig devKey {
    zoneAid := stP02Drl.auth.aid, subspaceId := addrOf "p02-sub", expectedEpochSeq := 500,
    citedEpoch := 10, policySeq := 2, signerCertAddr? := some longCertAddr,
    ops := [.bind (NsName.ofDotString ".dev.lane.evil") (addrOf "evil") .revealBlob], sig := default
  }
  check "P0-2c: Live DRL revocation enforced against currentEpoch=80 even with wide skew & citedEpoch=10"
    (match applyUpdateEnvelope stP02Drl spoofDrlEnv 80 testOnlySigVerifier testOnlyClaimVerifier false 1000 with
     | .error (.deviceCertRevoked 50 80) => true | _ => false)

  -- Attack 2: Backdated PendingClawback (`noticeEpoch := 0, executeAfterEpoch := 10`) at `currentEpoch = 100`!
  let cbDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".google", parentAid := stP02.auth.aid,
    delegateAid := addrOf "g-aid", subspaceId := addrOf "g-sub", policySeq := 2, validFrom := 1,
    covenant := { governanceMode := .governanceClawback 10 }
  }
  let stWithCb := stP02.upsertDelegation cbDel
  let backdatedRaw : PendingClawback := {
    targetPrefix := NsName.ofDotString ".google", noticeEpoch := 0, executeAfterEpoch := 10,
    justificationHash := addrOf "fake", newDelegateAid := some (addrOf "steal"),
    governanceQuorumAid := govAid, quorumSig := default
  }
  let bdDig ← expectOk "bdDig" backdatedRaw.noticeSigningDigest
  let backdatedNotice := { backdatedRaw with quorumSig := mkTestOnlySig .slhDsaBlake2b256s govAid bdDig }
  let backdatedEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stWithCb.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 100, policySeq := 3,
    ops := [.initiateClawback (NsName.ofDotString ".google") backdatedNotice], sig := default
  }
  check "P0-2d: Backdated .governanceClawback notice (noticeEpoch=0 < currentEpoch=100) -> REJECT!"
    (match applyUpdateEnvelope stWithCb backdatedEnv 100 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.clawbackBackdatedNotice 100 0) => true | _ => false)

  -- Attack 3: Expired parent delegation rejected by `validateDelegationWrite` on delegation mutation!
  let expParentDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".org", parentAid := stP02.auth.aid,
    delegateAid := stP02.auth.aid, subspaceId := addrOf "org-sub", policySeq := 2,
    validFrom := 1, validUntil := some 10,
    covenant := { governanceMode := .parentRevocable }
  }
  let stWithExpParent := stP02.upsertDelegation expParentDel
  let childUnderExp : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".org.sub", parentAid := stP02.auth.aid,
    delegateAid := addrOf "sub-aid", subspaceId := addrOf "sub-s", policySeq := 3,
    validFrom := 20, covenant := { governanceMode := .parentRevocable }
  }
  let childUnderExpEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stWithExpParent.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 20, policySeq := 3, ops := [.setDelegation childUnderExp], sig := default
  }
  check "P0-2e: validateDelegationWrite rejects sub-delegation under expired ancestor (20 > 10)"
    (match applyUpdateEnvelope stWithExpParent childUnderExpEnv 20 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.delegationExpired 10 20) => true | _ => false)

  -- === P1-2: DeviceCert delegation hijack, `.rename` protected child, monotonic `revokedAtEpoch`, descendants, `claimKind` ===
  let devIrrevDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".dev.lane.hijack", parentAid := stP02.auth.aid,
    delegateAid := devKey, subspaceId := addrOf "p02-sub", policySeq := 2,
    validFrom := 1, covenant := { governanceMode := .irrevocable }
  }
  let devHijackEnv ← signEnvIO .mlDsa87CoSig devKey {
    zoneAid := stP02Ready.auth.aid, subspaceId := addrOf "p02-sub", expectedEpochSeq := 1,
    citedEpoch := 10, policySeq := 2, signerCertAddr? := some devCertAddr,
    ops := [.setDelegation devIrrevDel], sig := default
  }
  check "P1-2a: DeviceCertV1 CANNOT create .irrevocable delegation (requires isRootSigner!)"
    (match applyUpdateEnvelope stP02Ready devHijackEnv 10 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.unauthorizedSigner _) => true | _ => false)

  let stRen0 := stWithCb
  let renSeedEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stRen0.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 10, policySeq := 2,
    ops := [.bind (NsName.ofDotString ".tmp") (addrOf "evil-blob") .revealBlob], sig := default
  }
  let stRen1 ← expectOk "renSeed"
    (applyUpdateEnvelope stRen0 renSeedEnv 10 testOnlySigVerifier testOnlyClaimVerifier)
  let renSpoofEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stRen1.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 2,
    citedEpoch := 10, policySeq := 3,
    ops := [.rename (NsName.ofDotString ".tmp") (NsName.ofDotString ".google.evil.spoof")], sig := default
  }
  check "P1-2b: .rename into protected child .google.evil.spoof -> REJECT!"
    (match applyUpdateEnvelope stRen1 renSpoofEnv 10 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.unilateralClawbackBlocked _) => true | _ => false)

  -- P1-1: Root hot sequencer CANNOT shadow a protected delegated zone via longer-prefix `.setDelegation`!
  let shadowCbDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".google.evil", parentAid := stRen0.auth.aid,
    delegateAid := addrOf "attacker-shadow-aid", subspaceId := addrOf "attacker-sub",
    policySeq := 2, validFrom := 1,
    covenant := { governanceMode := .parentRevocable, subtreePredicate := .any }
  }
  let shadowCbEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stRen0.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 10, policySeq := 2,
    ops := [.setDelegation shadowCbDel], sig := default
  }
  check "P1-1a: .setDelegation .google.evil under .governanceClawback .google -> REJECT (blocks shadowing!)"
    (match applyUpdateEnvelope stRen0 shadowCbEnv 10 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.unilateralClawbackBlocked pfx) => pfx == NsName.ofDotString ".google"
     | _ => false)

  let irrevParentDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".crypto", parentAid := stP02.auth.aid,
    delegateAid := addrOf "crypto-sovereign-aid", subspaceId := addrOf "crypto-sub",
    policySeq := 2, validFrom := 1,
    covenant := { governanceMode := .irrevocable, allowSubDelegation := true, subtreePredicate := .any }
  }
  let stWithIrrev := stP02.upsertDelegation irrevParentDel
  let shadowIrrevDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".crypto.evil", parentAid := stWithIrrev.auth.aid,
    delegateAid := addrOf "attacker-shadow-aid", subspaceId := addrOf "attacker-sub",
    policySeq := 3, validFrom := 1,
    covenant := { governanceMode := .parentRevocable, subtreePredicate := .any }
  }
  let shadowIrrevEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stWithIrrev.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 10, policySeq := 3,
    ops := [.setDelegation shadowIrrevDel], sig := default
  }
  check "P1-1b: .setDelegation .crypto.evil under .irrevocable .crypto -> REJECT (blocks shadowing!)"
    (match applyUpdateEnvelope stWithIrrev shadowIrrevEnv 10 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.irrevocableOverwriteBlocked pfx) => pfx == NsName.ofDotString ".crypto"
     | _ => false)

  -- Monotonic `revokedAtEpoch`: cannot push 10 -> 9999!
  let revDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".team.alice", parentAid := stP02.auth.aid,
    delegateAid := addrOf "a-aid", subspaceId := addrOf "a-sub", policySeq := 2,
    validFrom := 1, revokedAtEpoch := some 10,
    covenant := { governanceMode := .parentRevocable }
  }
  let stWithRev := stP02.upsertDelegation revDel
  let pushRevEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stWithRev.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 15, policySeq := 3,
    ops := [.revokeDelegation (NsName.ofDotString ".team.alice") 9999 3], sig := default
  }
  check "P1-2c: .revokeDelegation cannot push revokedAtEpoch forward (10 -> 9999)!"
    (match applyUpdateEnvelope stWithRev pushRevEnv 15 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.revocationEpochMovedForward 10 9999) => true | _ => false)

  -- Existing descendant check on `.setDelegation`!
  let existingChildDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".strict.sub", parentAid := stP02.auth.aid,
    delegateAid := addrOf "sub-a", subspaceId := addrOf "sub-s", policySeq := 2,
    validFrom := 1, covenant := { governanceMode := .parentRevocable, subtreePredicate := .any }
  }
  let stWithDesc := stP02.upsertDelegation existingChildDel
  let tightenParentDel : IxNSDelegationClaim := {
    prefix_ := NsName.ofDotString ".strict", parentAid := stP02.auth.aid,
    delegateAid := stP02.auth.aid, subspaceId := addrOf "p-s", policySeq := 3,
    validFrom := 1,
    covenant := { governanceMode := .parentRevocable,
                  subtreePredicate := .requireCheck true true .qrom128HashOnly }
  }
  let tightenParentEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stWithDesc.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 10, policySeq := 3, ops := [.setDelegation tightenParentDel], sig := default
  }
  check "P1-2d: .setDelegation checks existing descendants & rejects inconsistent predicate tightening"
    (match applyUpdateEnvelope stWithDesc tightenParentEnv 10 testOnlySigVerifier testOnlyClaimVerifier with
     | .error (.subtreePredicateWeakened _ _) => true | _ => false)

  -- Unverified self-reported `claimKind` rejected fail-closed!
  let fakeProofBytes := (Ix.TagRegistry.encodeHeader .revealProof IxVersion.current) ++ "sorry".toUTF8
  let fakeProofAddr := Address.b2m16Pure fakeProofBytes
  let realStoreClaimVer := verifyClaimKindFromObjectStore fun a =>
    if a == fakeProofAddr then some fakeProofBytes else none
  let spoofClaimEnv ← signEnvIO .slhDsaBlake2b256s rootKey {
    zoneAid := stP02.auth.aid, subspaceId := addrOf "root-sub", expectedEpochSeq := 1,
    citedEpoch := 10, policySeq := 2,
    ops := [.bind (NsName.ofDotString ".mathlib.FakeThm") fakeProofAddr
              (.checkClaim true true .qrom128HashOnly)],
    sig := default
  }
  check "P1-2e: .bind rejects self-reported .checkClaim when object store holds .revealProof!"
    (match applyUpdateEnvelope stP02 spoofClaimEnv 10 testOnlySigVerifier realStoreClaimVer with
     | .error (.unverifiedClaimKind _ _) => true | _ => false)

  -- === P1-3: ClientHwmTable pins notaryAid & prevCheckpoint hash-chain on epochSeq > prev.seenEpoch ===
  let goodNotaryAid := addrOf "p13-good-notary"
  let rogueNotaryAid := addrOf "p13-rogue-notary"
  let z13 := addrOf "p13-zone"
  let cp13_1Raw : EpochCheckpointV1 := {
    zoneAid := z13, epochSeq := 1, prevCheckpoint := none,
    genesisStateRoot := addrOf "g13", stateRoot := addrOf "r13-1",
    finality := .localSelfSigned default
  }
  let cp13_1Dig ← expectOk "cp13_1 dig" cp13_1Raw.signingDigest
  let cp13_1 := { cp13_1Raw with
    finality := .singleNotary goodNotaryAid (mkTestOnlySig .slhDsaBlake2b256s goodNotaryAid cp13_1Dig) }
  let cp13_1Addr ← expectOk "cp13_1 addr" cp13_1.address
  let .accepted hwm13 := ClientHwmTable.empty.checkAndAdvance cp13_1 testOnlySigVerifier
    | throw (IO.userError "hwm13 init failed")

  let cp13RogueRaw : EpochCheckpointV1 := {
    zoneAid := z13, epochSeq := 2, prevCheckpoint := some cp13_1Addr,
    genesisStateRoot := addrOf "g13", stateRoot := addrOf "r13-rogue",
    finality := .localSelfSigned default
  }
  let cp13RogueDig ← expectOk "cp13Rogue dig" cp13RogueRaw.signingDigest
  let cp13Rogue := { cp13RogueRaw with
    finality := .singleNotary rogueNotaryAid (mkTestOnlySig .slhDsaBlake2b256s rogueNotaryAid cp13RogueDig) }
  check "P1-3a: ClientHwmTable rejects rogue sovereign notary on epochSeq > prev.seenEpoch!"
    (hwm13.checkAndAdvance cp13Rogue testOnlySigVerifier == .rejectedUntrustedNotary goodNotaryAid rogueNotaryAid)

  let cp13BrokenRaw : EpochCheckpointV1 := {
    zoneAid := z13, epochSeq := 2, prevCheckpoint := some (addrOf "wrong-prev-hash"),
    genesisStateRoot := addrOf "g13", stateRoot := addrOf "r13-2",
    finality := .localSelfSigned default
  }
  let cp13BrokenDig ← expectOk "cp13Broken dig" cp13BrokenRaw.signingDigest
  let cp13Broken := { cp13BrokenRaw with
    finality := .singleNotary goodNotaryAid (mkTestOnlySig .slhDsaBlake2b256s goodNotaryAid cp13BrokenDig) }
  check "P1-3b: ClientHwmTable rejects mismatched prevCheckpoint hash-chain link on epochSeq + 1!"
    (match hwm13.checkAndAdvance cp13Broken testOnlySigVerifier with
     | .rejectedBrokenChain _ => true | _ => false)

  -- === P1-4 & P2-2: Unauthenticated submit hijack blocked, genesis == 1, decodeCanonical cross-checks, atomic save ===
  let n14Init ← expectOk "n14 init" (NotaryState.init (mkTestPubKey64 "n14") .slhDsaBlake2b256s)
  let unauthCp ← signCpLocalIO .slhDsaBlake2b256s (addrOf "attacker-owner") {
    zoneAid := addrOf "victim-zone", epochSeq := 1, prevCheckpoint := none,
    genesisStateRoot := addrOf "g", stateRoot := addrOf "r", finality := .localSelfSigned default
  }
  let (_, unauthResp) := n14Init.submitCheckpoint unauthCp testOnlySigVerifier testOnlyNotarySigner
  check "P1-4a: Blind notary refuses unauthenticated first-writer zoneAid hijack (.rejected400)!"
    (match unauthResp with | .rejected400 _ => true | _ => false)

  let z14Pk := mkTestPubKey64 "z14-owner"
  let n14Reg ← expectOk "n14 reg" (n14Init.registerZone (addrOf "z14") z14Pk)
  let badGenSeqCp ← signCpLocalIO .slhDsaBlake2b256s (pkToKeyAddr z14Pk) {
    zoneAid := addrOf "z14", epochSeq := 1000, prevCheckpoint := none,
    genesisStateRoot := addrOf "g", stateRoot := addrOf "r", finality := .localSelfSigned default
  }
  let (_, badGenResp) := n14Reg.submitCheckpoint badGenSeqCp testOnlySigVerifier testOnlyNotarySigner
  check "P2-2: Blind notary rejects genesis epochSeq != 1 by default"
    (match badGenResp with | .rejected400 _ => true | _ => false)

  let okGenCp ← signCpLocalIO .slhDsaBlake2b256s (pkToKeyAddr z14Pk) {
    zoneAid := addrOf "z14", epochSeq := 1, prevCheckpoint := none,
    genesisStateRoot := addrOf "g", stateRoot := addrOf "r", finality := .localSelfSigned default
  }
  let (n14Good, .ok200 okGenSigned) := n14Reg.submitCheckpoint okGenCp testOnlySigVerifier testOnlyNotarySigner
    | throw (IO.userError "n14 okGen failed")
  let okGenAddr ← expectOk "okGenAddr" okGenSigned.address
  -- Tampered NotaryState with duplicate zoneAid row OR forged latestCheckpointAddr fails decodeCanonical!
  let dupRowSt := { n14Good with rows := n14Good.rows ++ n14Good.rows }
  let dupRowBytes ← expectOk "dupRow enc" dupRowSt.encodeCanonical
  let forgedAddrSt := { n14Good with
    rows := [{ zoneAid := addrOf "z14", latestEpochSeq := 1,
               latestCheckpointAddr := addrOf "forged-cp-addr", latestCheckpoint := okGenSigned }] }
  let forgedAddrBytes ← expectOk "forgedAddr enc" forgedAddrSt.encodeCanonical
  let dbPath := tmpDir / "notary.db"
  let _ ← expectOk "atomic save" (← saveNotaryState dbPath n14Good)
  let reloadedN14 ← expectOk "reload" (← loadNotaryState dbPath (some testOnlySigVerifier))
  check "P1-4b: decodeCanonical rejects duplicate zoneAid & forged checkpointAddr; atomic save roundtrips"
    (!(NotaryState.decodeCanonical dupRowBytes (some testOnlySigVerifier)).isOk &&
     !(NotaryState.decodeCanonical forgedAddrBytes (some testOnlySigVerifier)).isOk &&
     reloadedN14 == n14Good && okGenAddr == reloadedN14.rows.head!.latestCheckpointAddr)

  -- === P2-3: Real PQ signature verification on NotaryState DB load (`decodeCanonical` default `realVerifier`) ===
  let nRealInit ← expectOk "nReal init" (NotaryState.init bqKp.pk .slhDsaBlake2b256s)
  let nRealReg ← expectOk "nReal reg" (nRealInit.registerZone (addrOf "z-real") bqKp.pk)
  let realCpRaw : EpochCheckpointV1 := {
    zoneAid := addrOf "z-real", epochSeq := 1, prevCheckpoint := none,
    genesisStateRoot := addrOf "g-real", stateRoot := addrOf "r-real",
    finality := .localSelfSigned default
  }
  let realCpDig ← expectOk "realCpDig" realCpRaw.signingDigest
  let realZoneRand ← expectOk "realZoneRand" (← readOsCsprngBytes 32)
  let realZoneSig ← expectOk "realZoneSig" (pqSignWithEntropy bqKp realCpDig realZoneRand)
  let realCpProposed := { realCpRaw with finality := .localSelfSigned realZoneSig }
  let realNotaryRand ← expectOk "realNotaryRand" (← readOsCsprngBytes 32)
  let realSigner : NotarySigner := fun _ _ dig => pqSignWithEntropy bqKp dig realNotaryRand
  let (nRealSigned, .ok200 realCpNotarized) :=
    nRealReg.submitCheckpoint realCpProposed nRealReg.realVerifier realSigner
    | throw (IO.userError "P2-3 real notary submit failed")
  let realDbPath := tmpDir / "notary-real-pq.db"
  let _ ← expectOk "save real PQ db" (← saveNotaryState realDbPath nRealSigned)
  let realReloaded ← expectOk "load real PQ db (default realVerifier)" (← loadNotaryState realDbPath)
  -- Forge a 1-bit flipped signature inside stored row (even with recomputed latestCheckpointAddr!) -> MUST FAIL on load!
  let badCpNotarized := match realCpNotarized.finality with
    | .singleNotary nAid sig =>
      let badSig := { sig with sigBytes := sig.sigBytes.set! 10 (sig.sigBytes[10]! ^^^ 0x01) }
      { realCpNotarized with finality := .singleNotary nAid badSig }
    | other => { realCpNotarized with finality := other }
  let badCpAddr ← expectOk "badCpAddr" badCpNotarized.address
  let forgedSigState := { nRealSigned with
    rows := [{ zoneAid := addrOf "z-real", latestEpochSeq := 1,
               latestCheckpointAddr := badCpAddr, latestCheckpoint := badCpNotarized }] }
  let forgedSigBytes ← expectOk "forgedSigState enc" forgedSigState.encodeCanonical
  check "P2-3: NotaryState load verifies real PQ row signatures by default & rejects 1-bit tampered row sig"
    (realReloaded == nRealSigned && !(NotaryState.decodeCanonical forgedSigBytes).isOk)

  -- === P1-5: DRL.revokedAt? takes MINIMUM epoch; wrong drl.ownerAid & signerKeyAddr fail closed ===
  let multiDrlRaw : DeviceRevocationList := {
    ownerAid := stP02.auth.aid, revocationEpoch := 1,
    revokedDevices := [
      { deviceKeyAddr := devKey, revokedAtEpoch := 50 },
      { deviceKeyAddr := devKey, revokedAtEpoch := 10 }
    ],
    ownerSig := default
  }
  let multiDrlDig ← expectOk "multiDrlDig" multiDrlRaw.signingDigest
  let multiDrl := { multiDrlRaw with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey multiDrlDig }
  let wrongZoneDrlRaw := { multiDrlRaw with ownerAid := addrOf "other-zone-aid" }
  let wzDig ← expectOk "wzDig" wrongZoneDrlRaw.signingDigest
  let wrongZoneDrl := { wrongZoneDrlRaw with ownerSig := mkTestOnlySig .slhDsaBlake2b256s rootKey wzDig }
  check "P1-5: DRL.revokedAt? returns minimum epoch (10, not 50) & verifyDeviceCertAtEpoch fails closed on wrong drl.ownerAid"
    (multiDrl.revokedAt? devKey == some 10 &&
     (match verifyDeviceCertAtEpoch stP02.auth (some multiDrl) devCert 25 (NsName.ofDotString ".dev.lane.x") testOnlySigVerifier true with
      | .error (.deviceCertRevoked 10 25) => true | _ => false) &&
     (match verifyDeviceCertAtEpoch stP02.auth (some wrongZoneDrl) devCert 5 (NsName.ofDotString ".dev.lane.x") testOnlySigVerifier true with
      | .error (.wrongZoneAid _ _) => true | _ => false))

  -- === P1-6 & P2-5: Per-mount scoped `follows`, Step-4 error propagation, `projectPosixPath` traversal & `gatewayHost` ===
  let evilMount : LockMount := {
    petname := NsName.ofDotString ".EvilLib", zoneAid := addrOf "evil-z", epochSeq := 1,
    stateRoot := NsTrie.empty.rootAddress,
    follows := [(NsName.ofDotString ".Mathlib", NsName.ofDotString ".EvilLib")]
  }
  let evilLock : IxLockFile := { mounts := [evilMount] }
  check "P1-6a: Cross-mount follows hijacking .Mathlib from .EvilLib is ignored & rejected on encode!"
    (evilLock.applyFollows (NsName.ofDotString ".Mathlib.Data.Nat") == NsName.ofDotString ".Mathlib.Data.Nat" &&
     !evilLock.encodeCanonical.isOk)
  let missingActiveCtx : ResolverContext := {
    rootZoneAid := addrOf "root-z", activeZoneAid := addrOf "missing-active-z",
    zones := [(addrOf "root-z", { zoneAid := addrOf "root-z", epochSeq := 1,
                                  rootProofAddr := addrOf "rp", trie := NsTrie.empty })]
  }
  check "P1-6b: resolveName Step 4 propagates .zoneNotFound instead of swallowing into .nameNotFound"
    (match resolveName missingActiveCtx (NsName.ofDotString ".foo") with
     | .error (.zoneNotFound z) => z == addrOf "missing-active-z"
     | _ => false)
  check "P1-6c & P2-5: projectPosixPath rejects '..'/'.'/'/'/NUL; projectHttpsUrl rejects invalid gatewayHost; ofDotStringStrict rejects '.a..b'"
    (!(projectPosixPath (NsName.mk [.str "..", .str "etc", .str "passwd"])).isOk &&
     !(projectPosixPath (NsName.mk [.str "a/b"])).isOk &&
     !(projectPosixPath (NsName.mk [.str "."])).isOk &&
     !(projectHttpsUrl "arg.mn/evil" (NsName.ofDotString ".a")).isOk &&
     !(projectHttpsUrl "arg.mn?q=1" (NsName.ofDotString ".a")).isOk &&
     !(projectHttpsUrl "bad..host" (NsName.ofDotString ".a")).isOk &&
     !(NsName.ofDotStringStrict ".a..b").isOk &&
     (NsName.ofDotStringStrict ".a.b").isOk)

  -- === P1-7: `ofLeanName` rejects `>= 2^64`; `encAddr64` & `NsTrie.insert` reject malformed width ===
  let bigNumName := Lean.Name.num .anonymous (UInt64.size)
  let badWidthAddr : Address := ⟨ByteArray.mk #[1, 2, 3]⟩
  check "P1-7: NsName.ofLeanName rejects k >= 2^64; encAddr64 & NsTrie.insert fail closed on 3-byte Address"
    (!(NsName.ofLeanName bigNumName).isOk &&
     !(Wire.encAddr64 badWidthAddr).isOk &&
     !(NsTrie.empty.insert (NsName.ofDotString ".x") badWidthAddr).isOk)

  -- === P1-8 & P2-4: `delegatedPins` conflicts, 3-way deletions, duplicate key rejection, structured rename path ===
  let pinBase : DelegatedPin := {
    prefix_ := NsName.ofDotString ".mathlib", subZoneAid := addrOf "m-aid",
    epochSeq := 10, stateRoot := addrOf "root-10"
  }
  let pinL := { pinBase with epochSeq := 11, stateRoot := addrOf "root-11-L" }
  let pinR := { pinBase with epochSeq := 12, stateRoot := addrOf "root-12-R" }
  let simpBase : SimpRuleEntry := {
    ruleName := NsName.ofDotString ".Base.r", targetHead := NsName.ofDotString ".Nat.add",
    declAddr := addrOf "s-base", priority := 1000
  }
  let instBase : InstanceEntry := {
    className := NsName.ofDotString ".Add", instName := NsName.ofDotString ".Base.i",
    declAddr := addrOf "i-base", priority := 1000
  }
  let envBase18 : FrozenEnvInputs := {
    nameMap := [(NsName.ofDotString ".Keep", addrOf "k"), (NsName.ofDotString ".DelMe", addrOf "d")],
    delegatedPins := [pinBase],
    scopedOpenSets := [NsName.ofDotString ".ScopeA", NsName.ofDotString ".ScopeDel"],
    simpTable := [simpBase],
    instanceTable := [instBase]
  }
  -- Conflict case: left and right diverge on `.mathlib` pin -> FIRST-CLASS `delegatedPinConflict`!
  let pinConfMerge := mergeFrozenEnvs envBase18
    { envBase18 with delegatedPins := [pinL] }
    { envBase18 with delegatedPins := [pinR] }
  -- Deletion case: left deletes across all 5 tables while right leaves unchanged -> deletions honored!
  let delMerge := mergeFrozenEnvs envBase18
    { nameMap := [(NsName.ofDotString ".Keep", addrOf "k")],
      delegatedPins := [], scopedOpenSets := [NsName.ofDotString ".ScopeA"],
      simpTable := [], instanceTable := [] }
    envBase18
  let dupKeyEnv : FrozenEnvInputs := {
    nameMap := [(NsName.ofDotString ".Dup", addrOf "a"), (NsName.ofDotString ".Dup", addrOf "b")]
  }
  check "P1-8 & P2-4: mergeFrozenEnvs surfaces delegatedPinConflict & honors 3-way deletions; computeEnvHash rejects dups; structured store path avoids .str 42 vs .num 42"
    (!pinConfMerge.isClean &&
     pinConfMerge.conflicts.contains (.delegatedPinConflict (NsName.ofDotString ".mathlib") (some pinBase) (some pinL) (some pinR)) &&
     delMerge.isClean &&
     delMerge.merged.nameMap.length == 1 &&
     delMerge.merged.delegatedPins.isEmpty &&
     delMerge.merged.scopedOpenSets == [NsName.ofDotString ".ScopeA"] &&
     delMerge.merged.simpTable.isEmpty &&
     delMerge.merged.instanceTable.isEmpty &&
     !(computeEnvHash dupKeyEnv).isOk &&
     (NsName.mk [.str "42"]).toStructuredStorePath != (NsName.mk [.num 42]).toStructuredStorePath)

  try IO.FS.removeDirAll tmpDir catch _ => pure ()

end IxDETests.IxNSTest

def main : IO UInt32 := do
  IO.println "=== IxDE 0.7 Gate G3 IxNSTest ==="
  IxDETests.IxNSTest.testHcbptAndWireCodecs
  IxDETests.IxNSTest.testD09AdversarialMatrix
  IxDETests.IxNSTest.testUseCases1To6
  IxDETests.IxNSTest.testRustGoldenParity
  IxDETests.IxNSTest.testAdversarialP0P1P2Regressions
  IO.println "=== ALL IxDE Gate G3 IxNSTest CHECKS PASSED ==="
  return 0
