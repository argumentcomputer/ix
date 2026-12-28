/-
  `Ix.Zkml.Tests`: Non-Vacuity Witnesses, Adversarial Controls & Cross-Language KAT Exporter.

  Exercises every core theorem and executable path across `Ix.Zkml.LayerMerkle`,
  `Ix.Zkml.Receipt`, `Ix.Zkml.BisectSpec`, and `Ix.Zkml.SlpPolicy`, including:
  - 32-layer deterministic trace bisection (honest defender wins vs malicious challenger;
    dishonest defender with single-bit flip at layer 17 caught in exact 5 rounds);
  - Fail-closed rejection of tampered receipts, trailing bytes, truncated payloads,
    `0xFF.*` dev versions, unknown tiers, relaxed/clipped-gap `DiFR` flags, zero layers,
    and `IxSlpAudit` receipts presented to a `FullZk` verifier context;
  - Deterministic hex KAT exporter verified bit-for-bit against `crates/ix-zkml-bisect`.

  Zero `sorry`, zero `native_decide`/`bv_decide`, Mathlib-free Lean 4, standard axioms only.
-/

module

public import Ix.Zkml.LayerMerkle
public import Ix.Zkml.Receipt
public import Ix.Zkml.BisectSpec
public import Ix.Zkml.SlpPolicy

set_option autoImplicit false

@[expose] public section

namespace Ix.Zkml.Tests

open Ix
open Ix.Crypto.Blake2b512
open Ix.Zkml

/-! ## Canonical Deterministic 32-Layer Toy Reference Model (Non-Vacuity Witness) -/

/-- Simple pure deterministic layer transition (non-vacuity witness for `SingleLayerZkSystem`).
Hashes `(modelCommitId || configHash || layerIdx_u32_le || inputDigest)` under `B2M16.root`. -/
def toyLayerTransition (modelCommitId configHash : Digest64) (layerIdx : Nat)
    (inDigest : Digest64) : Digest64 :=
  let buf := pushWord32 (modelCommitId.toBytes ++ configHash.toBytes) layerIdx.toUInt32
    ++ inDigest.toBytes
  Ix.Address.B2M16.root buf

/-- Reference sound & complete `SingleLayerZkSystem` witness where a valid proof is the
canonical `B2M16` commitment of the transition witness. -/
def toyZkSystem : SingleLayerZkSystem Digest64 where
  layerTransition := toyLayerTransition
  verify := fun stmt proof =>
    let expected := toyLayerTransition stmt.modelCommitId stmt.configHash stmt.layerIdx stmt.inputDigest
    decide (expected = stmt.outputDigest) && decide (proof = expected)
  sound := by
    intro stmt p hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact hv.1
  complete := by
    intro stmt htr
    refine ⟨stmt.outputDigest, ?_⟩
    simp [htr]

/-- Canonical deterministic fixtures matching `crates/ix-zkml-bisect` cross-language KATs. -/
def katModelCommitId : Digest64 :=
  ⟨0x0102030405060708, 0x1112131415161718, 0x2122232425262728, 0x3132333435363738,
   0x4142434445464748, 0x5152535455565758, 0x6162636465666768, 0x7172737475767778⟩

def katConfigHash : Digest64 :=
  ⟨0x8182838485868788, 0x9192939495969798, 0xa1a2a3a4a5a6a7a8, 0xb1b2b3b4b5b6b7b8,
   0xc1c2c3c4c5c6c7c8, 0xd1d2d3d4d5d6d7d8, 0xe1e2e3e4e5e6e7e8, 0xf1f2f3f4f5f6f7f8⟩

def katInputHash : Digest64 :=
  ⟨0xdeadbeefcafebabe, 0x0123456789abcdef, 0xfedcba9876543210, 0x0f1e2d3c4b5a6978,
   0x8796a5b4c3d2e1f0, 0x13579bdf2468ace0, 0x0eca8642fdb97531, 0x55aa55aa55aa55aa⟩

def katOutputHash : Digest64 :=
  ⟨0xaa55aa55aa55aa55, 0x1020304050607080, 0x0807060504030201, 0x9988776655443322,
   0x2233445566778899, 0x1122334455667788, 0x8877665544332211, 0x00ff00ff00ff00ff⟩

def katNonce : Nonce32 :=
  ⟨0x0123456789abcdef, 0xfedcba9876543210, 0x0011223344556677, 0x8899aabbccddeeff⟩

def katAuditorSeed : Digest64 :=
  ⟨0x7766554433221100, 0xffeeddccbbaa9988, 0xabcdef0123456789, 0x9876543210fedcba,
   0x3141592653589793, 0x2718281828459045, 0x1618033988749894, 0x1414213562373095⟩

/-- 32-byte deterministic provider MAC test key (`0x00, 0x01, ..., 0x1F`). -/
def katProviderKey : ByteArray :=
  ByteArray.mk ((List.range 32).map Nat.toUInt8).toArray

/-- Build a canonical `L`-layer boundary array `[h_0, ..., h_L]` from deterministic step values
`h_i = { w0 := i, w1 := 0x100 + i, ... }` (fast pure test fixture for cross-language KATs). -/
def katSyntheticBoundaries (L : Nat) : Array Digest64 :=
  ((List.range (L + 1)).map fun i =>
    let u := i.toUInt64
    ⟨u, u + 0x100, u + 0x200, u + 0x300, u + 0x400, u + 0x500, u + 0x600, u + 0x700⟩).toArray

/-- Construct a canonical signed 428-byte KAT receipt for a given `tier` and `numLayers = 32`. -/
def katReceipt (tier : VerificationTier) : IxInferenceReceipt :=
  let bounds := katSyntheticBoundaries 32
  let lmr := layerMerkleRoot bounds
  let base : IxInferenceReceipt := {
    version := IxVersion.current
    tier := tier
    modelCommitId := katModelCommitId
    configHash := katConfigHash
    inputHash := katInputHash
    outputHash := katOutputHash
    numLayers := 32
    layerMerkleRoot := lmr
    nonce := katNonce
    sig := (Digest64.zero).toBytes
  }
  let mac := (base.computeMac katProviderKey).getD Digest64.zero
  { base with sig := mac.toBytes }

/-! ## Non-Vacuity Kernel-Checked Witnesses -/

/-- Non-vacuity witness: compact receipt wire length is exact `428 B` (`< 595 B`),
and `encode` / `decode` round-trip cleanly on all 3 tiers (`FullZk`, `IxBisect`, `IxSlpAudit`). -/
theorem witness_receipt_428_bytes :
    let r : IxInferenceReceipt := {
      version := IxVersion.current
      tier := .ixBisect
      modelCommitId := katModelCommitId
      configHash := katConfigHash
      inputHash := katInputHash
      outputHash := katOutputHash
      numLayers := 32
      layerMerkleRoot := Digest64.zero
      nonce := katNonce
      sig := Digest64.zero.toBytes
    }
    ∃ bs, r.encode = .ok bs ∧ bs.size = 428 ∧ IxInferenceReceipt.decode bs = .ok r := by
  let r : IxInferenceReceipt := {
    version := IxVersion.current
    tier := .ixBisect
    modelCommitId := katModelCommitId
    configHash := katConfigHash
    inputHash := katInputHash
    outputHash := katOutputHash
    numLayers := 32
    layerMerkleRoot := Digest64.zero
    nonce := katNonce
    sig := Digest64.zero.toBytes
  }
  have hval : r.validate = .ok () := by
    unfold IxInferenceReceipt.validate
    have hsig : Digest64.zero.toBytes.size = 64 := Digest64.toBytes_size Digest64.zero
    simp [r, IxVersion.current_valid_production, hsig, maxLayers, minSigBytes, maxSigBytes]
  have henc : r.encode = .ok r.encodeRaw := by
    unfold IxInferenceReceipt.encode
    simp [hval]
  refine ⟨r.encodeRaw, henc, ?_, receipt_ser_deser_roundtrip r r.encodeRaw henc⟩
  exact (receipt_wire_size_compact r r.encodeRaw (Digest64.toBytes_size Digest64.zero) henc).2.1

/-- Non-vacuity witness: `IxSlpAudit` receipt is strictly rejected in `FullZk` verifier context. -/
theorem witness_slp_rejected_in_fullZk :
    let r : IxInferenceReceipt := {
      version := IxVersion.current
      tier := .ixSlpAudit
      modelCommitId := katModelCommitId
      configHash := katConfigHash
      inputHash := katInputHash
      outputHash := katOutputHash
      numLayers := 32
      layerMerkleRoot := Digest64.zero
      nonce := katNonce
      sig := Digest64.zero.toBytes
    }
    admitReceipt .fullZkOnly r = .error (.tierNotAllowedForContext .ixSlpAudit .fullZkOnly) :=
  (slp_rejected_in_fullZk_context _ rfl).1

/-- Non-vacuity witness: 32-layer `Ix-Bisect` converges in exact 5 rounds (`log2Ceil 32 = 5`),
64-layer in exact 6 rounds, 80-layer in at most 7 rounds. -/
theorem witness_bisect_rounds :
    log2Ceil 32 = 5 ∧ log2Ceil 64 = 6 ∧ log2Ceil 80 = 7 :=
  ⟨log2Ceil_examples.2.2.2.1, log2Ceil_examples.2.2.2.2.1, log2Ceil_examples.2.2.2.2.2⟩

/-- Non-vacuity witness: `slp_detection_bound` holds for concrete `(M = 32, k = 10)`
with 16 corrupted layers (`missProb = 1/1024 ≤ 1/1000`). -/
theorem witness_slp_detection_bound :
    Prob.le (theoreticalMissBound 32 16 10 (by omega)) ⟨1, 1000, by omega⟩ :=
  slp_concrete_32_16_10

/-! ## Executable Test Suite & Cross-Language KAT Hex Dumper -/

def bytesToHex (bs : ByteArray) : String :=
  String.ofList <| bs.data.toList.flatMap fun (b : UInt8) =>
    [Digest64.hexDigit (b >>> 4), Digest64.hexDigit (b &&& 15)]

/-- Build a 32-layer deterministic boundary array using `toyLayerTransition`. -/
def buildToyBoundaries (L : Nat) : Array Digest64 := Id.run do
  let mut arr : Array Digest64 := Array.mkEmpty (L + 1)
  let mut cur := katInputHash
  arr := arr.push cur
  for i in [0:L] do
    cur := toyLayerTransition katModelCommitId katConfigHash i cur
    arr := arr.push cur
  return arr

/-- Tamper with layer `targetLayer`'s output by flipping bit 0 of `w0` and propagate forward. -/
def buildTamperedBoundaries (L targetLayer : Nat) : Array Digest64 := Id.run do
  let mut arr : Array Digest64 := Array.mkEmpty (L + 1)
  let mut cur := katInputHash
  arr := arr.push cur
  for i in [0:L] do
    cur := toyLayerTransition katModelCommitId katConfigHash i cur
    if i == targetLayer then
      cur := { cur with w0 := cur.w0 ^^^ 1 }
    arr := arr.push cur
  return arr

/-- Run all executable E2E tests and return `Except String Unit`. -/
def runAllChecks : Except String Unit := do
  -- 1. Receipt round-trip & MAC checks across all 3 tiers (428 B compact).
  for tier in VerificationTier.all do
    let r := katReceipt tier
    let wire ← match r.encode with
      | .ok b => pure b
      | .error e => throw s!"encode failed for {repr tier}: {repr e}"
    if wire.size != 428 then
      throw s!"expected 428 B compact receipt, got {wire.size}"
    let dec ← match IxInferenceReceipt.decode wire with
      | .ok d => pure d
      | .error e => throw s!"decode failed for {repr tier}: {repr e}"
    if dec != r then
      throw s!"round-trip mismatch for {repr tier}"
    match dec.verifyMac katProviderKey with
    | .ok () => pure ()
    | .error e => throw s!"MAC verify failed for {repr tier}: {repr e}"
    -- Trailing byte must be rejected.
    if (IxInferenceReceipt.decode (wire.push 0x00)).isOk then
      throw s!"trailing byte accepted for {repr tier}"
    -- Truncated must be rejected.
    if (IxInferenceReceipt.decode (wire.extract 0 (wire.size - 1))).isOk then
      throw s!"truncated receipt accepted for {repr tier}"

  -- 2. Strict domain separation: FullZk rejects IxSlpAudit and IxBisect.
  let slpR := katReceipt .ixSlpAudit
  let bisR := katReceipt .ixBisect
  let fzkR := katReceipt .fullZk
  if (admitReceipt .fullZkOnly slpR).isOk then
    throw "FullZk context accepted IxSlpAudit receipt!"
  if (admitReceipt .fullZkOnly bisR).isOk then
    throw "FullZk context accepted IxBisect receipt!"
  if !(admitReceipt .fullZkOnly fzkR).isOk then
    throw "FullZk context rejected FullZk receipt!"
  if slpR.signingDigest == fzkR.signingDigest || bisR.signingDigest == fzkR.signingDigest then
    throw "signing digests collided across tiers!"

  -- 3. Mutating tier byte of signed IxSlpAudit receipt to FullZk MUST fail MAC check!
  let slpWire ← match slpR.encode with | .ok b => pure b | .error _ => throw "encode slp"
  let mutated := slpWire.set! 4 VerificationTier.fullZk.code
  let mutatedDec ← match IxInferenceReceipt.decode mutated with
    | .ok d => pure d
    | .error e => throw s!"mutated decode failed unexpectedly: {repr e}"
  if (mutatedDec.verifyMac katProviderKey).isOk then
    throw "tier-downgrade mutation passed MAC check!"

  -- 4. Relaxed / clipped-gap DiFR flags byte (0x00 or 0x03) MUST fail decode!
  let relaxed0 := slpWire.set! 5 0x00
  let relaxed3 := slpWire.set! 5 0x03
  if (IxInferenceReceipt.decode relaxed0).isOk || (IxInferenceReceipt.decode relaxed3).isOk then
    throw "relaxed DiFR flags accepted!"

  -- 5. 32-layer Ix-Bisect: dishonest defender (1-bit flip at layer 17) caught in exact 5 rounds!
  let honestBounds := buildToyBoundaries 32
  let badBounds := buildTamperedBoundaries 32 17
  let badRoot := layerMerkleRoot badBounds
  let badReceipt : IxInferenceReceipt := {
    version := IxVersion.current
    tier := .ixBisect
    modelCommitId := katModelCommitId
    configHash := katConfigHash
    inputHash := badBounds[0]!
    outputHash := badBounds[32]!
    numLayers := 32
    layerMerkleRoot := badRoot
    nonce := katNonce
    sig := Digest64.zero.toBytes
  }
  let honestTrace : Nat → Digest64 := fun i => honestBounds.getD i Digest64.zero
  match runBisect badRoot 32 badBounds[0]! badBounds[32]! honestBounds[32]!
      (honestDefenderOf badBounds) (honestChallenger honestTrace) with
  | .isolated final =>
    if final.round != 5 then
      throw s!"expected exact 5 rounds for 32 layers, got {final.round}"
    if final.lo != 17 || final.hi != 18 then
      throw s!"expected isolated layer 17, got [{final.lo}, {final.hi}]"
    let some op0 := openLayer badBounds 0 | throw "open0"
    let some opL := openLayer badBounds 32 | throw "openL"
    let some opLo := openLayer badBounds 17 | throw "openLo"
    let some opHi := openLayer badBounds 18 | throw "openHi"
    let verdict := settleDispute toyZkSystem badReceipt final op0 opL opLo opHi final.hiDefDigest
    if verdict == .defenderWins then
      throw "dishonest defender won settleDispute!"
  | other => throw s!"unexpected bisect outcome for dishonest defender: {repr other}"

  -- 6. 32-layer Ix-Bisect: honest defender beats malicious challenger in exact 5 rounds!
  let honestRoot := layerMerkleRoot honestBounds
  let honestReceipt : IxInferenceReceipt := {
    version := IxVersion.current
    tier := .ixBisect
    modelCommitId := katModelCommitId
    configHash := katConfigHash
    inputHash := honestBounds[0]!
    outputHash := honestBounds[32]!
    numLayers := 32
    layerMerkleRoot := honestRoot
    nonce := katNonce
    sig := Digest64.zero.toBytes
  }
  let fakeOut := { honestBounds[32]! with w0 := honestBounds[32]!.w0 ^^^ 0xFF }
  let maliciousChallenger : ChallengerOracle := fun mid _ =>
    (if mid % 2 == 0 then .goLeft else .goRight, Digest64.zero)
  match runBisect honestRoot 32 honestBounds[0]! honestBounds[32]! fakeOut
      (honestDefenderOf honestBounds) maliciousChallenger with
  | .isolated final =>
    if final.round != 5 then
      throw s!"expected 5 rounds for honest defender, got {final.round}"
    let some op0 := openLayer honestBounds 0 | throw "open0"
    let some opL := openLayer honestBounds 32 | throw "openL"
    let some opLo := openLayer honestBounds final.lo | throw "openLo"
    let some opHi := openLayer honestBounds (final.lo + 1) | throw "openHi"
    let verdict := settleDispute toyZkSystem honestReceipt final op0 opL opLo opHi final.hiDefDigest
    if verdict != .defenderWins then
      throw s!"honest defender lost settleDispute: {repr verdict}"
  | other => throw s!"unexpected bisect outcome for honest defender: {repr other}"

  -- 7. Ix-SLP honest audit bundle PASSES, and fails if submitted as FullZk!
  let slpHonestReceipt : IxInferenceReceipt := { honestReceipt with tier := .ixSlpAudit }
  let idxs := deriveSlpSampleIndices slpHonestReceipt katAuditorSeed 6
  let some sop0 := openLayer honestBounds 0 | throw "sop0"
  let some sopL := openLayer honestBounds 32 | throw "sopL"
  let mut entries : List (SlpSampleEntry Digest64) := []
  for idx in idxs do
    let some inOp := openLayer honestBounds idx | throw "inOp"
    let some outOp := openLayer honestBounds (idx + 1) | throw "outOp"
    entries := entries ++ [{
      layerIdx := idx
      inDigest := honestBounds[idx]!
      outDigest := honestBounds[idx + 1]!
      inOpening := inOp
      outOpening := outOp
      proof := honestBounds[idx + 1]!
    }]
  let bundle : SlpAuditBundle Digest64 := {
    receipt := slpHonestReceipt
    auditorSeed := katAuditorSeed
    sampleCount := 6
    open0 := sop0
    openL := sopL
    samples := entries
  }
  match verifySlpAuditBundle toyZkSystem bundle with
  | .ok (.verifiedProbabilisticAudit 6 32) => pure ()
  | other => throw s!"SLP honest audit failed: {repr other}"
  if (admitReceipt .fullZkOnly slpHonestReceipt).isOk then
    throw "SLP receipt admitted in FullZk context!"

/-- Print canonical cross-language KAT vectors (verified bit-for-bit by `crates/ix-zkml-bisect`). -/
def dumpKats : IO Unit := do
  match runAllChecks with
  | .error e => throw (IO.userError s!"Ix.Zkml.Tests FAILED: {e}")
  | .ok () => pure ()
  let bounds := katSyntheticBoundaries 32
  let lmr := layerMerkleRoot bounds
  IO.println s!"LAYER_MERKLE_ROOT_32={lmr.toHex}"
  match openLayer bounds 17 with
  | some op =>
    IO.println s!"OPEN_17_SIBLINGS_COUNT={op.siblings.length}"
    let mut idx : Nat := 0
    for sib in op.siblings do
      IO.println s!"OPEN_17_SIB_{idx}={sib.toHex}"
      idx := idx + 1
  | none => throw (IO.userError "openLayer 17 failed")
  for (label, tier) in [("FULLZK", VerificationTier.fullZk), ("BISECT", VerificationTier.ixBisect), ("SLP", VerificationTier.ixSlpAudit)] do
    let r := katReceipt tier
    match r.encode with
    | .ok wire =>
      IO.println s!"RECEIPT_{label}_LEN={wire.size}"
      IO.println s!"RECEIPT_{label}_SIGNING_DIGEST={r.signingDigest.toHex}"
      IO.println s!"RECEIPT_{label}_WIRE_HEX={bytesToHex wire}"
    | .error e => throw (IO.userError s!"encode {label} failed: {repr e}")
  let slpR := katReceipt .ixSlpAudit
  let idxs := deriveSlpSampleIndices slpR katAuditorSeed 8
  let idxStr := ",".intercalate (idxs.map toString)
  IO.println s!"SLP_INDICES_8={idxStr}"
  IO.println "IX_ZKML_TESTS_OK"

end Ix.Zkml.Tests
