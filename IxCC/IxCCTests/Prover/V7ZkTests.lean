import IxMP.Crypto.Blake2b512
import IxMP.Crypto.ZkSaltCsprng
import IxMP.Prover.V7Zk
import IxMP.Prover.Proof.Soundness
import IxMP.Prover.Proof.Hvzk

/-!
# End-to-End `v7-128-zk` Prover Integration Tests (`IxCCTests.Prover.V7ZkTests`)

Wires concrete pure-Lean `IxMP.Crypto.Blake2b512` and `IxMP.Crypto.ZkSaltCsprng`
into `IxMP.Prover.V7Zk` (`Hash64`), exercises real `F9 02 [0x00, 0x06]` proofs
for both certified 128-bit presets (`logBlowup = 3, numQueries = 187` and
`logBlowup = 4, numQueries = 142`, up to `maxBatchShards = 4096`), tests negative fail-closed rejections, and
fences axioms for key theorems across all four `W3-B` modules.
-/

set_option autoImplicit false

namespace IxCCTests.Prover.V7ZkTests

open IxMP.Field
open IxMP.Crypto.Blake2b512
open IxMP.Crypto.ZkSaltCsprng
open IxMP.Prover.V7Zk
open IxMP.Prover.Proof.Soundness
open IxMP.Prover.Proof.Hvzk

/-- Concrete `Hash64` backed solely by pure-Lean `IxMP.Crypto.Blake2b512` (zero `BLAKE3`). -/
def blake2b512Hash64 : Hash64 where
  hashBytes := fun msg => (IxMP.Crypto.Blake2b512.hash msg).toBytes
  hashPair128 := fun left right =>
    match IxMP.Crypto.Blake2b512.hashPair128Bytes left right with
    | some out => out
    | none => ByteArray.empty

theorem blake2b512Hash64_hashBytes_size (msg : ByteArray) :
    (blake2b512Hash64.hashBytes msg).size = 64 :=
  Digest64.toBytes_size _

theorem blake2b512Hash64_hashPairChecked_eq_some {left right : ByteArray}
    (hl : left.size = 64) (hr : right.size = 64) :
    ∃ out : ByteArray, out.size = 64 ∧
      hashPairChecked blake2b512Hash64 left right = some out := by
  have hL : ∃ l, Digest64.ofBytes? left = some l := by
    unfold Digest64.ofBytes?; simp [hl]
  have hR : ∃ r, Digest64.ofBytes? right = some r := by
    unfold Digest64.ofBytes?; simp [hr]
  obtain ⟨l, hl'⟩ := hL
  obtain ⟨r, hr'⟩ := hR
  refine ⟨(IxMP.Crypto.Blake2b512.hashPair128 l r).toBytes, Digest64.toBytes_size _, ?_⟩
  unfold hashPairChecked blake2b512Hash64 IxMP.Crypto.Blake2b512.hashPair128Bytes
  simp [digestSize, hl, hr, hl', hr', Digest64.toBytes_size]

theorem blake2b512Hash64_hashPairChecked_none_of_bad_left {left right : ByteArray}
    (hl : left.size ≠ 64) :
    hashPairChecked blake2b512Hash64 left right = none := by
  unfold hashPairChecked
  have hbeq : (left.size == digestSize) = false := by
    simp [digestSize, hl]
  simp [hbeq]

/-- Derive `n` strict 64-byte leaf salts from an explicit `Seed64` and `treeId`. -/
def deriveSalts64 (seed : Seed64) (treeId : UInt64) (n : Nat) : Array ByteArray :=
  (deriveLeafSalts seed treeId n).map Salt64.toBytes

private def flipByte (bs : ByteArray) (i : Nat) : ByteArray :=
  ByteArray.mk (bs.data.modify i (· ^^^ 0xFF))

private def mkBytes (xs : Array UInt8) : ByteArray :=
  ByteArray.mk xs

private def assertTrue (label : String) (b : Bool) : IO Unit := do
  if !b then
    throw (IO.userError s!"FAIL: {label}")

private def testPreset (label : String) (params : V7ZkParams) (seedTag : ByteArray)
    (outPath? : Option String := none) : IO Unit := do
  let trace : Array Goldilocks := #[1, 2, 3, 4].map Goldilocks.ofNat
  let seed : Seed64 := Seed64.ofDigest (IxMP.Crypto.Blake2b512.hash seedTag)
  let seed2 : Seed64 := Seed64.ofDigest (IxMP.Crypto.Blake2b512.hash (seedTag ++ mkBytes #[0x01]))
  let salts := deriveSalts64 seed 0x01 params.domainSize
  let salts2 := deriveSalts64 seed2 0x01 params.domainSize
  assertTrue s!"{label}: salts.size" (salts.size == params.domainSize)
  assertTrue s!"{label}: all salts 64B" (salts.all (·.size == 64))
  let pubInput := mkBytes #[0x49, 0x58, 0x2D, 0x57, 0x33, 0x42]
  let wrongPub := mkBytes #[0x49, 0x58, 0x2D, 0x57, 0x33, 0x43]
  match v7ZkProve blake2b512Hash64 params trace salts pubInput with
  | none => throw (IO.userError s!"FAIL: {label}: v7ZkProve returned none")
  | some proof =>
    let wire := encodeF902 proof
    assertTrue s!"{label}: header is F9 02 00 06"
      (wire.extract 0 4 == mkBytes #[0xF9, 0x02, 0x00, 0x06])
    assertTrue s!"{label}: wellFormed" proof.wellFormed
    assertTrue s!"{label}: decodeF902 round-trip" (decodeF902? wire == some proof)
    assertTrue s!"{label}: v7ZkVerify accepts" (v7ZkVerify blake2b512Hash64 pubInput wire)
    -- Negative checks: wrong public input, trailing byte, truncation, magic/version/payload tamper.
    assertTrue s!"{label}: reject wrong pubInput" (!v7ZkVerify blake2b512Hash64 wrongPub wire)
    assertTrue s!"{label}: reject trailing byte" (!v7ZkVerify blake2b512Hash64 pubInput (wire ++ mkBytes #[0x00]))
    assertTrue s!"{label}: reject truncated" (!v7ZkVerify blake2b512Hash64 pubInput (wire.extract 0 (wire.size - 1)))
    assertTrue s!"{label}: reject bad magic byte 0" (!v7ZkVerify blake2b512Hash64 pubInput (flipByte wire 0))
    assertTrue s!"{label}: reject bad magic byte 1" (!v7ZkVerify blake2b512Hash64 pubInput (flipByte wire 1))
    assertTrue s!"{label}: reject bad version byte 2" (!v7ZkVerify blake2b512Hash64 pubInput (flipByte wire 2))
    assertTrue s!"{label}: reject flipped byte 10" (!v7ZkVerify blake2b512Hash64 pubInput (flipByte wire 10))
    assertTrue s!"{label}: reject flipped middle byte" (!v7ZkVerify blake2b512Hash64 pubInput (flipByte wire (wire.size / 2)))
    assertTrue s!"{label}: reject flipped last byte" (!v7ZkVerify blake2b512Hash64 pubInput (flipByte wire (wire.size - 1)))
    -- Reject uncertified params, unfixed shape, short salt, and wrong salt count.
    let badQueries : V7ZkParams := { params with numQueries := params.numQueries - 1 }
    assertTrue s!"{label}: reject numQueries-1"
      (v7ZkProve blake2b512Hash64 badQueries trace salts pubInput == none)
    let badShape : V7ZkParams := { params with fixedOuterShape := false }
    assertTrue s!"{label}: reject fixedOuterShape=false"
      (v7ZkProve blake2b512Hash64 badShape trace salts pubInput == none)
    let badSalt63 := salts.set! 0 (ByteArray.mk (Array.replicate 63 0xAA))
    assertTrue s!"{label}: reject 63B salt"
      (v7ZkProve blake2b512Hash64 params trace badSalt63 pubInput == none)
    let badSaltCount := salts.pop
    assertTrue s!"{label}: reject short salt array"
      (v7ZkProve blake2b512Hash64 params trace badSaltCount pubInput == none)
    -- Fresh salts change the Merkle root (independent blinding).
    match v7ZkProve blake2b512Hash64 params trace salts2 pubInput with
    | none => throw (IO.userError s!"FAIL: {label}: second seed prove failed")
    | some proof2 =>
      assertTrue s!"{label}: distinct seeds yield distinct traceRoot"
        (proof.traceRoot != proof2.traceRoot)
    if let some path := outPath? then
      IO.FS.writeBinFile path wire
    IO.println s!"  PASS {label}: wireBytes={wire.size} queries={params.numQueries} traceRootHex8={(Digest64.ofBytes? proof.traceRoot).map (fun d => (d.toHex.take 8).toString) |>.getD "none"}"

def runAll (lb3OutPath? : Option String := none) : IO Unit := do
  -- Confirm hashPair128 matches single-block Blake2b512.hash (left || right).
  let a := (IxMP.Crypto.Blake2b512.hash (mkBytes #[0x01])).toBytes
  let b := (IxMP.Crypto.Blake2b512.hash (mkBytes #[0x02])).toBytes
  let pairH := blake2b512Hash64.hashPair128 a b
  let fullH := blake2b512Hash64.hashBytes (a ++ b)
  assertTrue "hashPair128 == hash (a || b)" (pairH == fullH && pairH.size == 64)
  assertTrue "hashPair128 rejects 63B input"
    (hashPairChecked blake2b512Hash64 (ByteArray.mk (Array.replicate 63 0)) b == none)
  testPreset "preset128Lb3" (V7ZkParams.preset128Lb3 2 1)
    (mkBytes #[0x57, 0x33, 0x42, 0x2D, 0x4C, 0x42, 0x33]) lb3OutPath?
  testPreset "preset128Lb4" (V7ZkParams.preset128Lb4 2 1)
    (mkBytes #[0x57, 0x33, 0x42, 0x2D, 0x4C, 0x42, 0x34]) none
  IO.println "W3B_V7ZK_BLAKE2B512_TESTS_OK"

/-! ## Axiom Fences (strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'IxMP.Crypto.Blake2b512.kat_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Crypto.Blake2b512.kat_empty

/-- info: 'IxMP.Crypto.Blake2b512.kat_abc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Crypto.Blake2b512.kat_abc

/-- info: 'IxMP.Crypto.Blake2b512.kat_keyed_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Crypto.Blake2b512.kat_keyed_empty

/-- info: 'IxMP.Crypto.Blake2b512.hashPair128_eq_hashWithPersonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Crypto.Blake2b512.hashPair128_eq_hashWithPersonal

/-- info: 'IxMP.Crypto.ZkSaltCsprng.zkPersonalTags_pairwise_distinct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Crypto.ZkSaltCsprng.zkPersonalTags_pairwise_distinct

/-- info: 'IxMP.Crypto.ZkSaltCsprng.commitSaltedLeaf_ne_of_collision_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Crypto.ZkSaltCsprng.commitSaltedLeaf_ne_of_collision_free

/-- info: 'IxMP.Crypto.ZkSaltCsprng.derive_initStates_pairwise_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Crypto.ZkSaltCsprng.derive_initStates_pairwise_distinct

/-- info: 'IxMP.Crypto.ZkSaltCsprng.blake2bGRoundKernelOps_all_ct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Crypto.ZkSaltCsprng.blake2bGRoundKernelOps_all_ct

/-- info: 'IxMP.Prover.Proof.Soundness.decodeF902_encodeF902' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.decodeF902_encodeF902

/-- info: 'IxMP.Prover.Proof.Soundness.decodeF902_rejects_bad_magic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.decodeF902_rejects_bad_magic

/-- info: 'IxMP.Prover.Proof.Soundness.decodeF902_rejects_bad_version' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.decodeF902_rejects_bad_version

/-- info: 'IxMP.Prover.Proof.Soundness.decodeF902_rejects_trailing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.decodeF902_rejects_trailing

/-- info: 'IxMP.Prover.Proof.Soundness.decodeF902_rejects_uncertified_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.decodeF902_rejects_uncertified_params

/-- info: 'IxMP.Prover.Proof.Soundness.merkleVerify_merkleProve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.merkleVerify_merkleProve

/-- info: 'IxMP.Prover.Proof.Soundness.v7ZkVerifyProof_v7ZkProve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.v7ZkVerifyProof_v7ZkProve

/-- info: 'IxMP.Prover.Proof.Soundness.v7ZkVerify_v7ZkProve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.v7ZkVerify_v7ZkProve

/-- info: 'IxMP.Prover.Proof.Soundness.v7ZkVerify_implies_certified_params' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Soundness.v7ZkVerify_implies_certified_params

/-- info: 'IxMP.Prover.Proof.Hvzk.badSalts_for_leaf_length_le_roLog' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Hvzk.badSalts_for_leaf_length_le_roLog

/-- info: 'IxMP.Prover.Proof.Hvzk.badLeafSaltPairs_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Hvzk.badLeafSaltPairs_length_le

/-- info: 'IxMP.Prover.Proof.Hvzk.badLeafSaltPairs_security_floor_320_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Hvzk.badLeafSaltPairs_security_floor_320_bits

/-- info: 'IxMP.Prover.Proof.Hvzk.hvzk_security_floor_320_bits' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Hvzk.hvzk_security_floor_320_bits

/-- info: 'IxMP.Prover.Proof.Hvzk.hvzk_v7_preset_clears_128_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Hvzk.hvzk_v7_preset_clears_128_bits

/-- info: 'IxMP.Prover.Proof.Hvzk.ro_log_blind_to_fresh_unopened' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Hvzk.ro_log_blind_to_fresh_unopened

/-- info: 'IxMP.Prover.Proof.Hvzk.two_traces_opened_preimages_and_commitments_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms IxMP.Prover.Proof.Hvzk.two_traces_opened_preimages_and_commitments_eq

end IxCCTests.Prover.V7ZkTests
