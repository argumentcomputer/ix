import Ix.Cert.ProgramBridge.KeyStructuralCore
import Ix.Cert.ProgramBridge.CompiledPackageChecks
import Ix.Cert.ProgramBridge.NatBlake3Cert

set_option autoImplicit false

/-! # Compositional `O(N log N)` Kernel-Checked Key Structural Certificates (`W7` / Phase C2-A)

Root assembly bridge over the Mathlib-free `Ix.Cert.ProgramBridge.KeyStructuralCore`:
- Per-circuit certificate shards should import `Ix.Cert.ProgramBridge.KeyStructuralCore` (`~850 MB`
  RSS, zero Mathlib) to prove `CircuitStructValid` (via `circuitStructValid_of_treeFast` or
  `circuitStructValid_of_fast`) and `Pinned.keyCircuitHasForbiddenMemseg = false` (via
  `keyCircuitHasForbiddenMemseg_false_of_constTreeFast`, `*_constFast`, `*_emptyLookups`,
  `*_memseg`, or `*_body`).
- Root verifying-key assembly imports this module to lift `KeyStructuralCoreFacts` into
  `KeyStructuralFacts` (adding `verifyTimeKeyOnlyCheck`) and combine it with a `NatBlake3Cert`
  root hash certificate into `KeyDigestAndStructuralFacts`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, zero `bv_decide`. -/

namespace Ix.Cert.ProgramBridge.KeyStructuralCert

open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.Stark
open Ix.Cert.MultiStark

/-- Bundle of all verifying-key structural, admissibility, wire-roundtrip, and verify-time
key-only facts for a verifying key `key`, its pinned system `sys`, and a claim length `claimLen`. -/
structure KeyStructuralFacts (key : Key) (sys : System Goldilocks Digest) (claimLen : Nat) : Prop where
  decode_encode : Wire.decodeKey (Wire.encodeKey key) = some key
  toPinnedSystem_eq : key.toPinnedSystem = some sys
  wireOk : key.wireOk = true
  check : key.check = true
  pinnedSysOk : KeyChecks.pinnedSysOk (Pinned.aiurProfile key) .binary sys false true = true
  pinnedGateOk : KeyChecks.pinnedGateOk (Pinned.aiurProfile key) sys = true
  keyOk : Pinned.keyOk key = true
  keyedBaseOk : Pinned.keyedBaseOk key = true
  keyedPlainOk : Pinned.keyedPlainOk key = true
  tensorKeyOk : KeyBounds.tensorKeyOk sys 3 = true
  programKeyBoundsOk : FixedTables.programKeyBoundsOk (Wire.encodeKey key) = true
  claimLenOk : KeyBounds.claimLenOk key claimLen = true
  verifyTimeKeyOnlyOk : verifyTimeKeyOnlyCheck claimLen (Wire.encodeKey key) = true

/-- Lift a Mathlib-free `KeyStructuralCoreFacts` bundle into `KeyStructuralFacts` (discharging
`verifyTimeKeyOnlyCheck claimLen (Wire.encodeKey key) = true`). -/
theorem keyStructuralFacts_of_core {key : Key} {sys : System Goldilocks Digest} {claimLen : Nat}
    (hc : KeyStructuralCoreFacts key sys claimLen) :
    KeyStructuralFacts key sys claimLen := by
  have hVerifyTimeOk : verifyTimeKeyOnlyCheck claimLen (Wire.encodeKey key) = true := by
    unfold verifyTimeKeyOnlyCheck
    rw [hc.decode_encode]
    dsimp only
    rw [hc.toPinnedSystem_eq]
    dsimp only
    simp only [hc.wireOk, hc.check, hc.pinnedSysOk, hc.pinnedGateOk, hc.keyOk,
      hc.keyedBaseOk, hc.keyedPlainOk, hc.tensorKeyOk, hc.claimLenOk,
      hc.logBlowup_eq, hc.numQueries_ge, hc.queryPowBits_eq,
      Bool.true_and, Bool.and_true, beq_self_eq_true, decide_true]
    exact hc.fixedBranchOk
  exact {
    decode_encode := hc.decode_encode
    toPinnedSystem_eq := hc.toPinnedSystem_eq
    wireOk := hc.wireOk
    check := hc.check
    pinnedSysOk := hc.pinnedSysOk
    pinnedGateOk := hc.pinnedGateOk
    keyOk := hc.keyOk
    keyedBaseOk := hc.keyedBaseOk
    keyedPlainOk := hc.keyedPlainOk
    tensorKeyOk := hc.tensorKeyOk
    programKeyBoundsOk := hc.programKeyBoundsOk
    claimLenOk := hc.claimLenOk
    verifyTimeKeyOnlyOk := hVerifyTimeOk
  }

/-- **Compositional verifying-key structural certificate theorem**: combines per-circuit
`CircuitStructValid` proofs, per-circuit `keyCircuitHasForbiddenMemseg = false` proofs, a
`NatBlake3Cert`-discharged `vkDigestOf` equality, and an `O(C)` scalar summary check into
`KeyStructuralFacts key sys claimLen`. -/
theorem keyStructuralFacts_of_perCircuit {key : Key} {sys : System Goldilocks Digest}
    {summaries : List CircuitSummary} {claimLen : Nat}
    (hSys : key.toPinnedSystem = some sys)
    (hHeader : checkKeyHeaderSummariesFast key summaries claimLen = true)
    (hCircuits : ∀ i (hi : i < key.circuits.size),
      CircuitStructValid key.params.logBlowup key.circuits[i]
        (summaries[i]'(by
          unfold checkKeyHeaderSummariesFast at hHeader
          simp only [Bool.and_eq_true, beq_iff_eq] at hHeader
          omega)))
    (hNoMemseg : ∀ i (hi : i < key.circuits.size),
      Pinned.keyCircuitHasForbiddenMemseg key.circuits[i] = false)
    (hVkDigest : key.vkDigest = Wire.vkDigestOf key.circuits (summaries.map (·.userMaxDeg)).toArray) :
    KeyStructuralFacts key sys claimLen :=
  keyStructuralFacts_of_core
    (keyStructuralCoreFacts_of_perCircuit hSys hHeader hCircuits hNoMemseg hVkDigest)

/-- Complete verifying-key certificate tying the canonical wire encoding `Wire.encodeKey key`
to both its pinned BLAKE3 digest (`Blake3.Pure.hash` and `Address.blake3Pure`) and all
verifying-key structural, admissibility, and verify-time checks (`KeyStructuralFacts`). -/
structure KeyDigestAndStructuralFacts (key : Key) (sys : System Goldilocks Digest)
    (claimLen : Nat) (pinnedVkDigest : ByteArray) : Prop where
  structural : KeyStructuralFacts key sys claimLen
  blake3Pure_val_eq : (Blake3.Pure.hash (Wire.encodeKey key)).val = pinnedVkDigest
  blake3Pure_data_eq : (Blake3.Pure.hash (Wire.encodeKey key)).val.data = pinnedVkDigest.data
  address_blake3Pure_eq : Address.blake3Pure (Wire.encodeKey key) = ⟨pinnedVkDigest⟩

/-- Assemble `KeyDigestAndStructuralFacts` from `KeyStructuralFacts` and a `NatBlake3Cert`
multi-chunk root certificate for `Wire.encKey key`. -/
theorem keyDigestAndStructuralFacts_of_root_node {key : Key} {sys : System Goldilocks Digest}
    {claimLen k lenR : Nat} {bsL bsR : List UInt8}
    {cvL cvR : NatBlake3Cert.NatCV} {pinnedVkDigest : ByteArray}
    (hStruct : KeyStructuralFacts key sys claimLen)
    (hbs : Wire.encKey key = bsL ++ bsR)
    (hL : NatBlake3Cert.PureSubtreeCV 0 bsL (2 ^ k * 1024) cvL)
    (hR : NatBlake3Cert.PureSubtreeCV (2 ^ k) bsR lenR cvR)
    (hrPos : 0 < lenR) (hrLe : lenR ≤ 2 ^ k * 1024)
    (hRoot : NatBlake3Cert.checkPureRootParent cvL cvR pinnedVkDigest = true) :
    KeyDigestAndStructuralFacts key sys claimLen pinnedVkDigest := by
  have hval : (Blake3.Pure.hash (Wire.encodeKey key)).val = pinnedVkDigest :=
    NatBlake3Cert.blake3Pure_hash_of_root_node_eq hbs hL hR hrPos hrLe hRoot
  exact {
    structural := hStruct
    blake3Pure_val_eq := hval
    blake3Pure_data_eq := congrArg ByteArray.data hval
    address_blake3Pure_eq := NatBlake3Cert.address_blake3Pure_of_root_node hbs hL hR hrPos hrLe hRoot
  }

section RootAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyStructuralFacts_of_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyStructuralFacts_of_core

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyStructuralFacts_of_perCircuit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyStructuralFacts_of_perCircuit

/-- info: 'Ix.Cert.ProgramBridge.KeyStructuralCert.keyDigestAndStructuralFacts_of_root_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keyDigestAndStructuralFacts_of_root_node

end RootAxiomFences

end Ix.Cert.ProgramBridge.KeyStructuralCert
