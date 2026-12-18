import MultiStark.FixedIxvmKey
import Ix.Address.Pure
import Ix.Cert.MultiStark.ConsumerKeyCheck
import Ix.Cert.MultiStark.FixedTables
import Ix.Cert.ProgramBridge.RootFacts
import IxCCAiur.Compression.WireBridge.CompiledVerifierIngress

/-! # Program-link wrappers for fixed-IxVM aggregation (`WireBridge.FixedAggrLink`)

Wraps `Ix.Cert.ProgramBridge.programLink_formalKey_of_checks` and
`Ix.Cert.ProgramBridge.programLink_unit_of_checks` at entry `"MultiStark::ix_aggr"`
and input widths `[8, 8]` (matching `CompiledVerifierIngress.DigestLink` and
`Refine.EndToEnd.CompiledIxVMFixedAggrE2E.observations_of_deployed_fixed`) for any
fixed-IxVM aggregation program built by
`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKey` (definitionally equal to
`aggregateProgramWithIxvmKeyPure`, covering both `aggregation-c` and
`aggregation-a` with `MultiStark.FixedIxvmKey.fixedIxvmFunctionGroups` or any
other grouping schedule, and `Ix.Cert.ProgramBridge.aggrEntryIndex = 0` or any
entry index):

* `formalKeyOfCertOf_decode`: every key returned by `formalKeyOfCertOf` passes
  `decodeKey (encodeKey key) = some key`.
* `fixedAggrLink_formalKey_of_checks`: `Nonempty DigestLink` analogue of
  `Ix.Cert.ProgramBridge.aggrLink_formalKey_of_checks`, from runnable checks.
* `fixedAggrLink_of_checks`: unit-result (`L.result = .tuple []`) `DigestLink`
  from `programLink_unit_of_checks` and `rootChecksOfB cert [8, 8]`.
* `fixedAggrLink_of_buildFromExport`: same for callers supplying
  `buildFromExport` directly alongside `exportExecution`.
* `fixedAggrKeyChecksB`, `fixedAggrDigestLink_of_checks`,
  `fixedAggrDigestLink_of_keyChecksB`: attach exact wire-byte parity against
  serialized key bytes `vkBytes`, pure-Lean BLAKE3 digest equality against
  `pinnedVkDigest`, `Pinned.keyOk`, the 18-word `KeyBounds.claimLenOk`, and
  CertiFRI's `Profile.keyChecksPinnedImported` check to the unit `DigestLink`.
* `fixedAggrDigestLink_of_digestEq`: given only matching pure-Lean BLAKE3
  digests between `encodeKey key` and a decoded pinned key `vkA`, yields either
  an explicit BLAKE3 collision or `kA = key` with the unit `DigestLink` for
  `kA`.
-/

set_option autoImplicit false

namespace WireBridge.FixedAggrLink

open Aiur Aiur.Generic Aiur.Execution
open CertiFri CertiFri.P3
open CertiFri.Exec.Stark (FixedTrace)
open CertiFri.Stark (System)
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.Pinned
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf formalKeyOf_decode)
open Ix.Cert.IxVMBridge (callableIndexFast)
open Ix.Cert.ProgramBridge
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open MultiStark.FixedIxvmKey (aggregateProgramWithIxvmKey aggregateProgramWithIxvmKeyPure)

private theorem byteArray_eq_of_data_eq {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a
  cases b
  cases h
  rfl

/-- Every key returned by `formalKeyOfCertOf` round-trips through `encodeKey` and `decodeKey`. -/
theorem formalKeyOfCertOf_decode {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Execution.Export Fp} {entryIdx : ℕ} {key : Key}
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key) :
    decodeKey (encodeKey key) = some key := by
  obtain ⟨-, hkp, -⟩ := formalKeyOfCertOf_ok hk
  unfold Ix.Cert.MultiStark.FormalKey.keyOfPlan at hkp
  simp only [bind, Except.bind, pure, Except.pure] at hkp
  cases hm : Ix.Cert.MultiStark.FormalKey.fixedMapsOf (certBytecodeOf cert ex) with
  | error _ => simp [hm] at hkp
  | ok fixedMaps =>
    simp only [hm] at hkp
    split at hkp
    · contradiction
    · rename_i k hfk
      split at hkp
      · cases hkp
        exact formalKeyOf_decode hfk
      · contradiction

/-- `Nonempty DigestLink` for any fixed-IxVM aggregation program
(`aggregateProgramWithIxvmKey`, covering both `aggregation-c` and `aggregation-a`),
matching `Ix.Cert.ProgramBridge.aggrLink_formalKey_of_checks`. -/
theorem fixedAggrLink_formalKey_of_checks
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {ex : Execution.Export Fp} {entryIdx : ℕ}
    {key : Key} {sys : System Goldilocks Digest}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildExportedOf prep.environment.source "MultiStark::ix_aggr" groups = .ok ⟨id, cert⟩)
    (hex : prep.environment.source.exportExecution ["MultiStark::ix_aggr"] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    aggregateProgramWithIxvmKey ixvmVk = .ok prog ∧
      Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep ∧
      key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (DigestLink prep.environment.source "MultiStark::ix_aggr" key sys T entryIdx) := by
  obtain ⟨hcommit, hlink⟩ := programLink_formalKey_of_checks hb hex hk hsys hchk
  exact ⟨hprog, hprep, hcommit, hlink⟩

/-- Unit-result `DigestLink` for any fixed-IxVM aggregation program
(`aggregateProgramWithIxvmKey`, definitionally equal to
`aggregateProgramWithIxvmKeyPure`), wrapping `programLink_unit_of_checks` at
entry `"MultiStark::ix_aggr"` and parameter widths `[8, 8]`. -/
theorem fixedAggrLink_of_checks
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {ex : Execution.Export Fp} {entryIdx : ℕ}
    {key : Key} {sys : System Goldilocks Digest}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildExportedOf prep.environment.source "MultiStark::ix_aggr" groups = .ok ⟨id, cert⟩)
    (hex : prep.environment.source.exportExecution ["MultiStark::ix_aggr"] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    aggregateProgramWithIxvmKeyPure ixvmVk = .ok prog ∧
      Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep ∧
      key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : DigestLink prep.environment.source "MultiStark::ix_aggr" key sys T entryIdx,
        L.result = .tuple [] := by
  obtain ⟨hcommit, L, hunit⟩ := programLink_unit_of_checks hb hex hk hsys hchk
  exact ⟨hprog, hprep, hcommit, L, hunit⟩

/-- Companion of `fixedAggrLink_of_checks` for a caller supplying
`buildFromExport` directly alongside a single `exportExecution` result. -/
theorem fixedAggrLink_of_buildFromExport
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {entryIdx : ℕ} {key : Key} {sys : System Goldilocks Digest}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hex : prep.environment.source.exportExecution ["MultiStark::ix_aggr"] = .ok ex)
    (hbf : buildFromExport prep.environment.source "MultiStark::ix_aggr" groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    aggregateProgramWithIxvmKeyPure ixvmVk = .ok prog ∧
      Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep ∧
      key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      ∃ L : DigestLink prep.environment.source "MultiStark::ix_aggr" key sys T entryIdx,
        L.result = .tuple [] := by
  have hb : buildExportedOf prep.environment.source "MultiStark::ix_aggr" groups = .ok ⟨id, cert⟩ := by
    simp [buildExportedOf, bind, Except.bind, hex, hbf]
  exact fixedAggrLink_of_checks hprog hprep hb hex hk hsys hchk

/-- Executable key-check Boolean bundling wire-byte parity between `encodeKey key`
and `vkBytes`, pure-Lean BLAKE3 digest equality against `pinnedVkDigest`,
`Pinned.keyOk`, the 18-word aggregation claim-length check, and CertiFRI's
`Profile.keyChecksPinnedImported` check on the compiled fixed trace `T`. -/
def fixedAggrKeyChecksB (key : Key) (T : FixedTrace Goldilocks)
    (vkBytes pinnedVkDigest : ByteArray) : Bool :=
  ((encodeKey key).data == vkBytes.data) &&
    ((Address.blake3Pure (encodeKey key)).hash.data == pinnedVkDigest.data) &&
    keyOk key &&
    KeyBounds.claimLenOk key ConsumerKeyCheck.aggregationClaimLength &&
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true

/-- Full runnable fixed-IxVM aggregation `DigestLink` from `rootChecksOfB [8, 8]`,
wire-byte parity and pure-Lean BLAKE3 digest equality on `formalKeyOfCertOf`,
and the key-check Booleans (`keyOk`, 18-word `claimLenOk`, and
`keyChecksPinnedImported`). -/
theorem fixedAggrDigestLink_of_checks
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {ex : Execution.Export Fp} {entryIdx : ℕ}
    {key : Key} {sys : System Goldilocks Digest}
    {vkBytes pinnedVkDigest : ByteArray}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildExportedOf prep.environment.source "MultiStark::ix_aggr" groups = .ok ⟨id, cert⟩)
    (hex : prep.environment.source.exportExecution ["MultiStark::ix_aggr"] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true)
    (hvkEq : ((encodeKey key).data == vkBytes.data) = true)
    (hpin : ((Address.blake3Pure (encodeKey key)).hash.data == pinnedVkDigest.data) = true)
    (hkeyOk : keyOk key = true)
    (hclaim : KeyBounds.claimLenOk key ConsumerKeyCheck.aggregationClaimLength = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true →
      aggregateProgramWithIxvmKeyPure ixvmVk = .ok prog ∧
        Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep ∧
        encodeKey key = vkBytes ∧
        decodeKey vkBytes = some key ∧
        (Address.blake3Pure (encodeKey key)).hash = pinnedVkDigest ∧
        (Address.blake3Pure vkBytes).hash = pinnedVkDigest ∧
        keyOk key = true ∧
        ConsumerKeyCheck.aggregationClaimLength ≤ max 3 (maxLookupLen key) ∧
        (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
        key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
        ∃ L : DigestLink prep.environment.source "MultiStark::ix_aggr" key sys T entryIdx,
          L.result = .tuple [] := by
  intro T himp
  have hbytes : encodeKey key = vkBytes := byteArray_eq_of_data_eq (beq_iff_eq.mp hvkEq)
  have hdig : (Address.blake3Pure (encodeKey key)).hash = pinnedVkDigest :=
    byteArray_eq_of_data_eq (beq_iff_eq.mp hpin)
  have hdec : decodeKey vkBytes = some key := by
    rw [← hbytes]
    exact formalKeyOfCertOf_decode hk
  have hcl : ConsumerKeyCheck.aggregationClaimLength ≤ max 3 (maxLookupLen key) :=
    of_decide_eq_true hclaim
  obtain ⟨hcommit, L, hunit⟩ := programLink_unit_of_checks hb hex hk hsys hchk
  exact ⟨hprog, hprep, hbytes, hdec, hdig, hbytes ▸ hdig, hkeyOk, hcl, himp, hcommit, L, hunit⟩

/-- Bundled-Boolean wrapper of `fixedAggrDigestLink_of_checks` taking
`fixedAggrKeyChecksB = true`. -/
theorem fixedAggrDigestLink_of_keyChecksB
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {ex : Execution.Export Fp} {entryIdx : ℕ}
    {key : Key} {sys : System Goldilocks Digest}
    {vkBytes pinnedVkDigest : ByteArray}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildExportedOf prep.environment.source "MultiStark::ix_aggr" groups = .ok ⟨id, cert⟩)
    (hex : prep.environment.source.exportExecution ["MultiStark::ix_aggr"] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    fixedAggrKeyChecksB key T vkBytes pinnedVkDigest = true →
      aggregateProgramWithIxvmKeyPure ixvmVk = .ok prog ∧
        Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep ∧
        encodeKey key = vkBytes ∧
        decodeKey vkBytes = some key ∧
        (Address.blake3Pure (encodeKey key)).hash = pinnedVkDigest ∧
        (Address.blake3Pure vkBytes).hash = pinnedVkDigest ∧
        keyOk key = true ∧
        ConsumerKeyCheck.aggregationClaimLength ≤ max 3 (maxLookupLen key) ∧
        (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
        key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
        ∃ L : DigestLink prep.environment.source "MultiStark::ix_aggr" key sys T entryIdx,
          L.result = .tuple [] := by
  intro T hkc
  simp only [fixedAggrKeyChecksB, Bool.and_eq_true] at hkc
  obtain ⟨⟨⟨⟨hvkEq, hpin⟩, hkeyOk⟩, hclaim⟩, himp⟩ := hkc
  exact fixedAggrDigestLink_of_checks hprog hprep hb hex hk hsys hchk hvkEq hpin hkeyOk hclaim himp

/-- When only pure-Lean BLAKE3 digest equality is checked against `pinnedVkDigest`
for both the Lean-derived key `encodeKey key` and a decoded pinned key `vkA`,
either the two encodings form a concrete BLAKE3 collision or `kA = key` carries
the unit `DigestLink` at `"MultiStark::ix_aggr"`. -/
theorem fixedAggrDigestLink_of_digestEq
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {groups : List (String × List String)} {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {ex : Execution.Export Fp} {entryIdx : ℕ}
    {key kA : Key} {sys : System Goldilocks Digest}
    {vkA pinnedVkDigest : ByteArray}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildExportedOf prep.environment.source "MultiStark::ix_aggr" groups = .ok ⟨id, cert⟩)
    (hex : prep.environment.source.exportExecution ["MultiStark::ix_aggr"] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true)
    (hdecA : decodeKey vkA = some kA)
    (hkeyPin : (Address.blake3Pure (encodeKey key)).hash = pinnedVkDigest)
    (hvkPin : (Address.blake3Pure vkA).hash = pinnedVkDigest) :
    (encodeKey key ≠ vkA ∧
      (Address.blake3Pure (encodeKey key)).hash = (Address.blake3Pure vkA).hash) ∨
      (encodeKey key = vkA ∧ kA = key ∧
        aggregateProgramWithIxvmKeyPure ixvmVk = .ok prog ∧
        Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep ∧
        let T := FixedTables.fixedTrace sys
          (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
        kA.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
        ∃ L : DigestLink prep.environment.source "MultiStark::ix_aggr" kA sys T entryIdx,
          L.result = .tuple []) := by
  by_cases heq : encodeKey key = vkA
  · have hkA : kA = key := by
      have h1 : decodeKey (encodeKey key) = some key := formalKeyOfCertOf_decode hk
      rw [heq] at h1
      exact Option.some.inj (hdecA.symm.trans h1)
    subst hkA
    obtain ⟨hcommit, L, hunit⟩ := programLink_unit_of_checks hb hex hk hsys hchk
    exact .inr ⟨heq, rfl, hprog, hprep, hcommit, L, hunit⟩
  · exact .inl ⟨heq, hkeyPin.trans hvkPin.symm⟩

/-- info: 'WireBridge.FixedAggrLink.formalKeyOfCertOf_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms formalKeyOfCertOf_decode

/-- info: 'WireBridge.FixedAggrLink.fixedAggrLink_formalKey_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrLink_formalKey_of_checks

/-- info: 'WireBridge.FixedAggrLink.fixedAggrLink_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrLink_of_checks

/-- info: 'WireBridge.FixedAggrLink.fixedAggrLink_of_buildFromExport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrLink_of_buildFromExport

/-- info: 'WireBridge.FixedAggrLink.fixedAggrDigestLink_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrDigestLink_of_checks

/-- info: 'WireBridge.FixedAggrLink.fixedAggrDigestLink_of_keyChecksB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrDigestLink_of_keyChecksB

/-- info: 'WireBridge.FixedAggrLink.fixedAggrDigestLink_of_digestEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrDigestLink_of_digestEq

end WireBridge.FixedAggrLink
