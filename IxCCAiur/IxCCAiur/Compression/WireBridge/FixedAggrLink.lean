import MultiStark.FixedIxvmKey
import Ix.Address.Pure
import Ix.Cert.MultiStark.ConsumerKeyCheck
import Ix.Cert.MultiStark.FixedTables
import Ix.Cert.ProgramBridge.RootFacts
import IxCCAiur.Compression.WireBridge.CompiledVerifierIngress

/-! # Program-link wrappers for fixed-IxVM aggregation (`WireBridge.FixedAggrLink`)

Wraps `Ix.Cert.ProgramBridge.programLink_formalKey_of_checks`,
`Ix.Cert.ProgramBridge.programLink_unit_of_checks`, and
`Ix.Cert.ProgramBridge.programLink_formalKey_exact_fromCompiled` at entry
`"MultiStark::ix_aggr"`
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
* `fixedAggrKeyChecksWithUnsegB`, `fixedAggrKeyChecksWithUnsegB_iff`: extend
  `fixedAggrKeyChecksB` with `!Pinned.keyHasUnsegmentedRom key` and decompose
  the Boolean check into `fixedAggrKeyChecksB = true` and
  `Pinned.keyHasUnsegmentedRom key = false`.
* `fixedAggrLink_fromCompiled`, `fixedAggrDigestLink_fromCompiled`,
  `fixedAggrLink_fromCompiled_withUnseg`, `fixedAggrLink_of_rootChecks`:
  exact unit-result `DigestLink` wrappers over `buildFromCompiled` and any
  supplied execution export `ex` (such as
  `Aiur.Modules.Prepared.exportExecutionFromInlined` paired with
  `Aiur.Generic.specializeWithKey`, `Aiur.Inlining.prepareChecked`, and
  `Aiur.Trace.compileParallelChecked`).
-/

set_option autoImplicit false

namespace WireBridge.FixedAggrLink

open Aiur Aiur.Generic Aiur.Execution
open Cryptix.CertiFRI Cryptix.CertiFRI.P3
open Cryptix.CertiFRI.Exec.Stark (FixedTrace)
open Cryptix.CertiFRI.Stark (System)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey encodeKey)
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

/-- Executable key-check Boolean extending `fixedAggrKeyChecksB` with
`!Pinned.keyHasUnsegmentedRom key` (in addition to wire-byte parity, pure-Lean
BLAKE3 digest equality, `Pinned.keyOk`, the 18-word `KeyBounds.claimLenOk`, and
CertiFRI's `Profile.keyChecksPinnedImported`). -/
def fixedAggrKeyChecksWithUnsegB (key : Key) (T : FixedTrace Goldilocks)
    (vkBytes pinnedVkDigest : ByteArray) : Bool :=
  fixedAggrKeyChecksB key T vkBytes pinnedVkDigest &&
    !Pinned.keyHasUnsegmentedRom key

/-- `fixedAggrKeyChecksWithUnsegB` holds if and only if `fixedAggrKeyChecksB`
holds and `Pinned.keyHasUnsegmentedRom key = false`. -/
theorem fixedAggrKeyChecksWithUnsegB_iff (key : Key) (T : FixedTrace Goldilocks)
    (vkBytes pinnedVkDigest : ByteArray) :
    fixedAggrKeyChecksWithUnsegB key T vkBytes pinnedVkDigest = true ↔
      fixedAggrKeyChecksB key T vkBytes pinnedVkDigest = true ∧
        Pinned.keyHasUnsegmentedRom key = false := by
  simp only [fixedAggrKeyChecksWithUnsegB, Bool.and_eq_true, Bool.not_eq_true']

/-- Exact unit-result `DigestLink` for any fixed-IxVM aggregation program built
via `buildFromCompiled` (wrapping `programLink_formalKey_exact_fromCompiled`)
over any supplied execution export `ex`, including the keyed checked pipeline
`Aiur.Generic.specializeWithKey`, `Aiur.Inlining.prepareChecked`,
`Aiur.Modules.Prepared.exportExecutionFromInlined`, and
`Aiur.Trace.compileParallelChecked` (lifted to `Optimized.GenericArtifact` via
`Aiur.Trace.compileParallelChecked_eq` and `Aiur.Optimized.compile_valid`). -/
theorem fixedAggrLink_fromCompiled
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {specialized : Generic.Specialized prep.environment.source ["MultiStark::ix_aggr"]}
    {compiled : Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {entryIdx : ℕ} {key : Key} {sys : System Goldilocks Digest}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩)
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
        L.result = .tuple [] ∧
          (⟨L.id, L.cert⟩ :
            Σ i, CompiledCertOf prep.environment.source "MultiStark::ix_aggr" i) =
            ⟨id, cert⟩ := by
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hchk
  obtain ⟨hcommit, L, hunit, hcert⟩ := programLink_formalKey_exact_fromCompiled hb hk hsys
    (rootFactsOf_of_checks (rootChecksOfB_spec hchk))
  exact ⟨hprog, hprep, hcommit, L, hunit, hcert⟩

/-- `buildFromCompiled` companion of `fixedAggrDigestLink_of_keyChecksB`,
attaching wire-byte parity, pure-Lean BLAKE3 digest equality, `Pinned.keyOk`,
the 18-word `KeyBounds.claimLenOk`, and `Profile.keyChecksPinnedImported`
(bundled in `fixedAggrKeyChecksB`) to the exact unit-result `DigestLink`. -/
theorem fixedAggrDigestLink_fromCompiled
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {specialized : Generic.Specialized prep.environment.source ["MultiStark::ix_aggr"]}
    {compiled : Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {entryIdx : ℕ} {key : Key} {sys : System Goldilocks Digest}
    {vkBytes pinnedVkDigest : ByteArray}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩)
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
          L.result = .tuple [] ∧
            (⟨L.id, L.cert⟩ :
              Σ i, CompiledCertOf prep.environment.source "MultiStark::ix_aggr" i) =
              ⟨id, cert⟩ := by
  intro T hkc
  simp only [fixedAggrKeyChecksB, Bool.and_eq_true] at hkc
  obtain ⟨⟨⟨⟨hvkEq, hpin⟩, hkeyOk⟩, hclaim⟩, himp⟩ := hkc
  have hbytes : encodeKey key = vkBytes := byteArray_eq_of_data_eq (beq_iff_eq.mp hvkEq)
  have hdig : (Address.blake3Pure (encodeKey key)).hash = pinnedVkDigest :=
    byteArray_eq_of_data_eq (beq_iff_eq.mp hpin)
  have hdec : decodeKey vkBytes = some key := by
    rw [← hbytes]
    exact formalKeyOfCertOf_decode hk
  have hcl : ConsumerKeyCheck.aggregationClaimLength ≤ max 3 (maxLookupLen key) :=
    of_decide_eq_true hclaim
  obtain ⟨-, -, hcommit, L, hunit, hcert⟩ :=
    fixedAggrLink_fromCompiled hprog hprep hb hk hsys hchk
  exact ⟨hprog, hprep, hbytes, hdec, hdig, hbytes ▸ hdig, hkeyOk, hcl, himp,
    hcommit, L, hunit, hcert⟩

/-- `fixedAggrDigestLink_fromCompiled` strengthened with
`!Pinned.keyHasUnsegmentedRom key` via `fixedAggrKeyChecksWithUnsegB`. -/
theorem fixedAggrLink_fromCompiled_withUnseg
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {specialized : Generic.Specialized prep.environment.source ["MultiStark::ix_aggr"]}
    {compiled : Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {entryIdx : ℕ} {key : Key} {sys : System Goldilocks Digest}
    {vkBytes pinnedVkDigest : ByteArray}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hchk : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex))
      entryIdx = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    fixedAggrKeyChecksWithUnsegB key T vkBytes pinnedVkDigest = true →
      aggregateProgramWithIxvmKeyPure ixvmVk = .ok prog ∧
        Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep ∧
        encodeKey key = vkBytes ∧
        decodeKey vkBytes = some key ∧
        (Address.blake3Pure (encodeKey key)).hash = pinnedVkDigest ∧
        (Address.blake3Pure vkBytes).hash = pinnedVkDigest ∧
        keyOk key = true ∧
        Pinned.keyHasUnsegmentedRom key = false ∧
        ConsumerKeyCheck.aggregationClaimLength ≤ max 3 (maxLookupLen key) ∧
        (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
        key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
        ∃ L : DigestLink prep.environment.source "MultiStark::ix_aggr" key sys T entryIdx,
          L.result = .tuple [] ∧
            (⟨L.id, L.cert⟩ :
              Σ i, CompiledCertOf prep.environment.source "MultiStark::ix_aggr" i) =
              ⟨id, cert⟩ := by
  intro T hkc
  obtain ⟨hbase, hnoUnseg⟩ :=
    (fixedAggrKeyChecksWithUnsegB_iff key T vkBytes pinnedVkDigest).mp hkc
  obtain ⟨hp, hpr, hbytes, hdec, hdig, hdigVk, hkeyOk, hcl, himp,
    hcommit, L, hunit, hcert⟩ :=
    fixedAggrDigestLink_fromCompiled hprog hprep hb hk hsys hchk hbase
  exact ⟨hp, hpr, hbytes, hdec, hdig, hdigVk, hkeyOk, hnoUnseg, hcl, himp,
    hcommit, L, hunit, hcert⟩

/-- Convenience wrapper taking the exact derived-key Boolean conjunction evaluated
by `Tests/Ix/RootChecks.lean` (`fixedAggrMain`): `rootChecksOfB` at widths `[8, 8]`,
`key.toPinnedSystem.isSome`, `Pinned.keyOk`, `!Pinned.keyHasUnsegmentedRom`,
`FixedTables.programKeyBoundsOk`, 18-word `KeyBounds.claimLenOk`,
`Profile.keyChecksPinnedImported` against the compiled fixed trace `T`, and
wire-byte equality `encodeKey key == vkBytes` (where `vkBytes` is the `--vk` file
when given or `encodeKey key` otherwise). -/
theorem fixedAggrLink_of_rootChecks
    {ixvmVk : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {specialized : Generic.Specialized prep.environment.source ["MultiStark::ix_aggr"]}
    {compiled : Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Execution.Export Fp}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {entryIdx : ℕ} {key : Key} {vkBytes : ByteArray}
    (hprog : aggregateProgramWithIxvmKey ixvmVk = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hall :
      (let bc := certBytecodeOf cert ex
      rootChecksOfB cert [8, 8] (callableIndexFast bc) entryIdx &&
        key.toPinnedSystem.isSome &&
        keyOk key &&
        !Pinned.keyHasUnsegmentedRom key &&
        FixedTables.programKeyBoundsOk vkBytes &&
        KeyBounds.claimLenOk key ConsumerKeyCheck.aggregationClaimLength &&
        (match key.toPinnedSystem with
        | some pinnedSys =>
          let T := FixedTables.fixedTrace pinnedSys (fixedSourceOf ZMod.val bc).fixedTables
          (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true
        | none => false) &&
        (encodeKey key == vkBytes)) = true) :
    ∃ sys : System Goldilocks Digest,
      key.toPinnedSystem = some sys ∧
      let T := FixedTables.fixedTrace sys
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
      aggregateProgramWithIxvmKeyPure ixvmVk = .ok prog ∧
        Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep ∧
        encodeKey key = vkBytes ∧
        decodeKey vkBytes = some key ∧
        keyOk key = true ∧
        Pinned.keyHasUnsegmentedRom key = false ∧
        FixedTables.programKeyBoundsOk vkBytes = true ∧
        ConsumerKeyCheck.aggregationClaimLength ≤ max 3 (maxLookupLen key) ∧
        (aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
        key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
        ∃ L : DigestLink prep.environment.source "MultiStark::ix_aggr" key sys T entryIdx,
          L.result = .tuple [] ∧
            (⟨L.id, L.cert⟩ :
              Σ i, CompiledCertOf prep.environment.source "MultiStark::ix_aggr" i) =
              ⟨id, cert⟩ := by
  dsimp only at hall
  cases hsys : key.toPinnedSystem with
  | none => simp [hsys] at hall
  | some sys =>
    simp only [hsys, Option.isSome_some, Bool.and_true, Bool.and_eq_true, Bool.not_eq_true'] at hall
    obtain ⟨⟨⟨⟨⟨⟨hchk, hkeyOk⟩, hnoUnseg⟩, hbounds⟩, hclaim⟩, himp⟩, hvkEq⟩ := hall
    have hbytes : encodeKey key = vkBytes := byteArray_eq_of_data_eq (beq_iff_eq.mp hvkEq)
    have hkc : fixedAggrKeyChecksWithUnsegB key
        (FixedTables.fixedTrace sys
          (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        vkBytes (Address.blake3Pure (encodeKey key)).hash = true := by
      simp [fixedAggrKeyChecksWithUnsegB, fixedAggrKeyChecksB, hbytes, hkeyOk, hclaim, himp,
        hnoUnseg]
    obtain ⟨hp, hpr, -, hdec, -, -, -, -, hcl, -, hcommit, L, hunit, hcert⟩ :=
      fixedAggrLink_fromCompiled_withUnseg hprog hprep hb hk hsys hchk hkc
    exact ⟨sys, rfl, hp, hpr, hbytes, hdec, hkeyOk, hnoUnseg, hbounds, hcl, himp,
      hcommit, L, hunit, hcert⟩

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

/-- info: 'WireBridge.FixedAggrLink.fixedAggrKeyChecksWithUnsegB_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrKeyChecksWithUnsegB_iff

/-- info: 'WireBridge.FixedAggrLink.fixedAggrLink_fromCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrLink_fromCompiled

/-- info: 'WireBridge.FixedAggrLink.fixedAggrDigestLink_fromCompiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrDigestLink_fromCompiled

/-- info: 'WireBridge.FixedAggrLink.fixedAggrLink_fromCompiled_withUnseg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrLink_fromCompiled_withUnseg

/-- info: 'WireBridge.FixedAggrLink.fixedAggrLink_of_rootChecks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedAggrLink_of_rootChecks

end WireBridge.FixedAggrLink
