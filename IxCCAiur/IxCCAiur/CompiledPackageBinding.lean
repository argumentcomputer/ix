import Ix.Cert.ProgramBridge.RootFacts
import Ix.Cert.MultiStark.ConsumerKeyCheck
import IxCCAiur.Compression.WireBridge.CompiledVerifierIngress
import IxCCAiur.ArtifactReplay
import IxCC.Ixon.Address

/-! # Serialized `.ixa` package and pinned-key binding for compiled two-digest entries

Binds a serialized `.ixa` program package (`packageBytes`), its verifying key (`vkBytes`),
and its fixed-table source (`sourceBytes`) to a certified `ProgramBridge.CompiledCertOf` over
a prepared `Aiur.Generic.Source Fp`:

1. `encodeCompiledPackage` / `checkCompiledPackageBytes` reconstructs the exact `.ixa` bytes
   from the certified inlined program, depth configuration, structural measures, and grouping
   plan, checking byte-for-byte equality with `packageBytes`;
2. `checkCompiledPackagePin` additionally checks pure-Lean BLAKE3 digests of `packageBytes`
   and `vkBytes`, `FixedTables.Source.ofBytes` agreement with `FormalKey.fixedSourceOf` of the
   certificate's depth bytecode, and `ConsumerKeyCheck.consumerKeyCheck` at claim length `18`
   (the two-digest ABI of both the compiled recursive verifier and the compiled aggregator);
3. `compiled_package_unit_call_bound` and `compiled_package_consumer_bound` instantiate
   `ProgramBridge.programLink_unit_of_checks` and `CompiledVerifierIngress.unit_call_bound`
   to lift any `EvalFn source.world entry`-level consumer theorem directly to
   `CompiledVerifierIngress.NativeBound`. -/

set_option autoImplicit false

namespace IxCC.AiurBackend.CompiledPackageBinding

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 callableIndexFast)
open IxCC.AiurBackend.CompiledVerifierIngress

/-- Reconstruct the serialized `.ixa` program package bytes from a `CompiledCertOf` and its
execution export, checking depth metadata and callable ID agreement. -/
def encodeCompiledPackage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) : Except String ByteArray := do
  let code := cert.compiled.inlined.program
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let (derived, structural, bytecode) ←
    Aiur.Trace.exportBytecode modulus code cert.compiled.artifact cert.prepared ex
  unless derived == cert.cfg && structural == cert.measures do
    throw "compiled package depth metadata differs"
  let names := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  unless names.zipIdx.all (fun (nm, pos) => id nm == .ok pos) do
    throw "compiled package callable IDs differ"
  let trace ← Aiur.Trace.exportSelectedTrace .narrow modulus ZMod.val code cert.compiled.artifact
    cert.prepared ex.bytecode cert.cfg cert.measures bytecode cert.plan
  Aiur.Artifact.package { ex with bytecode } modulus ZMod.val (some trace)

/-- Byte-for-byte check that `packageBytes` equals the canonical serialized `.ixa` package of
`(cert, ex)`. -/
def checkCompiledPackageBytes {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) (packageBytes : ByteArray) : Bool :=
  match encodeCompiledPackage cert ex with
  | .ok expected => expected.data == packageBytes.data
  | .error _ => false

theorem checkCompiledPackageBytes_iff {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) (packageBytes : ByteArray) :
    checkCompiledPackageBytes cert ex packageBytes = true ↔
      encodeCompiledPackage cert ex = .ok packageBytes := by
  unfold checkCompiledPackageBytes
  cases h : encodeCompiledPackage cert ex with
  | error _ => simp
  | ok expected => cases expected; cases packageBytes; simp

private def sourceEqB (a b : FixedTables.Source) : Bool :=
  a.tables == b.tables && a.maps == b.maps

private theorem sourceEqB_iff (a b : FixedTables.Source) :
    sourceEqB a b = true ↔ a = b := by
  cases a; cases b
  simp [sourceEqB]

/-- Decidable check binding a compiled two-digest `.ixa` package, its verifying key, and its
fixed-table source to `(cert, ex)` and pinned BLAKE3 digests. -/
def checkCompiledPackagePin {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp)
    (packageBytes vkBytes sourceBytes : ByteArray)
    (pinnedPkgDigest pinnedVkDigest : Ixon.Address) : Bool :=
  checkCompiledPackageBytes cert ex packageBytes &&
  (Ixon.Address.blake3Pure packageBytes == pinnedPkgDigest) &&
  (Ixon.Address.blake3Pure vkBytes == pinnedVkDigest) &&
  (match FixedTables.Source.ofBytes sourceBytes with
   | some src => sourceEqB src (fixedSourceOf ZMod.val (certBytecodeOf cert ex))
   | none => false) &&
  ConsumerKeyCheck.consumerKeyCheck ConsumerKeyCheck.aggregationClaimLength vkBytes sourceBytes

/-- Unpacked guarantees of `checkCompiledPackagePin`. -/
structure PackagePinFacts {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp)
    (packageBytes vkBytes sourceBytes : ByteArray)
    (pinnedPkgDigest pinnedVkDigest : Ixon.Address) : Prop where
  packageEncoded : encodeCompiledPackage cert ex = .ok packageBytes
  pkgDigestEq : Ixon.Address.blake3Pure packageBytes = pinnedPkgDigest
  vkDigestEq : Ixon.Address.blake3Pure vkBytes = pinnedVkDigest
  sourceDecoded : FixedTables.Source.ofBytes sourceBytes =
    some (fixedSourceOf ZMod.val (certBytecodeOf cert ex))
  consumerChecked : ConsumerKeyCheck.consumerKeyCheck
    ConsumerKeyCheck.aggregationClaimLength vkBytes sourceBytes = true

theorem checkCompiledPackagePin_spec {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {packageBytes vkBytes sourceBytes : ByteArray}
    {pinnedPkgDigest pinnedVkDigest : Ixon.Address}
    (h : checkCompiledPackagePin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    PackagePinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest := by
  unfold checkCompiledPackagePin at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hpkg, hdp⟩, hdv⟩, hsrc⟩, hcons⟩ := h
  have hsrcEq : FixedTables.Source.ofBytes sourceBytes =
      some (fixedSourceOf ZMod.val (certBytecodeOf cert ex)) := by
    cases hs : FixedTables.Source.ofBytes sourceBytes with
    | none => simp [hs] at hsrc
    | some src =>
      simp only [hs, sourceEqB_iff] at hsrc
      rw [hsrc]
  exact ⟨(checkCompiledPackageBytes_iff cert ex packageBytes).mp hpkg, hdp, hdv, hsrcEq, hcons⟩

/-- **Compiled Package-to-NativeBound Theorem for Two-Digest Entries:**
From runnable compilation, root, package-pin, and consumer key checks over a prepared
`source : Generic.Source Fp` (such as `linked.prepared.environment.source`), establishes:
- exact `.ixa` serialization and BLAKE3 digest pins for both `.ixa` and verifying key;
- consumer claim-length check (`18 ≤ max 3 (maxLookupLen key)`);
- `DigestLink` with unit result;
- `CompiledVerifierIngress.NativeBound` bounding bad acceptance at `entry` on two public digests
  by the imported key's native tight Johnson bound. -/
theorem compiled_package_unit_call_bound
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes : ByteArray}
    {pinnedPkgDigest pinnedVkDigest : Ixon.Address}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledPackagePin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    PackagePinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.aggregationClaimLength ≤ max 3 (Pinned.maxLookupLen key) ∧
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
    (∃ L : DigestLink source entry key sys T entryIdx, L.result = .tuple []) ∧
    NativeBound key sys T entryIdx (fun a b => ∃ heap : Heap Fp, EvalFn source.world entry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap) := by
  have hfacts := checkCompiledPackagePin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  obtain ⟨hcommit, L, hunit⟩ := programLink_unit_of_checks hb hex hk hsys hroot
  exact ⟨hfacts, hclaimLen, hcommit, ⟨L, hunit⟩,
    unit_call_bound hdec hsys himported L hunit⟩

/-- **Consumer-Parameterized Package-to-NativeBound Theorem for Two-Digest Entries:**
Composes `compiled_package_unit_call_bound` with any compiler backward-soundness theorem
`consume : (∃ heap, EvalFn source.world entry [digest8Value a, digest8Value b] [] (.tuple []) heap) → post a b`
to obtain `CompiledVerifierIngress.NativeBound key sys T entryIdx post` directly over the
pinned serialized `.ixa` package and verifying key. -/
theorem compiled_package_consumer_bound
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes : ByteArray}
    {pinnedPkgDigest pinnedVkDigest : Ixon.Address}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledPackagePin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (post : Digest8 → Digest8 → Prop)
    (consume : ∀ {a b : Digest8} {heap : Heap Fp},
      EvalFn source.world entry
        [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] (.tuple []) heap →
      post a b) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    NativeBound key sys T entryIdx post := by
  have hfacts := checkCompiledPackagePin_spec hpin
  obtain ⟨hprogKey, key', hdec', _⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  obtain ⟨_, L, hunit⟩ := programLink_unit_of_checks hb hex hk hsys hroot
  exact imported_consumer_bound hdec hsys himported post fun batch => by
    obtain ⟨heap, ev⟩ := unit_call L hunit batch
    exact consume ev

end IxCC.AiurBackend.CompiledPackageBinding
