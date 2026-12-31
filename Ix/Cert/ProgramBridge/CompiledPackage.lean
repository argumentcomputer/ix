import Ix.Cert.ProgramBridge.RootFacts
import Ix.Cert.ProgramBridge.CompiledPackageChecks

set_option autoImplicit false

/-! # Serialized `.ixa` Package and Pinned-Key Binding for Compiled IxVM

Binds a serialized `.ixa` program package (`packageBytes`), its verifying key (`vkBytes`),
and its fixed-table source (`sourceBytes`) to a certified `ProgramBridge.CompiledCertOf` over
a prepared `Aiur.Generic.Source Fp` for the single-digest (`[Field; 16]`, claim length `18`)
compiled IxVM entry ABI. Here `ixvmClaimLengthV7` identifies the statement width only.
The `Wire.Key` / `consumerKeyCheck` theorems still use the legacy CertiFRI verifier.

* `tuplePubOfDigest16`, `digest16Value`, and `ProgramLink.toDigest16` transport a `TuplePub [16]`
  `ProgramLink` onto `Ix.Cert.IxVMBridge.Digest16`, matching `IxVM.Refinement.digestValue`
  (`fun d => [.tuple (List.ofFn fun i => .field (d i))]`) definitionally.
* `encodeCompiledIxVMPackage` / `checkCompiledIxVMPackageBytes` reconstructs the canonical
  `.ixa` artifact via `Aiur.Artifact.package` from `(cert, ex)` after checking depth metadata,
  callable IDs, and narrow trace export, and verifies byte-for-byte equality with `packageBytes`.
* `checkCompiledIxVMKeyPin` checks exact `.ixa` package encoding, pure-Lean BLAKE3 digest pins
  for both `packageBytes` and `vkBytes`, `FixedTables.Source.ofBytes` agreement with
  `FormalKey.fixedSourceOf` of the certificate's depth bytecode, and
  `ConsumerKeyCheck.consumerKeyCheck ConsumerKeyCheck.ixvmClaimLengthV7` (claim length `18`).
* `compiledIxVMLink_of_checks` instantiates `ProgramBridge.programLink_unit_of_checks` at
  `widths = [16]` and delivers `IxVMKeyPinFacts` together with a `ProgramLink` over `Digest16`
  with `L.result = .tuple []`, `keyChecksPinnedImported = true`, and
  `preprocessedCommit = some #[fixedRoot sys T]`.
-/

namespace Ix.Cert.ProgramBridge

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.IxVMBridge (Digest16 callableIndexFast)

/-! ## `Digest16` ↔ `TuplePub [16]` Transport -/

/-- Embed an 16-word Goldilocks digest as a `TuplePub [16]` public input. -/
def tuplePubOfDigest16 (d : Digest16) : TuplePub [16] :=
  ⟨[List.ofFn d], by simp⟩

/-- The source value of a `[Field; 16]` digest argument, definitionally equal to
`IxVM.Refinement.digestValue`. -/
def digest16Value (d : Digest16) : SourceValue Fp :=
  .tuple (List.ofFn fun i => .field (d i))

theorem tupleArgs_tuplePubOfDigest16 (d : Digest16) :
    tupleArgs (tuplePubOfDigest16 d) = [digest16Value d] := by
  simp [tupleArgs, tuplePubOfDigest16, digest16Value]

theorem tupleWords_tuplePubOfDigest16 (d : Digest16) :
    tupleWords (tuplePubOfDigest16 d) = List.ofFn d := by
  simp [tupleWords, tuplePubOfDigest16]

/-- Pull back a `ProgramLink` over `TuplePub [16]` to `Digest16` using `[digest16Value d]`. -/
def ProgramLink.toDigest16 {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Goldilocks} {idx : ℕ}
    (L : ProgramLink source entry key sys T idx
      (tupleArgs (widths := [16])) (tupleWords (widths := [16]))) :
    ProgramLink source entry key sys T idx (fun d => [digest16Value d]) (fun d => List.ofFn d) where
  id := L.id
  cert := L.cert
  callableId := L.callableId
  idOk := L.idOk
  fixedMaps := L.fixedMaps
  romWidths := L.romWidths
  names := L.names
  romNodup := L.romNodup
  romWidthsLt := L.romWidthsLt
  memWidth := L.memWidth
  enables := L.enables
  keyRom := L.keyRom
  sem := L.sem
  fixedSem := L.fixedSem
  romLanes := L.romLanes
  rootOf d := L.rootOf (tuplePubOfDigest16 d)
  wiresOf d := L.wiresOf (tuplePubOfDigest16 d)
  output := L.output
  result := L.result
  signed d := L.signed (tuplePubOfDigest16 d)
  rooted d := L.rooted (tuplePubOfDigest16 d)
  outside d := L.outside (tuplePubOfDigest16 d)
  arguments d := by
    rw [← tupleArgs_tuplePubOfDigest16]
    exact L.arguments (tuplePubOfDigest16 d)
  decoded := L.decoded
  rootEncode d := by
    rw [← tupleWords_tuplePubOfDigest16]
    exact L.rootEncode (tuplePubOfDigest16 d)
  shaped d := L.shaped (tuplePubOfDigest16 d)
  ctxEmpty d := L.ctxEmpty (tuplePubOfDigest16 d)

/-! ## Serialized `.ixa` Package & Pinned-Key Checks -/

/-- Reconstruct the canonical serialized `.ixa` program package bytes from a `CompiledCertOf` and
its execution export, checking depth metadata and callable ID agreement. -/
def encodeCompiledIxVMPackage {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) : Except String ByteArray := do
  let code := cert.compiled.inlined.program
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let (derived, structural, bytecode) ←
    Aiur.Trace.exportBytecode modulus code cert.compiled.artifact cert.prepared ex
  unless derived == cert.cfg && structural == cert.measures do
    throw "compiled IxVM package depth metadata differs"
  let names := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  unless names.zipIdx.all (fun (nm, pos) => id nm == .ok pos) do
    throw "compiled IxVM package callable IDs differ"
  let trace ← Aiur.Trace.exportSelectedTrace .narrow modulus ZMod.val code cert.compiled.artifact
    cert.prepared ex.bytecode cert.cfg cert.measures bytecode cert.plan
  Aiur.Artifact.package { ex with bytecode } modulus ZMod.val (some trace)

/-- Byte-for-byte check that `packageBytes` equals the canonical serialized `.ixa` package of
`(cert, ex)`. -/
def checkCompiledIxVMPackageBytes {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) (packageBytes : ByteArray) : Bool :=
  match encodeCompiledIxVMPackage cert ex with
  | .ok expected => expected.data == packageBytes.data
  | .error _ => false

theorem checkCompiledIxVMPackageBytes_iff {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) (packageBytes : ByteArray) :
    checkCompiledIxVMPackageBytes cert ex packageBytes = true ↔
      encodeCompiledIxVMPackage cert ex = .ok packageBytes := by
  unfold checkCompiledIxVMPackageBytes
  cases h : encodeCompiledIxVMPackage cert ex with
  | error _ => simp
  | ok expected => cases expected; cases packageBytes; simp

private theorem ixvmSourceEqB_iff (a b : FixedTables.Source) :
    ixvmSourceEqB a b = true ↔ a = b := by
  cases a; cases b
  simp [ixvmSourceEqB]

private theorem byteArray_eq_of_data_eq {a b : ByteArray} (h : a.data = b.data) : a = b := by
  cases a; cases b; cases h; rfl

/-- Decidable check binding a compiled IxVM `.ixa` package, its verifying key, and its
fixed-table source to `(cert, ex)`, pinned pure-Lean BLAKE3 digests for both `.ixa` and verifying
key, and `consumerKeyCheck` at `ixvmClaimLengthV7 = 18`. -/
def checkCompiledIxVMKeyPin {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) : Bool :=
  checkCompiledIxVMPackageBytes cert ex packageBytes &&
  ((Blake3.Pure.hash packageBytes).val.data == pinnedPkgDigest.data) &&
  ((Blake3.Pure.hash vkBytes).val.data == pinnedVkDigest.data) &&
  (match FixedTables.Source.ofBytes sourceBytes with
   | some src => ixvmSourceEqB src (fixedSourceOf ZMod.val (certBytecodeOf cert ex))
   | none => false) &&
  ConsumerKeyCheck.consumerKeyCheck ConsumerKeyCheck.ixvmClaimLengthV7 vkBytes sourceBytes

/-- Unpacked guarantees of `checkCompiledIxVMKeyPin`. -/
structure IxVMKeyPinFacts {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) : Prop where
  packageEncoded : encodeCompiledIxVMPackage cert ex = .ok packageBytes
  pkgDigestEq : (Blake3.Pure.hash packageBytes).val = pinnedPkgDigest
  vkDigestEq : (Blake3.Pure.hash vkBytes).val = pinnedVkDigest
  sourceDecoded : FixedTables.Source.ofBytes sourceBytes =
    some (fixedSourceOf ZMod.val (certBytecodeOf cert ex))
  consumerChecked : ConsumerKeyCheck.consumerKeyCheck
    ConsumerKeyCheck.ixvmClaimLengthV7 vkBytes sourceBytes = true

theorem checkCompiledIxVMKeyPin_spec {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (h : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest := by
  unfold checkCompiledIxVMKeyPin at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hpkg, hdp⟩, hdv⟩, hsrc⟩, hcons⟩ := h
  have hsrcEq : FixedTables.Source.ofBytes sourceBytes =
      some (fixedSourceOf ZMod.val (certBytecodeOf cert ex)) := by
    cases hs : FixedTables.Source.ofBytes sourceBytes with
    | none => simp [hs] at hsrc
    | some src =>
      simp only [hs, ixvmSourceEqB_iff] at hsrc
      rw [hsrc]
  exact ⟨(checkCompiledIxVMPackageBytes_iff cert ex packageBytes).mp hpkg,
    byteArray_eq_of_data_eq hdp, byteArray_eq_of_data_eq hdv, hsrcEq, hcons⟩

/-- **Compiled IxVM Package & Key-Pin to `ProgramLink` Theorem**:
from runnable compilation, root, package-pin, and consumer key checks over a prepared
`source : Generic.Source Fp` (such as `prepared.environment.source`), establishes:
- exact `.ixa` serialization and pure-Lean BLAKE3 digest pins for both `.ixa` and verifying key;
- fixed-table source parity with `fixedSourceOf` of the certificate's depth bytecode;
- consumer claim-length check (`18 ≤ max 3 (maxLookupLen key)`);
- CertiFRI imported pinned key check `keyChecksPinnedImported` on the fixed trace `T`;
- `key.preprocessedCommit = some #[fixedRoot sys T]`;
- a `ProgramLink` over `Digest16` (with argument encoding `[digest16Value d]`) and unit result
  `L.result = .tuple []`, ready to plug directly into
  `Ix.Cert.IxVMBridge.compiled_ixvm_two_run_soundness_bounded`. -/
theorem compiledIxVMLink_of_checks
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : CompiledCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, cert⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertOf cert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB cert [16] (callableIndexFast (certBytecodeOf cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPin cert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    IxVMKeyPinFacts cert ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
    ∃ L : ProgramLink source entry key sys T entryIdx (fun d => [digest16Value d]) (fun d => List.ofFn d),
      L.result = .tuple [] := by
  have hfacts := checkCompiledIxVMKeyPin_spec hpin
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
  exact ⟨hfacts, hclaimLen, himported, hcommit, ⟨L.toDigest16, hunit⟩⟩

/-! ## Per-Chip Degree-Budget `.ixa` Package & Pinned-Key Binding -/

/-- `encodeCompiledIxVMPackage` is definitionally `encodeCompiledIxVMPackageWithReplays` at
`replays = none`. -/
theorem encodeCompiledIxVMPackage_eq_withReplays_none {source : Generic.Source Fp}
    {entry : String} {id : String → Except String Nat}
    (cert : CompiledCertOf source entry id) (ex : Aiur.Execution.Export Fp) :
    encodeCompiledIxVMPackage cert ex = encodeCompiledIxVMPackageWithReplays cert ex none :=
  rfl

theorem checkCompiledIxVMPackageBytesPerChip_iff {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (pc : CompiledCertOfPerChip source entry id)
    (ex : Aiur.Execution.Export Fp) (packageBytes : ByteArray) :
    checkCompiledIxVMPackageBytesPerChip pc ex packageBytes = true ↔
      encodeCompiledIxVMPackagePerChip pc ex = .ok packageBytes := by
  unfold checkCompiledIxVMPackageBytesPerChip
  cases h : encodeCompiledIxVMPackagePerChip pc ex with
  | error _ => simp
  | ok expected => cases expected; cases packageBytes; simp

/-- Unpacked guarantees of `checkCompiledIxVMKeyPinPerChip`. -/
structure IxVMKeyPinFactsPerChip {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (pc : CompiledCertOfPerChip source entry id)
    (ex : Aiur.Execution.Export Fp)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) : Prop where
  packageEncoded : encodeCompiledIxVMPackagePerChip pc ex = .ok packageBytes
  pkgDigestEq : (Blake3.Pure.hash packageBytes).val = pinnedPkgDigest
  vkDigestEq : (Blake3.Pure.hash vkBytes).val = pinnedVkDigest
  sourceDecoded : FixedTables.Source.ofBytes sourceBytes =
    some (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex))
  consumerChecked : ConsumerKeyCheck.consumerKeyCheck
    ConsumerKeyCheck.ixvmClaimLengthV7 vkBytes sourceBytes = true

theorem checkCompiledIxVMKeyPinPerChip_spec {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Aiur.Execution.Export Fp}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (h : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest
      pinnedVkDigest := by
  unfold checkCompiledIxVMKeyPinPerChip at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hpkg, hdp⟩, hdv⟩, hsrc⟩, hcons⟩ := h
  have hsrcEq : FixedTables.Source.ofBytes sourceBytes =
      some (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)) := by
    cases hs : FixedTables.Source.ofBytes sourceBytes with
    | none => simp [hs] at hsrc
    | some src =>
      simp only [hs, ixvmSourceEqB_iff] at hsrc
      rw [hsrc]
  exact ⟨(checkCompiledIxVMPackageBytesPerChip_iff pc ex packageBytes).mp hpkg,
    byteArray_eq_of_data_eq hdp, byteArray_eq_of_data_eq hdv, hsrcEq, hcons⟩

/-- Unpack `checkCompiledIxVMKeyPinPerChip` together with `decodeKey`, `toPinnedSystem`, and
`noFixedOk = false` into `IxVMKeyPinFactsPerChip`, the claim-length check, and CertiFRI's
`keyChecksPinnedImported`. Works for any entry ABI (both `[Field; 16]` tuple and 16-scalar-field
`--params-entry`). -/
theorem compiledIxVMKeyPinPerChip_facts_of_checks
    {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Aiur.Execution.Export Fp}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true := by
  have hfacts := checkCompiledIxVMKeyPinPerChip_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  exact ⟨hfacts, hclaimLen, himported⟩

/-- **Generalized Per-Chip Compiled Package & Key-Pin to Exact `ProgramLink` Theorem**
(parameterized by `hid : id = buildIdOf (certBytecodeOf pc.cert ex)` and arbitrary `Digest16`
argument encoding `argsOf` / `RootFactsOf`, so both `[Field; 16]` tuple and 16-scalar-field
`rootChecksFields16B` ABIs plug in directly). -/
theorem compiled_package_sound_of_id_per_chip
    {source : Generic.Source Fp} {entry : String}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hid : id = FormalKey.buildIdOf (certBytecodeOf pc.cert ex))
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf pc.cert (FormalKey.callableIndexOf (certBytecodeOf pc.cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
    ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
      L.result = R.result ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, pc.cert⟩ := by
  obtain ⟨hfacts, hclaimLen, himported⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsys hdec hfixed hpin
  obtain ⟨hcommit, L, hres, hcert⟩ := programLink_formalKey_exact_of_id hid hk hsys R
  exact ⟨hfacts, hclaimLen, himported, hcommit, ⟨L, hres, hcert⟩⟩

/-- **Per-Chip Compiled Package & Key-Pin to Exact `ProgramLink` Theorem** from
`buildFromExportPerChip` over any execution export `ex` (such as
`Modules.Prepared.exportExecutionFromInlined`), supporting arbitrary `Digest16` argument
encodings (including 16-scalar-field `rootChecksFields16B`). -/
theorem compiled_package_sound_fromExport_per_chip
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {ex : Aiur.Execution.Export Fp} {pCfg : PerChipConfig}
    {argsOf : Digest16 → List (SourceValue Fp)}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {entryIdx : Nat} {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf pc.cert (FormalKey.callableIndexOf (certBytecodeOf pc.cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
    ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
      L.result = R.result ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, pc.cert⟩ :=
  compiled_package_sound_of_id_per_chip (buildFromExportPerChip_id hb) hk hsys hdec hfixed R hpin

/-- **Per-Chip Compiled Package & Key-Pin to Exact `ProgramLink` Theorem** from
`buildExportedOfPerChip`, supporting arbitrary `Digest16` argument encodings (including
16-scalar-field `rootChecksFields16B`). -/
theorem compiled_package_sound_per_chip
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {pCfg : PerChipConfig} {argsOf : Digest16 → List (SourceValue Fp)}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (R : RootFactsOf pc.cert (FormalKey.callableIndexOf (certBytecodeOf pc.cert ex))
      entryIdx argsOf (fun d => List.ofFn d))
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
    ∃ L : ProgramLink source entry key sys T entryIdx argsOf (fun d => List.ofFn d),
      L.result = R.result ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, pc.cert⟩ := by
  obtain ⟨ex', hex', hid⟩ := buildExportedOfPerChip_id hb
  rw [hex] at hex'
  cases hex'
  exact compiled_package_sound_of_id_per_chip hid hk hsys hdec hfixed R hpin

/-- Per-chip degree-budget companion to `compiledIxVMLink_of_checks` from
`buildFromExportPerChip` (for the `[Field; 16]` tuple ABI, with arbitrary `ex` such as
`Modules.Prepared.exportExecutionFromInlined`). -/
theorem compiledIxVMLink_of_checks_fromExport_perChip
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {ex : Aiur.Execution.Export Fp} {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {entryIdx : Nat} {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip source entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB pc.cert [16] (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
    ∃ L : ProgramLink source entry key sys T entryIdx (fun d => [digest16Value d]) (fun d => List.ofFn d),
      L.result = .tuple [] ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, pc.cert⟩ := by
  obtain ⟨hfacts, hclaimLen, himported⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsys hdec hfixed hpin
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hroot
  obtain ⟨hcommit, L, hunit, hcert⟩ := programLink_formalKey_exact_fromExport_perChip hb hk hsys
    (rootFactsOf_of_checks (rootChecksOfB_spec hroot))
  exact ⟨hfacts, hclaimLen, himported, hcommit, ⟨L.toDigest16, hunit, hcert⟩⟩

/-- Per-chip degree-budget companion to `compiledIxVMLink_of_checks` from
`buildExportedOfPerChip` (for the `[Field; 16]` tuple ABI). -/
theorem compiledIxVMLink_of_checks_perChip
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat} {pc : CompiledCertOfPerChip source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOfPerChip source entry groups pCfg = .ok ⟨id, pc⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB pc.cert [16] (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables
    IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
    ∃ L : ProgramLink source entry key sys T entryIdx (fun d => [digest16Value d]) (fun d => List.ofFn d),
      L.result = .tuple [] ∧
      (⟨L.id, L.cert⟩ : Σ i, CompiledCertOf source entry i) = ⟨id, pc.cert⟩ := by
  obtain ⟨hfacts, hclaimLen, himported⟩ :=
    compiledIxVMKeyPinPerChip_facts_of_checks hsys hdec hfixed hpin
  rw [Ix.Cert.IxVMBridge.callableIndexFast_eq] at hroot
  obtain ⟨hcommit, L, hunit, hcert⟩ := programLink_formalKey_exact_perChip hb hex hk hsys
    (rootFactsOf_of_checks (rootChecksOfB_spec hroot))
  exact ⟨hfacts, hclaimLen, himported, hcommit, ⟨L.toDigest16, hunit, hcert⟩⟩

/-! ## Vectorized Compiled IxVM Package & Key-Pin Bridge -/

/-- Pull back a `VectorizedProgramLink` over `TuplePub [16]` to `Digest16`. -/
def VectorizedProgramLink.toDigest16 {source : Generic.Source Fp} {entry : String}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Goldilocks} {idx : ℕ}
    (L : VectorizedProgramLink source entry key sys T idx
      (tupleArgs (widths := [16])) (tupleWords (widths := [16]))) :
    VectorizedProgramLink source entry key sys T idx (fun d => [digest16Value d])
      (fun d => List.ofFn d) where
  id := L.id
  vcert := L.vcert
  callableId := L.callableId
  idOk := L.idOk
  fixedMaps := L.fixedMaps
  romWidths := L.romWidths
  names := L.names
  romNodup := L.romNodup
  romWidthsLt := L.romWidthsLt
  memWidth := L.memWidth
  enables := L.enables
  keyRom := L.keyRom
  fnLanes := L.fnLanes
  sem := L.sem
  fixedSem := L.fixedSem
  romLanes := L.romLanes
  rootOf d := L.rootOf (tuplePubOfDigest16 d)
  wiresOf d := L.wiresOf (tuplePubOfDigest16 d)
  output := L.output
  result := L.result
  signed d := L.signed (tuplePubOfDigest16 d)
  rooted d := L.rooted (tuplePubOfDigest16 d)
  outside d := L.outside (tuplePubOfDigest16 d)
  arguments d := by
    rw [← tupleArgs_tuplePubOfDigest16]
    exact L.arguments (tuplePubOfDigest16 d)
  decoded := L.decoded
  rootEncode d := by
    rw [← tupleWords_tuplePubOfDigest16]
    exact L.rootEncode (tuplePubOfDigest16 d)
  shaped d := L.shaped (tuplePubOfDigest16 d)
  ctxEmpty d := L.ctxEmpty (tuplePubOfDigest16 d)

/-- Reconstruct the canonical serialized `.ixa` program package bytes from a
`CompiledVectorizedCertOf` and its execution export, emitting trace plan v3 when
`vcert.entries.isEmpty` and v4 with the trailing certified `(chipName, lanes)` list otherwise
(byte-for-byte identical to `Aiur.Trace.exportTraceSectionWithVectorize`). -/
def encodeCompiledIxVMPackageVectorized {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (vcert : CompiledVectorizedCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) : Except String ByteArray := do
  let cert := vcert.base
  let vplan := vcert.vplan
  let code := cert.compiled.inlined.program
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let (derived, structural, bytecode) ←
    Aiur.Trace.exportBytecode modulus code cert.compiled.artifact cert.prepared ex
  unless derived == cert.cfg && structural == cert.measures do
    throw "compiled IxVM vectorized package depth metadata differs"
  let names := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  unless names.zipIdx.all (fun (nm, pos) => id nm == .ok pos) do
    throw "compiled IxVM vectorized package callable IDs differ"
  let baseTrace ← Aiur.Trace.exportSelectedTrace .narrow modulus ZMod.val code cert.compiled.artifact
    cert.prepared ex.bytecode cert.cfg cert.measures bytecode cert.plan
  let trace ←
    if vplan.entries.isEmpty then pure baseTrace
    else do
      unless vplan.checkValidLanesCapped do
        throw s!"vectorization plan failed executable certificate check (max lanes {Aiur.Optimized.Vectorize.maxVectorizedLanes})"
      for e in vplan.entries do
        unless e.lanes * (e.orig.numVars + 2) < 65536 do
          throw s!"vectorized circuit {e.orig.name} exceeds Protocol v6 u16 main_width limit"
      let v3Hdr ← Aiur.Ixon.run (Aiur.Ixon.nat Aiur.Trace.planVersion)
      let v4Hdr ← Aiur.Ixon.run (Aiur.Ixon.nat Aiur.Trace.planVersionVectorized)
      unless baseTrace.size ≥ v3Hdr.size && (baseTrace.extract 0 v3Hdr.size).data == v3Hdr.data do
        throw "unexpected base trace plan version prefix"
      let vecTail ← Aiur.Ixon.run (Aiur.Ixon.list vplan.entries fun e =>
        Aiur.Trace.putVectorizedEntry e.orig.name e.lanes)
      pure (v4Hdr ++ baseTrace.extract v3Hdr.size baseTrace.size ++ vecTail)
  Aiur.Artifact.package { ex with bytecode } modulus ZMod.val (some trace)

/-- Byte-for-byte check that `packageBytes` equals the canonical serialized vectorized `.ixa`
package of `(vcert, ex)`. -/
def checkCompiledIxVMPackageVectorizedBytes {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (vcert : CompiledVectorizedCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) (packageBytes : ByteArray) : Bool :=
  match encodeCompiledIxVMPackageVectorized vcert ex with
  | .ok expected => expected.data == packageBytes.data
  | .error _ => false

theorem checkCompiledIxVMPackageVectorizedBytes_iff {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (vcert : CompiledVectorizedCertOf source entry id)
    (ex : Aiur.Execution.Export Fp) (packageBytes : ByteArray) :
    checkCompiledIxVMPackageVectorizedBytes vcert ex packageBytes = true ↔
      encodeCompiledIxVMPackageVectorized vcert ex = .ok packageBytes := by
  unfold checkCompiledIxVMPackageVectorizedBytes
  cases h : encodeCompiledIxVMPackageVectorized vcert ex with
  | error _ => simp
  | ok expected => cases expected; cases packageBytes; simp

/-- Decidable check binding a compiled vectorized IxVM `.ixa` package, its verifying key, and its
fixed-table source to `(vcert, ex)`, pinned pure-Lean BLAKE3 digests, and `consumerKeyCheck` at
`ixvmClaimLengthV7 = 18`. -/
def checkCompiledIxVMVectorizedKeyPin {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (vcert : CompiledVectorizedCertOf source entry id)
    (ex : Aiur.Execution.Export Fp)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) : Bool :=
  checkCompiledIxVMPackageVectorizedBytes vcert ex packageBytes &&
  ((Blake3.Pure.hash packageBytes).val.data == pinnedPkgDigest.data) &&
  ((Blake3.Pure.hash vkBytes).val.data == pinnedVkDigest.data) &&
  (match FixedTables.Source.ofBytes sourceBytes with
   | some src => ixvmSourceEqB src (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex))
   | none => false) &&
  ConsumerKeyCheck.consumerKeyCheck ConsumerKeyCheck.ixvmClaimLengthV7 vkBytes sourceBytes

/-- Unpacked guarantees of `checkCompiledIxVMVectorizedKeyPin`. -/
structure IxVMVectorizedKeyPinFacts {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (vcert : CompiledVectorizedCertOf source entry id)
    (ex : Aiur.Execution.Export Fp)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) : Prop where
  packageEncoded : encodeCompiledIxVMPackageVectorized vcert ex = .ok packageBytes
  pkgDigestEq : (Blake3.Pure.hash packageBytes).val = pinnedPkgDigest
  vkDigestEq : (Blake3.Pure.hash vkBytes).val = pinnedVkDigest
  sourceDecoded : FixedTables.Source.ofBytes sourceBytes =
    some (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex))
  consumerChecked : ConsumerKeyCheck.consumerKeyCheck
    ConsumerKeyCheck.ixvmClaimLengthV7 vkBytes sourceBytes = true

theorem checkCompiledIxVMVectorizedKeyPin_spec {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} {vcert : CompiledVectorizedCertOf source entry id}
    {ex : Aiur.Execution.Export Fp}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (h : checkCompiledIxVMVectorizedKeyPin vcert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    IxVMVectorizedKeyPinFacts vcert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest := by
  unfold checkCompiledIxVMVectorizedKeyPin at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hpkg, hdp⟩, hdv⟩, hsrc⟩, hcons⟩ := h
  have hsrcEq : FixedTables.Source.ofBytes sourceBytes =
      some (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex)) := by
    cases hs : FixedTables.Source.ofBytes sourceBytes with
    | none => simp [hs] at hsrc
    | some src =>
      simp only [hs, ixvmSourceEqB_iff] at hsrc
      rw [hsrc]
  exact ⟨(checkCompiledIxVMPackageVectorizedBytes_iff vcert ex packageBytes).mp hpkg,
    byteArray_eq_of_data_eq hdp, byteArray_eq_of_data_eq hdv, hsrcEq, hcons⟩

/-- **Vectorized Compiled IxVM Package & Key-Pin to `VectorizedProgramLink` Theorem**:
connects runnable compilation, root, package-pin, and consumer key checks directly into
`VectorizedProgramLink` over `Digest16` with unit result `L.result = .tuple []`. -/
theorem compiledIxVMVectorizedLink_of_checks
    {source : Generic.Source Fp} {entry : String} {groups : List (String × List String)}
    {id : String → Except String Nat} {vcert : CompiledVectorizedCertOf source entry id}
    {ex : Aiur.Execution.Export Fp} {entryIdx : Nat}
    {key : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildExportedOf source entry groups = .ok ⟨id, vcert.base⟩)
    (hex : source.exportExecution [entry] = .ok ex)
    (hk : formalKeyOfVectorizedCertOf vcert ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksOfB vcert.base [16] (callableIndexFast (certBytecodeOf vcert.base ex))
      entryIdx = true)
    (hpin : checkCompiledIxVMVectorizedKeyPin vcert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true) :
    let T := FixedTables.fixedTrace sys
      (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex)).fixedTables
    IxVMVectorizedKeyPinFacts vcert ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen key) ∧
    (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes T false true = true ∧
    key.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T] ∧
    ∃ L : VectorizedProgramLink source entry key sys T entryIdx (fun d => [digest16Value d])
        (fun d => List.ofFn d),
      L.result = .tuple [] := by
  have hfacts := checkCompiledIxVMVectorizedKeyPin_spec hpin
  obtain ⟨hprogKey, key', hdec', hclaimLen⟩ :=
    ConsumerKeyCheck.consumerKeyCheck_spec hfacts.consumerChecked
  have hkeyEq : key' = key := Option.some.inj (hdec'.symm.trans hdec)
  subst key'
  obtain ⟨key'', hdec'', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq2 : key'' = key := Option.some.inj (hdec''.symm.trans hdec)
  subst key''
  have himported :
      (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
        (FixedTables.fixedTrace sys
          (fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex)).fixedTables)
        false true = true := by
    rcases hbranch with ⟨hnf, _⟩ | ⟨_, sys', src', hsrc', hsys', himp⟩
    · rw [hfixed] at hnf; cases hnf
    · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hsys)
      subst hsysEq
      have hsrcEq : src' = fixedSourceOf ZMod.val (certBytecodeOf vcert.base ex) :=
        Option.some.inj (hsrc'.symm.trans hfacts.sourceDecoded)
      subst hsrcEq
      exact himp
  obtain ⟨hcommit, L, hunit⟩ := vectorizedProgramLink_unit_of_checks hb hex hk hsys hroot
  exact ⟨hfacts, hclaimLen, himported, hcommit, ⟨L.toDigest16, hunit⟩⟩

/-! ## Verify-Time Key-Only Check Soundness (`W7` / `R19` G3) -/

/-- Unpacked key-only guarantees of `verifyTimeKeyOnlyCheck` on `vkBytes` alone (without
fixed-table source bytes). Covers every key-only hypothesis of `PinnedSoundness`,
`ConsumerKeyCheck.consumerKeyCheck`, and CertiFRI's `keyChecksPinnedImported` /
`keyChecksPinnedNoFixed`. -/
structure VerifyTimeKeyOnlyFacts (claimLength : Nat) (vkBytes : ByteArray)
    (key : Key) (sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest) : Prop where
  decoded : decodeKey vkBytes = some key
  pinnedSys : key.toPinnedSystem = some sys
  wireOk : key.wireOk = true
  checkOk : key.check = true
  pinnedSysOk :
    Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk (Pinned.aiurProfile key) .binary sys false true = true
  pinnedGateOk : Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk (Pinned.aiurProfile key) sys = true
  commitShape :
    (Pinned.noFixedOk key = true ∧
      (Pinned.aiurProfile key).keyChecksPinnedNoFixed .binary key false true = true) ∨
    (Pinned.noFixedOk key = false ∧ ∃ root : Digest, key.preprocessedCommit = some #[root])
  keyOk : Pinned.keyOk key = true
  keyedBaseOk : Pinned.keyedBaseOk key = true
  keyedPlainOk : Pinned.keyedPlainOk key = true
  tensorKeyOk : KeyBounds.tensorKeyOk sys 3 = true
  claimLenLe : claimLength ≤ max 3 (Pinned.maxLookupLen key)
  logBlowup : key.params.logBlowup = 2
  numQueries : 128 ≤ key.params.numQueries
  queryPowBits : key.params.queryPowBits = 20

/-- Soundness of `verifyTimeKeyOnlyCheck`: discharges every key-only hypothesis of
`PinnedSoundness`, `KeyBounds`, and CertiFRI's `pinnedSysOk`/`pinnedGateOk` from `vkBytes` alone.
For no-fixed keys, this already discharges `keyChecksPinnedNoFixed`; for fixed-trace keys, only
the fixed-trace shape (`fixedTraceOk sys T`) and fixed-trace root commitment equality remain. -/
theorem verifyTimeKeyOnlyCheck_spec {claimLength : Nat} {vkBytes : ByteArray}
    (h : verifyTimeKeyOnlyCheck claimLength vkBytes = true) :
    ∃ key sys, VerifyTimeKeyOnlyFacts claimLength vkBytes key sys := by
  unfold verifyTimeKeyOnlyCheck at h
  cases hdec : decodeKey vkBytes with
  | none => simp [hdec] at h
  | some key =>
    simp only [hdec] at h
    cases hsys : key.toPinnedSystem with
    | none => simp [hsys] at h
    | some sys =>
      simp only [hsys, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hchk⟩, hpsys⟩, hpgate⟩, hcm⟩, hkOk⟩, hbase⟩, hplain⟩, hten⟩, hcl⟩,
        hbl⟩, hqn⟩, hqpow⟩ := h
      have hshape :
          (Pinned.noFixedOk key = true ∧
            (Pinned.aiurProfile key).keyChecksPinnedNoFixed .binary key false true = true) ∨
          (Pinned.noFixedOk key = false ∧
            ∃ root : Digest, key.preprocessedCommit = some #[root]) := by
        cases hnf : Pinned.noFixedOk key with
        | true =>
          simp only [hnf, ↓reduceIte] at hcm
          left
          refine ⟨rfl, ?_⟩
          unfold Cryptix.CertiFRI.Stark.Profile.keyChecksPinnedNoFixed
          simp [hsys, hw, hchk, hcm, hpsys, hpgate]
        | false =>
          simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hcm
          right
          refine ⟨rfl, ?_⟩
          cases hpc : key.preprocessedCommit with
          | none => simp [hpc] at hcm
          | some cap =>
            simp only [hpc] at hcm
            cases cap with
            | mk xs =>
              cases xs with
              | nil => simp at hcm
              | cons r rest =>
                cases rest with
                | nil => exact ⟨r, rfl⟩
                | cons _ _ => simp at hcm
      exact ⟨key, sys,
        ⟨hdec, hsys, hw, hchk, hpsys, hpgate, hshape, hkOk, hbase, hplain, hten,
          of_decide_eq_true hcl, hbl, hqn, hqpow⟩⟩

/-- Upgrading `VerifyTimeKeyOnlyFacts` to CertiFRI's full `keyChecksPinnedImported` requires
only the two fixed-trace obligations (`KeyChecks.fixedTraceOk sys T` and root agreement with `T`). -/
theorem VerifyTimeKeyOnlyFacts.keyChecksPinnedImported_of_fixedTrace
    {claimLength : Nat} {vkBytes : ByteArray} {k : Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    (hf : VerifyTimeKeyOnlyFacts claimLength vkBytes k sys)
    {T : Cryptix.CertiFRI.Exec.Stark.FixedTrace Goldilocks}
    (hT : Cryptix.CertiFRI.Stark.KeyChecks.fixedTraceOk sys T = true)
    (hRoot : k.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sys T]) :
    (Pinned.aiurProfile k).keyChecksPinnedImported .binary vkBytes T false true = true := by
  unfold Cryptix.CertiFRI.Stark.Profile.keyChecksPinnedImported
  simp [hf.decoded, hf.pinnedSys, hf.wireOk, hf.checkOk, hT, hRoot, hf.pinnedSysOk,
    hf.pinnedGateOk]

/-- Soundness of `verifyTimeKeyWithFixedCheck`: discharges both `VerifyTimeKeyOnlyFacts` and
CertiFRI's full `keyChecksPinnedNoFixed` / `keyChecksPinnedImported` against `sourceBytes`. -/
theorem verifyTimeKeyWithFixedCheck_spec {claimLength : Nat} {vkBytes sourceBytes : ByteArray}
    (h : verifyTimeKeyWithFixedCheck claimLength vkBytes sourceBytes = true) :
    ∃ k sys, VerifyTimeKeyOnlyFacts claimLength vkBytes k sys ∧
      ((Pinned.noFixedOk k = true ∧
          (Pinned.aiurProfile k).keyChecksPinnedNoFixed .binary k false true = true) ∨
        (Pinned.noFixedOk k = false ∧
          ∃ src, FixedTables.Source.ofBytes sourceBytes = some src ∧
            (Pinned.aiurProfile k).keyChecksPinnedImported .binary vkBytes
              (FixedTables.fixedTrace sys src.fixedTables) false true = true)) := by
  unfold verifyTimeKeyWithFixedCheck at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hkeyOnly, hcons⟩ := h
  obtain ⟨k, sys, hfacts⟩ := verifyTimeKeyOnlyCheck_spec hkeyOnly
  obtain ⟨hprogKey, -, -, -⟩ := ConsumerKeyCheck.consumerKeyCheck_spec hcons
  obtain ⟨k', hdec', hbranch⟩ := FixedTables.programKeyCheck_spec hprogKey
  have hkeyEq : k' = k := Option.some.inj (hdec'.symm.trans hfacts.decoded)
  subst k'
  refine ⟨k, sys, hfacts, ?_⟩
  rcases hbranch with ⟨hnf, hnof⟩ | ⟨hnf, sys', src, hsrc, hsys', himp⟩
  · exact Or.inl ⟨hnf, hnof⟩
  · have hsysEq : sys' = sys := Option.some.inj (hsys'.symm.trans hfacts.pinnedSys)
    subst hsysEq
    exact Or.inr ⟨hnf, src, hsrc, himp⟩

/-- Completeness / non-regression of `verifyTimeKeyOnlyCheck`: any verifying key `vkBytes` that
decodes to `k` and passes `ConsumerKeyCheck.consumerKeyCheck claimLength vkBytes sourceBytes`
together with the `Pinned` field hypotheses (`keyOk`, `keyedBaseOk`, `keyedPlainOk`, and
production FRI parameters `logBlowup = 2`, `128 ≤ numQueries`, `queryPowBits = 20`) automatically
passes `verifyTimeKeyOnlyCheck claimLength vkBytes = true` (and `verifyTimeKeyWithFixedCheck`). -/
theorem verifyTimeKeyOnlyCheck_of_consumerKeyCheck
    {claimLength : Nat} {vkBytes sourceBytes : ByteArray} {k : Key}
    (hdec : decodeKey vkBytes = some k)
    (hcons : ConsumerKeyCheck.consumerKeyCheck claimLength vkBytes sourceBytes = true)
    (hkey : Pinned.keyOk k = true)
    (hbase : Pinned.keyedBaseOk k = true)
    (hplain : Pinned.keyedPlainOk k = true)
    (hbl : k.params.logBlowup = 2)
    (hqn : 128 ≤ k.params.numQueries)
    (hqpow : k.params.queryPowBits = 20) :
    verifyTimeKeyOnlyCheck claimLength vkBytes = true ∧
    verifyTimeKeyWithFixedCheck claimLength vkBytes sourceBytes = true := by
  have hcons' := hcons
  unfold ConsumerKeyCheck.consumerKeyCheck at hcons
  rw [Bool.and_eq_true] at hcons
  obtain ⟨hprogKey, hcl⟩ := hcons
  simp only [hdec] at hcl
  unfold FixedTables.programKeyCheck at hprogKey
  rw [Bool.and_eq_true] at hprogKey
  obtain ⟨hcore, hbounds⟩ := hprogKey
  unfold FixedTables.programKeyBoundsOk at hbounds
  simp only [hdec] at hbounds
  cases hsys : k.toPinnedSystem with
  | none => simp [hsys] at hbounds
  | some sys =>
    simp only [hsys] at hbounds
    unfold FixedTables.programKeyCheckCore at hcore
    simp only [hdec] at hcore
    have hko : verifyTimeKeyOnlyCheck claimLength vkBytes = true := by
      unfold verifyTimeKeyOnlyCheck
      simp only [hdec, hsys]
      cases hnf : Pinned.noFixedOk k with
      | true =>
        simp only [hnf, ↓reduceIte] at hcore ⊢
        unfold Cryptix.CertiFRI.Stark.Profile.keyChecksPinnedNoFixed at hcore
        simp only [hsys, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcore ⊢
        obtain ⟨⟨⟨⟨hw, hchk⟩, hno⟩, hpsys⟩, hpgate⟩ := hcore
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hchk⟩, hpsys⟩, hpgate⟩, hno⟩, hkey⟩, hbase⟩, hplain⟩, hbounds⟩,
          hcl⟩, hbl⟩, hqn⟩, hqpow⟩
      | false =>
        simp only [hnf, Bool.false_eq_true, ↓reduceIte] at hcore ⊢
        simp only [hsys] at hcore
        cases hsrc : FixedTables.Source.ofBytes sourceBytes with
        | none => simp [hsrc] at hcore
        | some src =>
          simp only [hsrc] at hcore
          unfold Cryptix.CertiFRI.Stark.Profile.keyChecksPinnedImported at hcore
          simp only [hdec, hsys, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcore ⊢
          obtain ⟨⟨⟨⟨⟨hw, hchk⟩, _hT⟩, hpc⟩, hpsys⟩, hpgate⟩ := hcore
          refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hw, hchk⟩, hpsys⟩, hpgate⟩, ?_⟩, hkey⟩, hbase⟩, hplain⟩, hbounds⟩,
            hcl⟩, hbl⟩, hqn⟩, hqpow⟩
          rw [hpc]
          rfl
    exact ⟨hko, by unfold verifyTimeKeyWithFixedCheck; simp [hko, hcons']⟩

section VerifyTimeKeyOnlyAxiomFences

/-- info: 'Ix.Cert.ProgramBridge.verifyTimeKeyOnlyCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyTimeKeyOnlyCheck_spec

/-- info: 'Ix.Cert.ProgramBridge.VerifyTimeKeyOnlyFacts.keyChecksPinnedImported_of_fixedTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms VerifyTimeKeyOnlyFacts.keyChecksPinnedImported_of_fixedTrace

/-- info: 'Ix.Cert.ProgramBridge.verifyTimeKeyWithFixedCheck_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyTimeKeyWithFixedCheck_spec

/-- info: 'Ix.Cert.ProgramBridge.verifyTimeKeyOnlyCheck_of_consumerKeyCheck' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyTimeKeyOnlyCheck_of_consumerKeyCheck

end VerifyTimeKeyOnlyAxiomFences

end Ix.Cert.ProgramBridge
