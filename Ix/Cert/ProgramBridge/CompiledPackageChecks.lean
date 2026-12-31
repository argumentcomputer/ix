import Ix.Cert.ProgramBridge.Cert
import Ix.Cert.IxVMBridge.RootCheckCommon
import Ix.Cert.MultiStark.ConsumerKeyCheck
import Aiur.Artifact
import Blake3.Pure

/-! # Executable package and key checks for the per-chip compiler

The compiler checks the exported artifact without importing the
handwritten verifier. The link proofs live in `CompiledPackage`.
-/

set_option autoImplicit false

namespace Ix.Cert.ProgramBridge

open Aiur
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)

def ixvmSourceEqB (a b : FixedTables.Source) : Bool :=
  a.tables == b.tables && a.maps == b.maps

/-- Reconstruct the canonical serialized `.ixa` program package bytes from a `CompiledCertOf`,
its execution export `ex`, and an optional per-chip population replay list `replays` (matching
`Aiur.Trace.exportBytecode` and `Aiur.Trace.exportSelectedTrace` on the shipped per-chip
`compileAndReplayParCertified` build). -/
def encodeCompiledIxVMPackageWithReplays {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (cert : CompiledCertOf source entry id)
    (ex : Aiur.Execution.Export Fp)
    (replays : Option (List (Except String (Aiur.Trace.Replay Fp))) := none) :
    Except String ByteArray := do
  let code := cert.compiled.inlined.program
  let modulus := Aiur.Library.U32.Goldilocks.modulus
  let (derived, structural, bytecode) ←
    Aiur.Trace.exportBytecode modulus code cert.compiled.artifact cert.prepared ex replays
  unless derived == cert.cfg && structural == cert.measures do
    throw "compiled IxVM package depth metadata differs"
  let names := bytecode.functions.map (·.name) ++ bytecode.maps.map (·.name)
  unless names.zipIdx.all (fun (nm, pos) => id nm == .ok pos) do
    throw "compiled IxVM package callable IDs differ"
  let trace ← Aiur.Trace.exportSelectedTrace .narrow modulus ZMod.val code cert.compiled.artifact
    cert.prepared ex.bytecode cert.cfg cert.measures bytecode cert.plan replays
  Aiur.Artifact.package { ex with bytecode } modulus ZMod.val (some trace)

/-- Reconstruct the canonical serialized `.ixa` program package bytes for a per-chip
degree-budget certificate `pc` using its exact per-chip population replays `pc.replays`. -/
def encodeCompiledIxVMPackagePerChip {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (pc : CompiledCertOfPerChip source entry id)
    (ex : Aiur.Execution.Export Fp) : Except String ByteArray :=
  encodeCompiledIxVMPackageWithReplays pc.cert ex (some pc.replays)

/-- Byte-for-byte check that `packageBytes` equals the canonical per-chip serialized `.ixa`
package of `(pc, ex)`. -/
def checkCompiledIxVMPackageBytesPerChip {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (pc : CompiledCertOfPerChip source entry id)
    (ex : Aiur.Execution.Export Fp) (packageBytes : ByteArray) : Bool :=
  match encodeCompiledIxVMPackagePerChip pc ex with
  | .ok expected => expected.data == packageBytes.data
  | .error _ => false

/-- Decidable check binding a per-chip compiled IxVM `.ixa` package, its verifying key, and its
fixed-table source to `(pc, ex)`, pinned pure-Lean BLAKE3 digests for both `.ixa` and verifying
key, and `consumerKeyCheck` at `ixvmClaimLengthV7 = 18`. -/
def checkCompiledIxVMKeyPinPerChip {source : Generic.Source Fp} {entry : String}
    {id : String → Except String Nat} (pc : CompiledCertOfPerChip source entry id)
    (ex : Aiur.Execution.Export Fp)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) : Bool :=
  checkCompiledIxVMPackageBytesPerChip pc ex packageBytes &&
  ((Blake3.Pure.hash packageBytes).val.data == pinnedPkgDigest.data) &&
  ((Blake3.Pure.hash vkBytes).val.data == pinnedVkDigest.data) &&
  (match FixedTables.Source.ofBytes sourceBytes with
   | some src => ixvmSourceEqB src (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex))
   | none => false) &&
  ConsumerKeyCheck.consumerKeyCheck ConsumerKeyCheck.ixvmClaimLengthV7 vkBytes sourceBytes

/-! ## Verify-time key-only checks (`W7` / `R19` G3) -/

/-- **Verify-time key-only check** runnable on any pinned batch verifying key `vkBytes` alone
(without needing `.ixa` package or fixed-source bytes, closing the `O-4` gap on `--ixvm-vk` /
`--aggr-vk` paths): checks every key-only hypothesis of `ConsumerKeyCheck.consumerKeyCheck` and
`Pinned.fieldHypothesesOk` — `decodeKey`, `toPinnedSystem`, `wireOk`, `check`,
`KeyChecks.pinnedSysOk` (admissibility, numeric bounds, plain constraints, binary preset),
`KeyChecks.pinnedGateOk`, fixed-commitment presence/absence (`sys.preprocessedIndices.all isNone`
for no-fixed keys; single-root `preprocessedCommit` for fixed-trace keys), `Pinned.keyOk`,
`Pinned.keyedBaseOk`, `Pinned.keyedPlainOk`, `KeyBounds.tensorKeyOk` (cubic extension),
`KeyBounds.claimLenOk` at `claimLength`, and the 124/123-bit production FRI parameters
(`logBlowup = 2`, `numQueries ≥ 128`, `queryPowBits = 20`). -/
def verifyTimeKeyOnlyCheck (claimLength : Nat) (vkBytes : ByteArray) : Bool :=
  match Cryptix.CertiFRI.P3.Wire.decodeKey vkBytes with
  | none => false
  | some key =>
    match key.toPinnedSystem with
    | none => false
    | some sys =>
      let prof := Pinned.aiurProfile key
      key.wireOk &&
      key.check &&
      Cryptix.CertiFRI.Stark.KeyChecks.pinnedSysOk prof .binary sys false true &&
      Cryptix.CertiFRI.Stark.KeyChecks.pinnedGateOk prof sys &&
      (if Pinned.noFixedOk key then
        sys.preprocessedIndices.all Option.isNone
      else
        match key.preprocessedCommit with
        | some cap => cap.size == 1
        | none => false) &&
      Pinned.keyOk key &&
      Pinned.keyedBaseOk key &&
      Pinned.keyedPlainOk key &&
      KeyBounds.tensorKeyOk sys 3 &&
      KeyBounds.claimLenOk key claimLength &&
      (key.params.logBlowup == 2) &&
      decide (128 ≤ key.params.numQueries) &&
      (key.params.queryPowBits == 20)

/-- **Full verify-time batch key check** combining `verifyTimeKeyOnlyCheck` with
`ConsumerKeyCheck.consumerKeyCheck` (recomputing and checking the fixed-trace root against
`sourceBytes`). -/
def verifyTimeKeyWithFixedCheck (claimLength : Nat) (vkBytes sourceBytes : ByteArray) : Bool :=
  verifyTimeKeyOnlyCheck claimLength vkBytes &&
    ConsumerKeyCheck.consumerKeyCheck claimLength vkBytes sourceBytes

end Ix.Cert.ProgramBridge
