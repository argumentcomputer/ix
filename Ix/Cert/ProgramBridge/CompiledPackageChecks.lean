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
key, and `consumerKeyCheck` at `ixvmClaimLength = 10`. -/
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
  ConsumerKeyCheck.consumerKeyCheck ConsumerKeyCheck.ixvmClaimLength vkBytes sourceBytes

end Ix.Cert.ProgramBridge
