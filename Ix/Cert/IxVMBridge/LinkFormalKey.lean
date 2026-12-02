import Ix.Cert.IxVMBridge.Final
import Ix.Cert.MultiStark.KeyGraphLink
import Ix.Cert.MultiStark.IxVMKeySpec
import Ix.Cert.MultiStark.CertFixedTables

set_option autoImplicit false

/-! # The link for the Lean-computed IxVM key

`IxVMLink key sys T idx` is the hypothesis of the end-to-end statement that relates the pinned key
to the IxVM program. For the key that Lean computes from a certified compilation of `IxVM.source`
(`FormalKey.buildExported`, `FormalKey.formalKeyOfCert`), every field except the facts about the
root message of `verify_claim(d)` follows from the key-graph theorems:

* the key-graph agreement `KeyGraphSem` from `FormalKey.keyGraphSem_of_refines`;
* the fixed-table agreement `FixedTableSem` and the commitment to the fixed traces from
  `FormalKey.formalKeyOfCert_fixedTableSem_of_isSome`;
* the plan facts and the entry index from `FormalKey.formalKeyOfCert_spec`.

`RootFacts` collects the root-message facts; `ixvmLink_formalKey` builds the link from them.
-/

namespace Ix.Cert.IxVMBridge

open CertiFri CertiFri.P3
open CertiFri.Stark (System)
open CertiFri.P3.Wire (Key)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.FormalKey
open Aiur Aiur.Circuit Aiur.Optimized Aiur.Optimized.Grouping
open Aiur.MultiStarkSpec Aiur.MultiStarkBridge
open Aiur.Tiling (trimZeros)
open Aiur.Tiling.Bridge (encode Shaped)
open Aiur.Tiling.Grouped (allChips)
open IxVM.Refinement (digestValue)

/-- **The root message of `verify_claim(d)`**: for every digest `d`, a message `rootOf d` of the
depth system with wires `wiresOf d` and output `output`, signed by the compiled system, erasing
to the source message of `verify_claim`, outside the depth names, whose wires decode to
`[digestValue d]` and whose output decodes, whose trimmed encoding is the trimmed claim of
`verify_claim(d)` at entry index `idx`, and which passes the shape and context checks. -/
structure RootFacts {id : String → Except String Nat} (cert : IxVM.CompiledCert id)
    (callableId : String → Nat) (idx : ℕ) where
  rootOf : Digest8 → Message Fp
  wiresOf : Digest8 → List (WireValue Fp)
  output : WireValue Fp
  result : Value Fp
  signed : ∀ d, Erasure.Signed cert.compiled.system ⟨IxVM.entry, wiresOf d, output⟩
  rooted : ∀ d, Depth.erase cert.cfg (rootOf d) =
    Erasure.message cert.compiled.system ⟨IxVM.entry, wiresOf d, output⟩
  outside : ∀ d, (rootOf d).channel ∉ cert.cfg.names
  arguments : ∀ d, DecodesValues cert.specialized.program.enums (wiresOf d)
    (entryValues [digestValue d])
  decoded : output.decode cert.specialized.program.enums = some result
  rootEncode : ∀ d, trimZeros (encode callableId (rootOf d)) = trimZeros (claimFp idx d)
  shaped : ∀ d, Shaped.check (Depth.system cert.cfg cert.prepared.system) (allChips cert.plan)
    callableId (rootOf d) (2 ^ 63) = true
  ctxEmpty : ∀ d, (Depth.system cert.cfg cert.prepared.system).checkContext
    (Erasure.rawROM ⟨[]⟩) (rootOf d) = .ok ()

/-- **The link for the Lean-computed IxVM key.** Let `key` be the key `formalKeyOfCert` computes
from the certificate `buildExported` builds, with pinned system `sys` and a fixed-trace
commitment, and let `T` be the fixed traces of its bytecode. Then `key` commits to the root of
`T`, and, given the root-message facts at the entry index, `IxVMLink key sys T entryIndex`
holds. -/
theorem ixvmLink_formalKey {groups : List (String × List String)}
    {id : String → Except String Nat} {cert : IxVM.CompiledCert id}
    {ex : Aiur.Execution.Export IxVM.F} {key : Key} {sys : System Goldilocks Digest}
    (hb : buildExported groups = .ok ⟨id, cert⟩)
    (hex : IxVM.source.exportExecution [IxVM.entry] = .ok ex)
    (hk : formalKeyOfCert cert ex = .ok key) (hsys : key.toPinnedSystem = some sys)
    (hc : key.preprocessedCommit.isSome = true)
    (R : RootFacts cert (callableIndexOf (certBytecode cert ex)) entryIndex) :
    let T := Ix.Cert.MultiStark.FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecode cert ex)).fixedTables
    key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      Nonempty (IxVMLink key sys T entryIndex) := by
  intro T
  obtain ⟨hidOk, -, fm, hfm, P⟩ := formalKeyOfCert_spec hb hex hk
  obtain ⟨fm', hfm', hroot, hfix⟩ := formalKeyOfCert_fixedTableSem_of_isSome hk hsys hc
  rw [hfm] at hfm'
  cases hfm'
  have hsem := keyGraphSem_of_refines P.refines hsys
  refine ⟨hroot, ⟨{
    id := id
    cert := cert
    callableId := callableIndexOf (certBytecode cert ex)
    idOk := hidOk
    fixedMaps := fm
    romWidths := romWidthsOfPlan (certBytecode cert ex) cert.plan
    names := P.names
    romNodup := P.romNodup
    romWidthsLt := P.romWidthsLt
    memWidth := P.memWidth
    enables := P.enables
    keyRom := P.keyRom
    sem := by
      unfold KeyGraphSem Ix.Cert.IxVMBridge.keyNodeVal Ix.Cert.IxVMBridge.loweredExprVal
      unfold Ix.Cert.MultiStark.FormalKey.keyNodeVal Ix.Cert.MultiStark.FormalKey.loweredExprVal at hsem
      exact hsem
    fixedSem := by
      unfold Ix.Cert.IxVMBridge.FixedTableSem Ix.Cert.IxVMBridge.fixedRowFp
      unfold Ix.Cert.MultiStark.FormalKey.FixedTableSem Ix.Cert.MultiStark.FormalKey.fixedRowFp at hfix
      exact hfix
    romLanes := P.romLanes
    rootOf := R.rootOf
    wiresOf := R.wiresOf
    output := R.output
    result := R.result
    signed := R.signed
    rooted := R.rooted
    outside := R.outside
    arguments := R.arguments
    decoded := R.decoded
    rootEncode := R.rootEncode
    shaped := R.shaped
    ctxEmpty := R.ctxEmpty }⟩⟩

end Ix.Cert.IxVMBridge
