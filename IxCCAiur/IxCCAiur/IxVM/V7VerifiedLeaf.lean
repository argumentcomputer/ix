import IxCCAiur.IxVM.V7VerifiedWrap
import Ix.Cert.Aggr.V7ChildChain

/-! # From the verified child body to the compiled VM inputs

A v7 VM child has one public row. Use its payload as the arguments to the
bounded execution. The actual envelope check fixes the channel, entry index
and all 16 fields. The execution and certified program remain explicit.
No equation between an eight-word row and a sixteen-word row is used.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace IxCCAiur.IxVM.V7VerifiedLeaf

open Aiur Aiur.Generic
open Ix.Cert.Aggr.V7Child (EntryIndex WrapKeys)
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor ClaimsFor8 claimFp
  claimsFor8_disjoint_claimsFor claimsFor_ixvmClaimsBytes)
open Ix.Cert.MultiStark (Fp baseToFp)
open Ix.Cert.MultiStark.V7PureVerifier (bodyClaims)
open Ix.Cert.ProgramBridge (CompiledCertOf depthCallBound)
open Ix.Cli.FormalAiur (ixvmClaimsBytes)
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.Wire (byteArrayOfByteList)
open Cryptix.CertiFRI.P3.Wire (decodeClaims)

variable {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}

/-- Input and bounds supplied by a compiled execution of the selected entry. -/
def Run (cap : Nat) (cert : CompiledCertOf source entry id) (args : List Fp) : Prop :=
  ∃ (rom : WidthROM Fp) (rows : List (Circuit.WeightedRow Fp)) (heap : Heap Fp),
    rom.Valid ∧ rom.entries.length ≤ cap ∧ rows.length ≤ cap ∧
    HeapInROM (cert.compiled.traceROM rom) heap ∧ (cert.compiled.traceROM rom).Valid ∧
    Generic.OpenSource.EvalFnBounded source.world (depthCallBound cert rows.length)
      entry (args.map .field) [] (.tuple []) heap

/-- Consume the payload of the actual singleton preamble. This does not
assume a digest or trust the lengths in a separate host-supplied row. -/
def Applied (cap : Nat) (cert : CompiledCertOf source entry id) (env : ByteArray) : Prop :=
  ∃ row, bodyClaims false (env.extract 141 env.size) = some #[row] ∧
    Run cap cert ((row.toList.map baseToFp).drop 2)

variable {cap : Nat} {cert : CompiledCertOf source entry id}
    {k : WrapKeys} {claim : Ix.Claim} {env : ByteArray}

def digest (c : Ix.Claim) : Digest16 := packDigest (Address.b2m16 (Ix.Claim.ser c))

/-- A leaf receipt always uses the transparent VM key. -/
abbrev Accepted (k : WrapKeys) (c : Ix.Claim) (proof : ByteArray) : Prop :=
  v7Backend.verifyV7Envelope false k.vmKey (ixvmClaimsBytes k.vmIdx.val c) proof = .ok ()

/-- A canonical entry and all sixteen words are determined by the public
bytes. In particular the full-width VM consumer has an actual witness. -/
theorem wire_unique {idx : EntryIndex} {d : Digest16}
    (h : ClaimsFor idx.val d (ixvmClaimsBytes k.vmIdx.val claim)) :
    idx = k.vmIdx ∧ d = digest claim := by
  obtain ⟨x, decoded, words⟩ := h
  have current : ClaimsFor k.vmIdx.val (digest claim) (ixvmClaimsBytes k.vmIdx.val claim) :=
    claimsFor_ixvmClaimsBytes _ _
  obtain ⟨y, found, actual⟩ := current
  have same : x = y := by simpa using decoded.symm.trans found
  subst x
  have tail := (List.cons.inj (words.symm.trans actual)).2
  obtain ⟨index, fields⟩ := List.cons.inj tail
  refine ⟨Fin.ext ?_, List.ofFn_injective fields⟩
  have eq := congrArg ZMod.val index
  rw [ZMod.val_natCast_of_lt idx.isLt, ZMod.val_natCast_of_lt k.vmIdx.isLt] at eq
  exact eq

/-- The verified preamble and the serialized public input each decode to
the very same 18-word row. A legacy VM decoding of these bytes is impossible. -/
theorem accepted_row (ok : Accepted k claim env) :
    ∃ row,
      decodeClaims (ixvmClaimsBytes k.vmIdx.val claim) = some #[row] ∧
      bodyClaims false (env.extract 141 env.size) = some #[row] ∧
      row.size = 18 ∧ row.toList.map baseToFp = claimFp k.vmIdx.val (digest claim) ∧
      (∀ i (old : Digest8), ¬ ClaimsFor8 i old (ixvmClaimsBytes k.vmIdx.val claim)) := by
  obtain ⟨row, body, layout, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.leaf ok
  obtain ⟨rows, bytes, preamble, _⟩ := Ix.Cert.IxVMBridge.V7Envelope.accepted_rows ok
  have onWire := bytes.trans (preamble.symm.trans body)
  have full : ClaimsFor k.vmIdx.val (digest claim) (ixvmClaimsBytes k.vmIdx.val claim) :=
    ⟨row, onWire, layout⟩
  exact ⟨row, onWire, body, by simpa [claimFp] using congrArg List.length layout, layout,
    fun _ _ legacy => claimsFor8_disjoint_claimsFor legacy full⟩

/-- Extract the execution on exactly the accepted payload, preserving both
halves of the address. No VM conclusion is assumed of the child. -/
theorem Applied.on_claim (execution : Applied cap cert env) (ok : Accepted k claim env) :
    Run cap cert (List.ofFn (digest claim)) := by
  obtain ⟨row, _, body, _, layout, _⟩ := accepted_row ok
  obtain ⟨other, read, run⟩ := execution
  have same : other = row := by simpa using read.symm.trans body
  subst other
  rw [layout] at run
  exact run

universe u

/-- The full address computed by the parameter store is the address of
the host claim. The conclusion includes the actual successful verifier call. -/
def Authenticated (claim : Ix.Claim) : Prop :=
  ∃ p : VerifyParams,
    let d := addr64OfDigest16 (digest claim)
    PartitionGlue.ParamsByteListOk p ∧
    verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    Address.b2m16 (byteArrayOfByteList p.claim) = Address.b2m16 (Ix.Claim.ser claim)

/-- Apply the compiled certificate to the exact row of the accepted proof.
The host, VM and parent use the same complete digest. -/
theorem compiled (V : Type u) [Ix.Kernel.SetTheory V]
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry cert)
    (ok : Accepted k claim env) (execution : Applied cap cert env) :
    IxVMCompiledConclusion V (digest claim) ∧ Authenticated claim := by
  obtain ⟨rom, rows, h, valid, romLe, rowsLe, cells, trace, vm⟩ := execution.on_claim ok
  obtain ⟨p, hp, hv⟩ := program (digest claim) rom rows h valid romLe rowsLe cells trace vm
  have conclusion := ixvmCompiledConclusion_of_verify_eq_one V (d16 := digest claim) hp hv
  refine ⟨conclusion, ?_⟩
  obtain ⟨q, hq, verified, stored, _⟩ := conclusion
  exact ⟨q, hq, verified, V7VerifiedWrap.authenticated_input stored⟩

/-- info: 'IxCCAiur.IxVM.V7VerifiedLeaf.wire_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wire_unique

/-- info: 'IxCCAiur.IxVM.V7VerifiedLeaf.accepted_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_row

/-- info: 'IxCCAiur.IxVM.V7VerifiedLeaf.Applied.on_claim' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Applied.on_claim

/-- info: 'IxCCAiur.IxVM.V7VerifiedLeaf.compiled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled

end IxCCAiur.IxVM.V7VerifiedLeaf
