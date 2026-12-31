import IxCCAiur.IxVM.V7VerifiedWrap
import Ix.Cert.Aggr.V7ChildChain

/-! # Compiled VM fidelity through a verified v7 wrapper chain

A certified bounded VM run supplies the semantics. Observed public aggregation
entries transfer the commitment along a shape-0 wrap and any number of
shape-1 wraps. The theorem requires the trace and individual proof checks.
It does not extract a VM execution from a STARK or establish key provenance.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace IxCCAiur.IxVM.V7VerifiedChain

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Cert.Aggr.V7Child
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.ProgramBridge
open Ix.Cli.PureStarkVerifierKernel (v7Backend)
open IxVM.Refinement (packDigest)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.Wire
open Ix.Cli.PureStarkVerifier (aggrClaimsBytes)

universe w

/-- The 16-field compiled verification conclusion holds at the final
statement digest. A second verification of the same root cannot change
the terminal mode, canonical entry, allowed digest or VM commitment. -/
theorem compiled_wrap_chain (V : Type w) [Ix.Kernel.SetTheory V]
    {source : Generic.Source Fp} {entry : String} {id : String → Except String Nat}
    {cert : CompiledCertOf source entry id} {cap : Nat}
    (program : VerifiedIxVMProgramFields16BoundedWithCap cap source entry cert)
    {rom : WidthROM Fp} {rows : List (Circuit.WeightedRow Fp)} {heap : Heap Fp}
    (valid : rom.Valid) (romBound : rom.entries.length ≤ cap) (rowBound : rows.length ≤ cap)
    (cells : HeapInROM (cert.compiled.traceROM rom) heap)
    (trace : (cert.compiled.traceROM rom).Valid)
    {claim : Ix.Claim}
    (vm : Generic.OpenSource.EvalFnBounded source.world (depthCallBound cert rows.length)
      entry ((List.ofFn (packDigest (Address.b2m16 (Ix.Claim.ser claim)))).map .field)
      [] (.tuple []) heap)
    {s : Checked} {k : WrapKeys} {n : Nat}
    {zk : Bool} {zkKey leafEnv rootEnv statement : ByteArray}
    (path : WrapTrace s k leafEnv n statement)
    (leafOk : v7Backend.verifyV7Envelope false k.vmKey
      (Ix.Cli.FormalAiur.ixvmClaimsBytes k.vmIdx.val claim) leafEnv = .ok ())
    (rootOk : v7Backend.verifyV7Envelope zk (if zk then zkKey else k.selfKey)
      (aggrClaimsBytes k.allowed k.aggrIdx.val statement) rootEnv = .ok ()) :
    Address.b2m16 (Ix.Claim.ser claim) = Address.b2m16 statement ∧
    IxVMCompiledFidelityConclusion V (packDigest (Address.b2m16 statement)) ∧
    (∃ p : VerifyParams,
      let d := addr64OfDigest16 (packDigest (Address.b2m16 statement))
      PartitionGlue.ParamsByteListOk p ∧
      verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      Address.b2m16 (byteArrayOfByteList p.claim) = Address.b2m16 statement) ∧
    ∀ (z : Bool) (key allowed other : ByteArray) (idx : EntryIndex),
      v7Backend.verifyV7Envelope z key (aggrClaimsBytes allowed idx.val other) rootEnv = .ok () →
      zk = z ∧ k.aggrIdx = idx ∧ Address.b2m16 k.allowed = Address.b2m16 allowed ∧
        Address.b2m16 (Ix.Claim.ser claim) = Address.b2m16 other := by
  obtain ⟨_, _, _, _, _, _, _, _, wire, wrap⟩ := path.leafObservation
  obtain ⟨same, fidelity, params⟩ := V7VerifiedWrap.compiled_leaf_wrap V program valid
    romBound rowBound cells trace vm (zk := zk) (zkKey := zkKey) leafOk rootOk wire wrap
  refine ⟨same, fidelity, params, ?_⟩
  intro z key allowed other idx ok
  obtain ⟨mode, entryEq, identity, digest⟩ := terminalBinding rootOk ok
  exact ⟨mode, entryEq, identity, same.trans digest⟩

/-- info: 'IxCCAiur.IxVM.V7VerifiedChain.compiled_wrap_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_wrap_chain

end IxCCAiur.IxVM.V7VerifiedChain
