import IxCCAiur.IxVMCertChain
import IxCK.Kernel.Audit.Axioms

/-! # Verified parameters shared by the execution and proof consumers

The compiled proof conclusion provides a pure verifier input. It need not
provide the original parameter-reader layout or bounds on unused keys.
The claim and the authenticated records available to consumers are taken
from this very input.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.IxVMCertChain

open Ix.Kernel IxCCAiur.IxVM Wire
universe u

structure CompiledReceipt (p : VerifyParams) (d : DigestWords) : Prop where
  valid : PartitionGlue.ParamsByteListOk p
  verified : IxCCAiur.IxVM.verify p d.w0 d.w1 d.w2 d.w3 d.w4 d.w5 d.w6 d.w7 = 1
  digest : blake3PureWords p.claim = d
  header : (parseClaimHeader p.claim).ok = true

theorem IxVMKernelConclusion.receipt {V : Type u} [SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : DigestWords} (h : IxVMKernelConclusion V p d) :
    CompiledReceipt (toPureVerifyParams p) d := by
  obtain ⟨_, _, _, _, verified, digest, header, _⟩ := h
  exact ⟨paramsByteListOk_toPureVerifyParams p, verified, digest, header⟩

end IxCC.AiurBackend.IxVMCertChain

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.receipt
  [propext, Classical.choice, Quot.sound]
