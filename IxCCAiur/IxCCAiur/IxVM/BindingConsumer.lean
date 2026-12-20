import IxCCAiur.IxVM.CompiledReceipt
import IxCCAiur.IxVM.BindingWrappers
import IxCK.Kernel.Audit.Axioms

/-! # Annotation wrappers in the compiled verifier's conclusion

The public digest selects the claim in the same store that the compiled
verifier reads. A binding claim therefore supplies the installed wrapper
definitions without assuming a separate host run or an auxiliary table.
-/

namespace IxCC.AiurBackend.IxVMCertChain

open Ix.Kernel IxCCAiur.IxVM Wire IxonWire ClaimVerify

theorem CompiledReceipt.bindingWrappers (V : Type u) [SetTheory V]
    {p : VerifyParams} {d : DigestWords}
    (h : CompiledReceipt p d)
    (kind : (parseClaimHeader p.claim).kind = .binding) :
    let hdr := parseClaimHeader p.claim
    let spec := parseAddrWords hdr.rest
    let binding := parseAddrWords spec.rest
    blake3PureWords p.claim = d ∧ hdr.validator = 3 ∧
    spec.ok = true ∧ spec.addr = specDigestWords ∧ binding.ok = true ∧ binding.rest = .nil ∧
    ∃ rt st ds ev preOk ctx env,
      loadRoleTableStore p.index binding.addr = some rt ∧
      collectStoreFuel p.index rt false false .empty .empty claimWalkFuel
        (listAppendWorkItem (mkWorkItems false (bindingAddrs rt.bound))
          (mkWorkItems false (collectEvProofAddrs rt.evidence))) .empty default = some st ∧
      buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk) ∧
      runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
      ∀ (r : Role) (arity : Nat), r.spec (md := .anon) = .wrapper arity →
        (∃ b ∈ rt.bound, b.roleIdx = roleIdx r) ∧
        ∃ cv value hint, env.find? (.role r) = some (.defnInfo cv value hint) ∧
          cv.levelParams.length = 1 ∧ Semantics.lamFirstArity value 0 = some arity := by
  obtain ⟨_, verified, digest, valid⟩ := h
  refine ⟨digest, ?_⟩
  unfold IxCCAiur.IxVM.verify verifyClaimStore at verified
  split at verified
  · cases verified
  rename_i bytes read
  have same : bytes = p.claim := (readClaim_sound read).1
  subst bytes
  simp only [valid, kind] at verified
  exact verifyBindingStore_wrappers V verified

theorem IxVMKernelConclusion.bindingWrappers {V : Type u} [SetTheory V]
    {p : ParamsEntry.VerifyParams} {d : DigestWords}
    (h : IxVMKernelConclusion V p d)
    (kind : (parseClaimHeader (toPureVerifyParams p).claim).kind = .binding) :
    let params := toPureVerifyParams p
    let hdr := parseClaimHeader params.claim
    let spec := parseAddrWords hdr.rest
    let binding := parseAddrWords spec.rest
    blake3PureWords params.claim = d ∧ hdr.validator = 3 ∧
    spec.ok = true ∧ spec.addr = specDigestWords ∧ binding.ok = true ∧ binding.rest = .nil ∧
    ∃ rt st ds ev preOk ctx env,
      loadRoleTableStore params.index binding.addr = some rt ∧
      collectStoreFuel params.index rt false false .empty .empty claimWalkFuel
        (listAppendWorkItem (mkWorkItems false (bindingAddrs rt.bound))
          (mkWorkItems false (collectEvProofAddrs rt.evidence))) .empty default = some st ∧
      buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk) ∧
      runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
      ∀ (r : Role) (arity : Nat), r.spec (md := .anon) = .wrapper arity →
        (∃ b ∈ rt.bound, b.roleIdx = roleIdx r) ∧
        ∃ cv value hint, env.find? (.role r) = some (.defnInfo cv value hint) ∧
          cv.levelParams.length = 1 ∧ Semantics.lamFirstArity value 0 = some arity :=
  CompiledReceipt.bindingWrappers V h.receipt kind

end IxCC.AiurBackend.IxVMCertChain

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.IxVMKernelConclusion.bindingWrappers
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.bindingWrappers
  [propext, Classical.choice, Quot.sound]
