import IxCCAiur.IxVM.CanonicalMember
import IxCCAiur.IxVM.BindingConsumer

/-! # Public binding and contradiction checks for compiled verifier inputs

The same receipt supports the public binding comparison and the singleton
and mutual-member contradiction theorems. A CheckEnv membership premise
ranges over the authenticated seed tree of that receipt.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.IxVMCertChain.CompiledReceipt

open Ix.Kernel IxCCAiur.IxVM Wire WireLift IxonWire ClaimVerify
open VerifySemantics AxiomsTreeSemantics MutualMemberSemantics

universe u

variable {p : VerifyParams} {d : DigestWords} {claim roles raw : ByteArray}
  {rt : WRoleTable} {falseAddr : DigestWords} {idx : Nat}

/-- The wrapper definitions are installed in the very run selected by the
public binding claim, unless claim or role-table bytes collide. -/
theorem bindingAt (V : Type u) [SetTheory V] (h : CompiledReceipt p d)
    (digest : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (decode : Ix.Claim.de claim = .ok (.binding
      (addressOfDigestWords specDigestWords) (_root_.Address.blake3Pure roles)))
    (table : parseWRoleTableExact (byteListOfByteArray roles) = some rt) :
    let binding := digestWordsOfAddress (_root_.Address.blake3Pure roles)
    ClaimBytesCollision p claim ∨ RoleTableBytesCollision p binding roles ∨
    ∃ st ds ev preOk ctx env,
      loadRoleTableStore p.index binding = some rt ∧
      collectStoreFuel p.index rt false false .empty .empty claimWalkFuel
        (listAppendWorkItem (mkWorkItems false (bindingAddrs rt.bound))
          (mkWorkItems false (collectEvProofAddrs rt.evidence))) .empty default = some st ∧
      buildDeclsFromLoaded rt blake3PureWords st = some (ds, ev, preOk) ∧
      runCertifiedKernelTrie preOk ev ds = some (ctx, env) ∧
      ∀ (r : Role) (arity : Nat), r.spec (md := .anon) = .wrapper arity →
        (∃ b ∈ rt.bound, b.roleIdx = roleIdx r) ∧
        ∃ cv value hint, env.find? (.role r) = some (.defnInfo cv value hint) ∧
          cv.levelParams.length = 1 ∧ Semantics.lamFirstArity value 0 = some arity := by
  rcases claim_eq_or_claimBytesCollision (p := p) (h.digest.trans digest.symm) with same | collision
  · right
    have claimEq : p.claim = byteListOfByteArray claim := by
      rw [← same, byteListOfByteArray_ofByteList h.valid.1]
    have wire := claimDe_binding_refines_wire decode
    rw [← claimEq] at wire
    obtain ⟨hdr, kind, validator, sOk, _, addrOk, address, _⟩ := wire
    have valid := (parseClaimHeader_reads h.valid.1 rfl hdr (.inr (.inr (.inr (.inr (.inr ⟨kind, validator⟩)))))).1
    have rest := (parseAddrWords_reads valid rfl sOk).2.1
    have width := (parseAddrWords_reads rest rfl addrOk).1
    have eq := congrArg digestWordsOfAddress address
    rw [digestWordsOfAddress_ofDigestWords width] at eq
    obtain ⟨_, _, _, _, _, _, actual, st, ds, ev, pre, ctx, env, load, collect, build, run, stored⟩ :=
      h.bindingWrappers V kind
    rw [eq] at load
    rcases authRoleTableIn_eq_ref_or_collision h.valid (loadRoleTableStore_sound load) rfl table
        with rfl | collision
    · exact .inr ⟨st, ds, ev, pre, ctx, env, load, collect, build, run, stored⟩
    · exact .inl collision
  · exact .inl collision

theorem noFalse (V : Type u) [SetTheory V] (h : CompiledReceipt p d)
    (hRef : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (hKind : (parseClaimHeader (byteListOfByteArray claim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray claim))
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure roles) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (hConstHash : digestWordsOfAddress (_root_.Address.blake3Pure raw) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt raw falseAddr) :
    ClaimBytesCollision p claim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).bindingAddr
      roles ∨
    ConstBytesCollision p raw :=
  verify_check_no_False_runHashed_anyAdvice V
    h.verified h.valid hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

theorem noFalseEnv (V : Type u) [SetTheory V] (h : CompiledReceipt p d)
    (hRef : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (hKind : (parseClaimHeader (byteListOfByteArray claim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray claim))
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure roles) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn p
        (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).rest).addr
        seeds →
      digestWordsOfAddress (_root_.Address.blake3Pure raw) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt raw falseAddr) :
    ClaimBytesCollision p claim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).bindingAddr
      roles ∨
    ConstBytesCollision p raw :=
  verify_checkEnv_no_False_runHashed_anyAdvice V
    h.verified h.valid hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalseConst

theorem noFalseMember (V : Type u) [SetTheory V] (h : CompiledReceipt p d)
    (hRef : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (hKind : (parseClaimHeader (byteListOfByteArray claim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray claim))
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure roles) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (hTarget :
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).rest).addr =
        blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure raw))) ∨
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).rest).addr =
        digestWordsOfAddress (_root_.Address.blake3Pure raw))
    (hFalse : IsRefFalseMutMember rt raw idx falseAddr) :
    ClaimBytesCollision p claim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).bindingAddr
      roles ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none
      (digestWordsOfAddress (_root_.Address.blake3Pure raw)))) ∨
    ConstBytesCollision p raw :=
  verify_check_no_False_mutMember_runHashed_anyAdvice V
    h.verified h.valid hRef hKind hSC hRoleHash hRoleParse hTarget hFalse

theorem noFalseMemberEnv (V : Type u) [SetTheory V] (h : CompiledReceipt p d)
    (hRef : digestWordsOfAddress (_root_.Address.blake3Pure claim) = d)
    (hKind : (parseClaimHeader (byteListOfByteArray claim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray claim))
    (hRoleHash : digestWordsOfAddress (_root_.Address.blake3Pure roles) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray roles) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn p
        (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).rest).addr
        seeds →
      blake3PureWords (serWProjConstant 7 idx none
          (digestWordsOfAddress (_root_.Address.blake3Pure raw))) ∈ seeds ∨
      digestWordsOfAddress (_root_.Address.blake3Pure raw) ∈ seeds)
    (hFalse : IsRefFalseMutMember rt raw idx falseAddr) :
    ClaimBytesCollision p claim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray claim)).rest).bindingAddr
      roles ∨
    ConstBytesCollision p (byteArrayOfByteList (serWProjConstant 7 idx none
      (digestWordsOfAddress (_root_.Address.blake3Pure raw)))) ∨
    ConstBytesCollision p raw :=
  verify_checkEnv_no_False_mutMember_runHashed_anyAdvice V
    h.verified h.valid hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalse

end IxCC.AiurBackend.IxVMCertChain.CompiledReceipt

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.bindingAt
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.noFalse
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.noFalseEnv
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.noFalseMember
  [propext, Classical.choice, Quot.sound]

#guard_kernel_axioms IxCC.AiurBackend.IxVMCertChain.CompiledReceipt.noFalseMemberEnv
  [propext, Classical.choice, Quot.sound]
