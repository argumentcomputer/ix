import IxCCAiur.IxVM.CompiledChain

/-! # Full-width compiled VM leaf and two-run conclusions

These consequences of VM acceptance use all sixteen public words and require
no assumptions about the wire layout of a recursive parent.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMAggrE2E

open Ix.Cert.IxVMBridge (Digest16)
open IxCCAiur.IxVM (b2m16PureAddr64)
open IxCCAiur.IxVM.Wire (Addr64 parseAddr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.ClaimVerify (parseClaimContext)
open IxCCAiur.IxVM.VerifySemantics
  (ClaimBytesSelfContained AuthATreeIn claimStoreFrontier_eq_none_of_claimBytes
   verify_binding_semantic verifySelfContainedSemantic_nonempty_env)
open IxCCAiur.IxVM.AxiomsTreeSemantics
  (IsRefFalseConst ClaimBytesCollision RoleTableBytesCollision ConstBytesCollision
   verify_check_no_False_runHashed_anyAdvice verify_checkEnv_no_False_runHashed_anyAdvice)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.IxVM.CompiledChain
  (addr64OfDigest16 IxVMCompiledConclusion IxVMTwoRunConclusion ixvmTwoRunConclusion_of_conclusions
   IsFalseCheckClaimFor IsFalseCheckEnvClaimFor IxVMNoFalseRunCollision)

universe u

/-- **Concrete `VSet.{u}` semantic & `no-False` conclusion for a compiled-IxVM leaf at `d16`:**
Under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`:
1. Full `IxVMCompiledConclusion VSet.{u} d16`;
2. A single run-tied witness `p` (`ParamsByteListOk p ∧ verify p d = 1 ∧ b2m16PureAddr64 p.claim = d`)
   simultaneously establishing:
   - For any self-contained `Check` or `CheckEnv` claim, or any `Binding` claim:
     a strictly non-empty verified environment `env` with
     `Nonempty (Ix.Kernel.Model VSet.{u} env) ∧ Ix.Kernel.Consistent env`;
   - For any self-contained `False`-typed `Check` claim (`IsFalseCheckClaimFor`):
     a pure 3-way run-hashed B2M16 collision (zero `ModelAdviceRemapsAddr` escape) and
     `IxVMNoFalseRunCollision`;
   - For any self-contained `False`-typed `CheckEnv` claim (`IsFalseCheckEnvClaimFor` with
     `refConstBytes` authenticated in the seed tree):
     a pure 3-way run-hashed B2M16 collision directly via
     `AxiomsTreeSemantics.verify_checkEnv_no_False_runHashed_anyAdvice` (zero
     `ModelAdviceRemapsAddr` escape) and `IxVMNoFalseRunCollision`. -/
def IxVMVSetLeafConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (d16 : Digest16) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let d := addr64OfDigest16 d16
  IxVMCompiledConclusion Ix.Kernel.VSet.{u} d16 ∧
  ∃ p : IxCCAiur.IxVM.VerifyParams,
    ParamsByteListOk p ∧
    IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
    b2m16PureAddr64 p.claim = d ∧
    (((((IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .check ∨
        (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .checkEnv) ∧
       ClaimBytesSelfContained p.claim) ∨
      (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .binding) →
      ∃ env : Ix.Kernel.Env .anon,
        env.consts ≠ [] ∧
        IxCCAiur.IxVM.Soundness.KernelModelBundle Ix.Kernel.VSet.{u} env ∧
        Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} env) ∧
        Ix.Kernel.Consistent env) ∧
    (∀ (refClaim refRoleBytes refConstBytes : ByteArray) (rt : WRoleTable) (falseAddr : Addr64),
      IsFalseCheckClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr →
        (ClaimBytesCollision p refClaim ∨
         RoleTableBytesCollision p
           (parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         ConstBytesCollision p refConstBytes) ∧
        IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes) ∧
    (∀ (refClaim refRoleBytes refConstBytes : ByteArray) (rt : WRoleTable) (falseAddr : Addr64),
      IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr →
      (∀ seeds,
        AuthATreeIn p
          (parseAddr64
            (parseClaimContext
              (IxCCAiur.IxVM.Wire.parseClaimHeader
                (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).rest).addr
          seeds →
        IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds) →
        (ClaimBytesCollision p refClaim ∨
         RoleTableBytesCollision p
           (parseClaimContext
             (IxCCAiur.IxVM.Wire.parseClaimHeader
               (IxCCAiur.IxVM.Wire.byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         ConstBytesCollision p refConstBytes) ∧
        IxVMNoFalseRunCollision d16 refClaim refRoleBytes refConstBytes)

/-- Upgrade `IxVMCompiledConclusion VSet.{u} d16` directly to `IxVMVSetLeafConclusion hΩ d16`. -/
theorem ixvmVSetLeafConclusion_of_compiledConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {d16 : Digest16}
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16) :
    IxVMVSetLeafConclusion hΩ d16 := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  refine ⟨hConc, ?_⟩
  obtain ⟨p, hOk, hv, hHash, _, hKernel, _, _, _⟩ := hConc
  let d := addr64OfDigest16 d16
  refine ⟨p, hOk, hv, hHash, ?_, ?_, ?_⟩
  · intro hCase
    rcases hCase with ⟨hChk, hSC⟩ | hBind
    · have hNoAsm := claimStoreFrontier_eq_none_of_claimBytes
        (p := p) (d0 := d.lo.w0) (d1 := d.lo.w1) (d2 := d.lo.w2) (d3 := d.lo.w3)
        (d4 := d.lo.w4) (d5 := d.lo.w5) (d6 := d.lo.w6) (d7 := d.lo.w7) (d8 := d.hi.w0) (d9 := d.hi.w1) (d10 := d.hi.w2) (d11 := d.hi.w3) (d12 := d.hi.w4) (d13 := d.hi.w5) (d14 := d.hi.w6) (d15 := d.hi.w7) hSC
      have hKind :
          (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .check ∨
          (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .checkEnv ∨
          (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .eval ∨
          (IxCCAiur.IxVM.Wire.parseClaimHeader p.claim).kind = .binding := by
        rcases hChk with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      obtain ⟨_, env, hNe, hB, hMod, hCons⟩ :=
        hKernel hKind (fun rt st hSome => by rw [hNoAsm] at hSome; cases hSome)
      exact ⟨env, hNe, hB, hMod, hCons⟩
    · have hSemB := @verify_binding_semantic.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7
        hv hBind
      obtain ⟨env, hNe, _, hB, hMod, hCons⟩ :=
        @verifySelfContainedSemantic_nonempty_env.{u + 1} Ix.Kernel.VSet.{u}
          (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) p
          ⟨⟨d.lo.w0, d.lo.w1, d.lo.w2, d.lo.w3, d.lo.w4, d.lo.w5, d.lo.w6, d.lo.w7⟩, ⟨d.hi.w0, d.hi.w1, d.hi.w2, d.hi.w3, d.hi.w4, d.hi.w5, d.hi.w6, d.hi.w7⟩⟩ (.binding hSemB)
      exact ⟨env, hNe, hB, hMod, hCons⟩
  · intro refClaim refRoleBytes refConstBytes rt falseAddr hFalse
    obtain ⟨hRef, hKind, hSC, hRoleHash, hRoleParse, hConstHash, hFalseConst⟩ := hFalse
    have hCol := @verify_check_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 refClaim refRoleBytes refConstBytes rt falseAddr
      hv hOk hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst
    exact ⟨hCol, ⟨p, hOk, hv, hHash, hCol⟩⟩
  · intro refClaim refRoleBytes refConstBytes rt falseAddr hFalse hSeedMem
    obtain ⟨hRef, hKind, hSC, hRoleHash, hRoleParse, hFalseConst⟩ := hFalse
    have hCol := @verify_checkEnv_no_False_runHashed_anyAdvice.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
      p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 refClaim refRoleBytes refConstBytes rt falseAddr
      hv hOk hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalseConst
    exact ⟨hCol, ⟨p, hOk, hv, hHash, hCol⟩⟩

/-- **Full concrete `VSet.{u}` leaf conclusion (`IxVMVSetFullLeafConclusion`):**
extends `IxVMVSetLeafConclusion hΩ d16` by also recording the full unconditional
`IxVMNoFalseCheckEnvRunCollision` conclusion for any self-contained `False`-typed `CheckEnv`
claim (`IsFalseCheckEnvClaimFor`). Keeps `IxVMVSetLeafConclusion` untouched for backwards
compatibility. -/
def IxVMVSetFullLeafConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) (d16 : Digest16) : Prop :=
  IxVMVSetLeafConclusion hΩ d16 ∧
  (∀ (refClaim refRoleBytes refConstBytes : ByteArray) (rt : WRoleTable) (falseAddr : Addr64),
    IsFalseCheckEnvClaimFor d16 refClaim refRoleBytes refConstBytes rt falseAddr →
      IxCCAiur.IxVM.CompiledChain.IxVMNoFalseCheckEnvRunCollision d16 refClaim refRoleBytes refConstBytes)

/-- Upgrade `IxVMCompiledConclusion VSet.{u} d16` directly to `IxVMVSetFullLeafConclusion hΩ d16`. -/
theorem ixvmVSetFullLeafConclusion_of_compiledConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {d16 : Digest16}
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16) :
    IxVMVSetFullLeafConclusion hΩ d16 :=
  ⟨ixvmVSetLeafConclusion_of_compiledConclusion hΩ hConc, fun _ _ _ _ _ hF =>
    IxCCAiur.IxVM.CompiledChain.ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hF⟩

/-- **Full concrete `VSet.{u}` two-run conclusion (`IxVMVSetFullTwoRunConclusion`):**
combines on `(dB, dA)` (`Binding` run `dB`, typing run `dA`):
1. `IxVMTwoRunConclusion VSet.{u} dA dB` (`Binding + Check` composed model + role-table agreement +
   `PrimEqnEnv` + `EnvExt` transport),
2. `IxVMTwoRunCheckEnvConclusion VSet.{u} dA dB` (`Binding + CheckEnv` composed model + role-table
   agreement + `PrimEqnEnv` + `EnvExt`/`EnvExtCoherent` transport + non-empty seed tree),
3. `IxVMNoFalseBindingAndCheckCollision VSet.{u} dB dA` (two-run `Binding + Check` `no-False`
   modulo pure 3-way run-hashed B2M16 collision), AND
4. `IxVMNoFalseBindingAndCheckEnvCollision VSet.{u} dB dA` (two-run `Binding + CheckEnv` `no-False`
   modulo pure 3-way run-hashed B2M16 collision). -/
def IxVMVSetFullTwoRunConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (dA dB : Digest16) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB ∧
  IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet.{u} dA dB ∧
  (∀ (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
      (rt : WRoleTable) (falseAddr : Addr64),
    IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckClaimFor dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr →
    IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckCollision Ix.Kernel.VSet.{u} dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt) ∧
  (∀ (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
      (rt : WRoleTable) (falseAddr : Addr64),
    IxCCAiur.IxVM.CompiledChain.IsFalseBindingAndCheckEnvClaimFor dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr →
    IxCCAiur.IxVM.CompiledChain.IxVMNoFalseBindingAndCheckEnvCollision Ix.Kernel.VSet.{u} dB dA
      refClaimB refClaimT refRoleBytes refConstBytes rt)

/-- Compose any two accepted compiled `VSet.{u}` leaf conclusions (`hB` on `dB`, `hA` on `dA`) into
`IxVMVSetFullTwoRunConclusion hΩ dA dB`. -/
theorem ixvmVSetFullTwoRunConclusion_of_conclusions
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {dA dB : Digest16}
    (hB : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dB)
    (hA : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA) :
    IxVMVSetFullTwoRunConclusion hΩ dA dB := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  have hTwo : IxVMTwoRunConclusion Ix.Kernel.VSet.{u} dA dB :=
    ixvmTwoRunConclusion_of_conclusions Ix.Kernel.VSet.{u} hB hA
  have hCheckEnv : IxCCAiur.IxVM.CompiledChain.IxVMTwoRunCheckEnvConclusion Ix.Kernel.VSet.{u} dA dB :=
    IxCCAiur.IxVM.CompiledChain.ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hB hA
  exact ⟨hTwo, hCheckEnv,
    fun _ _ _ _ _ _ hF =>
      IxCCAiur.IxVM.CompiledChain.ixvmNoFalseBindingAndCheckCollision_of_twoRun_VSet hΩ hTwo hF,
    fun _ _ _ _ _ _ hFCE =>
      IxCCAiur.IxVM.CompiledChain.ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hCheckEnv hFCE⟩

/-- **Full concrete `VSet.{u}` leaf conclusion with IX-19 content fidelity
(`IxVMVSetFullFidelityLeafConclusion`):** extends `IxVMVSetFullLeafConclusion hΩ d16` with
`IxCCAiur.IxVM.CompiledChain.IxVMCompiledSelfContainedFidelityVSet hΩ d16` (`OwnedPublicFidelity`,
`verify_leaf_fidelity_selfContained_VSet`, and all-declaration `no-False`/`no-Empty`/`no-alias-False`
across mutual defs and single/mutual/nested uniform inductive blocks). -/
def IxVMVSetFullFidelityLeafConclusion (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (d16 : Digest16) : Prop :=
  IxVMVSetFullLeafConclusion hΩ d16 ∧
  IxCCAiur.IxVM.CompiledChain.IxVMCompiledSelfContainedFidelityVSet hΩ d16

/-- Upgrade `IxVMCompiledConclusion VSet.{u} d16` directly to
`IxVMVSetFullFidelityLeafConclusion hΩ d16`. -/
theorem ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}) {d16 : Digest16}
    (hConc : @IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d16) :
    IxVMVSetFullFidelityLeafConclusion hΩ d16 :=
  ⟨ixvmVSetFullLeafConclusion_of_compiledConclusion hΩ hConc,
   IxCCAiur.IxVM.CompiledChain.ixvmCompiledSelfContainedFidelityVSet_of_compiledConclusion hΩ hConc⟩

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmVSetFullFidelityLeafConclusion_of_compiledConclusion

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetLeafConclusion_of_compiledConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmVSetLeafConclusion_of_compiledConclusion

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullLeafConclusion_of_compiledConclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmVSetFullLeafConclusion_of_compiledConclusion

/-- info: 'Refine.EndToEnd.CompiledIxVMAggrE2E.ixvmVSetFullTwoRunConclusion_of_conclusions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmVSetFullTwoRunConclusion_of_conclusions

end Refine.EndToEnd.CompiledIxVMAggrE2E
