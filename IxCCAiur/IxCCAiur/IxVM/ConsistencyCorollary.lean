import IxCCAiur.IxVM.VerifySemantics
import IxCCAiur.IxVM.Fidelity
import IxCCAiur.IxVM.AxiomsTreeSemantics
import IxCCAiur.IxVMCertChain
import IxCK.Kernel.SetTheory.FiniteChain

/-! # Concrete `VSet` Consistency & `no-False` Corollaries (`IxCCAiur.IxVM.ConsistencyCorollary`)

Eliminates the abstract `Ix.Kernel.SetTheory V` typeclass parameter from the consumer-facing
`IxCCAiur.IxVM.verify` and compiled-circuit `IxCC.AiurBackend.IxVMCertChain` soundness theorems
by instantiating `V := Ix.Kernel.VSet.{u}` via `Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ`
under the explicit set-theoretic hypothesis `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}` (`§3.6` /
`E1b-1`).

## Contents
1. **Section 1 — Pure `IxCCAiur.IxVM.verify` Concrete `VSet.{u}` Corollaries:**
   - `verify_selfContained_semantic_VSet`, `verify_check_v10_11_selfContained_semantic_VSet`,
     `verify_checkEnv_v10_11_selfContained_semantic_VSet`,
     `verify_{check,checkEnv,eval}_axiomsTree_sound_VSet` (with `ConstOriginInLoaded` + `Eval` tie).
   - Run-hashed `ByteArray` `no-False` corollaries under `PartitionGlue.ParamsByteListOk` (ALL check
     validators `3, 4, 10, 11`; zero `Blake3CollisionAt`, zero unbounded `∃ raw' : ByteArray`,
     zero `∀ rt`/`∀ mk`/`∀ blobs`, zero `∃ st`):
     `verify_check_no_False_VSet` (`p.advice = []`, 3-way run-hashed collision),
     `verify_check_no_False_anyAdvice_VSet`,
     `verify_checkEnv_no_False_VSet` (`p.advice = []`, 3-way run-hashed collision),
     `verify_checkEnv_no_False_anyAdvice_VSet`.
   - `verify_check_seeds_inhabited_VSet`, `verify_checkEnv_seeds_inhabited_VSet`,
     `verify_binding_and_{check,checkEnv,eval}_composed_VSet`, and
     `verify_binding_and_check_composed_runHashed_VSet`.
2. **Section 2 — Compiled-Circuit `IxVMCertChain` Concrete `VSet.{u}` Soundness & Run-Hashed `no-False` Corollaries:**
   - Every compiled-circuit `no-False` corollary ties `p` directly to the trace via
     `IxVMKernelConclusion` (`A2d-1`, `V1-1`), discharges `ParamsByteListOk` automatically via
     `paramsByteListOk_toPureVerifyParams`, covers ALL check validators `3, 4, 10, 11`, and
     concludes strictly run-hashed `ByteArray` collisions (`ClaimBytesCollision ∨ RoleTableBytesCollision
     ∨ ConstBytesCollision`) or run-authenticated `ModelAdviceRemapsAddr` (provably `False` when
     `p.advice = []`, with explicit `ixvmC_conclusion_check_no_False_noAdvice_VSet` companion):
     - `ixvmC_conclusion_check_no_False_VSet` & `ixvmC_conclusion_check_no_False_noAdvice_VSet`
     - `ixvmC_sound_VSet` & `ixvmC_sound_check_no_False_VSet`
     - `ixvmC_sound_of_compileAndReplayParCertified_VSet` & `ixvmC_certified_check_no_False_VSet`
     - `ixvmC_sound_inlineFuse_VSet` & `ixvmC_fused_check_no_False_VSet`
     - `ixvmC_sound_inlineFuse_except_VSet` & `ixvmC_inlineFuse_except_check_no_False_VSet`
     - `ixvmC_sound_inlineFuse_except_alias_VSet` & `ixvmC_inlineFuse_except_alias_check_no_False_VSet`
     - `ixvmC_sound_alias_VSet` & `ixvmC_alias_check_no_False_VSet` (unfused `"IxVM::verify_claim"`
       alias wrapper matching `--certified-build` / `PureVerifyBridge.ixvmC_sound_alias`, `A2d-4`)
     - `ixvmC_partition_glued_sound_VSet`

## Scope & Honest Foundations Note (`E1b-5`, `A2c-7`, `A2d-6`, `A2d-8`)
- `Ix.Kernel.VSet.OmegaUniverses.{u}` (`IxCK/Kernel/SetTheory/FiniteChain.lean`) is an explicit
  pure-Lean set-theoretic assumption postulating an ω-chain of Grothendieck universes
  (`IsTGUniverse`) inside Aczel's `VSet.{u}` (unprovable unconditionally inside Lean by Gödel's
  second incompleteness theorem; every finite prefix `FiniteSetTheory n` is unconditionally
  inhabited in Lean's universe hierarchy via `VSet.finiteSetTheory0` .. `VSet.finiteSetTheory4`).
  This module does NOT claim a formally proved equivalence between `VSet.OmegaUniverses` and
  Carneiro's Mathlib `OmegaInaccessibles` predicate or Lean's exact consistency strength.
- `IsRefFalseConst` covers singleton `.defn`/`.axio` targets whose wire type is literally
  `.ref rIdx .nil` pointing to `falseAddr` (with `keyOfAddr rt falseAddr = falseName` checked on
  the consumer's concrete role table `rt`); inductive blocks (`A2c-4`/`V1-8`), non-literal `False`
  aliases, and compositional (assumption-tree) claims lie outside `IsRefFalseConst` / `hSC`.
- Legacy channel-7 model advice has been retired (`PureVerify.lean` ignores `p.advice`); all
  inductive blocks go through the uniform checked inductive installer (`IxCK` `checkBlockFast`),
  so `ModelAdviceRemapsAddr` is eliminated unconditionally for arbitrary `p.advice` across all
  `Check`, `CheckEnv`, and two-run `Binding + Check` / `Binding + CheckEnv` `no-False` corollaries
  (including `ixvmC_conclusion_check_no_False_VSet`).
- Remaining non-certified boundaries outside the Lean proof chain remain unchanged: Rust
  Multi-STARK/FRI/LogUp cryptographic soundness, `aiur⟦⟧` DSL elaboration, Rust vs pure-Lean
  BLAKE3 (`@[implemented_by]`), and the explicit compiler/circuit hypotheses of `ixvmC_sound*`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ConsistencyCorollary

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Ix.Kernel (Env ConstantInfo Key PrimEnable PrimEnableValid PrimEnableValidND
  EnvExt EnvExtThmBlind VSet falseName emptyName reservedBasisNames)
open Ix.Kernel.Model (EnvModelT)
open IxCC.Fir (Program Fun FunId)
open IxCC.Ixon (Address)
open IxCC.Key (CtorKey)
open IxCC.Fir.Shape (ShapeCert)
open IxCC.AiurBackend.Lower (qualified funName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.TypedLower (LoweredProgram)
open IxCC.AiurBackend.Gadgets (WorldHasFn)
open IxCC.AiurBackend.WitnessIO (IxVMIOWorld streamToDataByteListFn)
open IxCC.AiurBackend.ParamsEntry
  (ParamsDesc ParamsReadersWorld paramsEntryParamNames paramsEntryBody paramsEntryFn
   checkU32Fn readDigestFn readKeyedBytesFn readKeyedTagsFn readParamsFn)
open IxCC.AiurBackend.FirPassCompose (FirChain)
open IxCC.AiurBackend.BigNatLower (BigNatPlan lowerProgramWithBigNat)
open IxCC.AiurBackend.BigNatWholeProof (bigCoreProgram BigLoweredWorld BigPtrEqClockBudgetRelative isUnboundFnName)
open IxCC.AiurBackend.BigNatChainBridge (BigBoundSoundRelative)
open IxCC.AiurBackend.InlineFuseDriverBridge
  (checkInlineFuseDriver checkInlineFuseDriverExcept unfusedWorld unfusedWorldExcept
   U32WorldSpecBounded)
open IxCC.AiurBackend.IxVMCertChain
  (G toPureVerifyParams paramsByteListOk_toPureVerifyParams goldilocksDigestWords
   paramsBigRepClean CD3RootAgreement IxVMKernelConclusion ixvmGroupedClockBound
   ixvmInlineFuseClockBound ixvmC_sound ixvmC_sound_of_compileAndReplayParCertified
   compiledOfCertified ixvmC_sound_inlineFuse ixvmC_sound_inlineFuse_except
   ixvmC_sound_inlineFuse_except_alias ixvmC_partition_glued_sound isIxVMIOQName)
open IxCCAiur.IxVM
open IxCCAiur.IxVM.Wire
open IxCCAiur.IxVM.IxonWire
open IxCCAiur.IxVM.ClaimVerify
open IxCCAiur.IxVM.VerifySemantics
open IxCCAiur.IxVM.AxiomsTreeSemantics

universe u

/-! ## Section 1: Pure `IxCCAiur.IxVM.verify` Concrete `VSet.{u}` Corollaries -/

/-- **Unified `VerifySelfContainedSemantic` on concrete `VSet.{u}` (zero `SetTheory` parameter):**
given `hΩ : VSet.OmegaUniverses.{u}`, every accepted self-contained kernel-checked claim
(`Eval`, `Check`, `CheckEnv`, `Binding`) satisfies `VerifySelfContainedSemantic` in `VSet.{u}`. -/
theorem verify_selfContained_semantic_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind :
      let hdr := parseClaimHeader p.claim
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding)
    (hSC : ClaimBytesSelfContained p.claim) :
    @VerifySelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact verify_selfContained_semantic.{u + 1} VSet.{u} h hKind
    (claimStoreFrontier_eq_none_of_claimBytes hSC)

/-- **Run-Hashed Concrete `VSet.{u}` Consumer-Usable `Check` `no-False` Corollary (`p.advice = []`,
ALL check validators `3, 4, 10, 11`, zero `Blake3CollisionAt`, zero unbounded `∃ raw' : ByteArray`,
zero `∀ rt`/`∀ mk`/`∀ blobs`):** pure 3-way run-hashed `ByteArray` collision disjunct. -/
theorem verify_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hNoAdv : p.advice = [])
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p refConstBytes :=
  @verify_check_no_False_runHashed.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 refClaim refRoleBytes refConstBytes rt falseAddr
    h hPOk hNoAdv hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-- **Run-Hashed Concrete `VSet.{u}` Consumer-Usable `Check` `no-False` Corollary (arbitrary
`p.advice`, ALL check validators `3, 4, 10, 11`, zero `ModelAdviceRemapsAddr`):**
pure 3-way run-hashed `ByteArray` collision disjunct unconditionally for arbitrary `p.advice`. -/
theorem verify_check_no_False_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p refConstBytes :=
  @verify_check_no_False_runHashed_anyAdvice.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 refClaim refRoleBytes refConstBytes rt falseAddr
    h hPOk hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-- **Run-Hashed Concrete `VSet.{u}` Consumer-Usable `CheckEnv` `no-False` Corollary (`p.advice = []`,
ALL check validators `3, 4, 10, 11`).** -/
theorem verify_checkEnv_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hNoAdv : p.advice = [])
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn p
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
        seeds →
      WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p refConstBytes :=
  @verify_checkEnv_no_False_runHashed.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 refClaim refRoleBytes refConstBytes rt falseAddr
    h hPOk hNoAdv hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalseConst

/-- **Run-Hashed Concrete `VSet.{u}` Consumer-Usable `CheckEnv` `no-False` Corollary (arbitrary
`p.advice`, ALL check validators `3, 4, 10, 11`, zero `ModelAdviceRemapsAddr`):**
pure 3-way run-hashed `ByteArray` collision disjunct unconditionally for arbitrary `p.advice`. -/
theorem verify_checkEnv_no_False_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn p
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
        seeds →
      WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision p refConstBytes :=
  @verify_checkEnv_no_False_runHashed_anyAdvice.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 refClaim refRoleBytes refConstBytes rt falseAddr
    h hPOk hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalseConst

/-- **Two-Run Concrete `VSet.{u}` `Binding + Check` `no-False` Corollary (ALL check validators
`3, 4, 10, 11`, arbitrary `pB.advice` & `pT.advice`, zero `ModelAdviceRemapsAddr`).** -/
theorem verify_binding_and_check_no_False_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hRefB : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hRefT : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15))
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision pB refClaimB ∨
     RoleTableBytesCollision pB bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision pT refClaimT ∨
     RoleTableBytesCollision pT bindAddr refRoleBytes ∨
     ConstBytesCollision pT refConstBytes) :=
  @verify_binding_and_check_no_False_runHashed_anyAdvice.{u + 1} VSet.{u}
    (VSet.setTheoryOfOmegaUniverses hΩ)
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
    refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
    hBOk hTOk hB hRefB hKindB hT hRefT hKindT hSC hBindEq hRoleHash hRoleParse hConstHash
    hFalseConst

/-- **Two-Run Concrete `VSet.{u}` `Binding + CheckEnv` `no-False` Corollary (ALL check validators
`3, 4, 10, 11`, arbitrary `pB.advice` & `pT.advice`, zero `ModelAdviceRemapsAddr`).** -/
theorem verify_binding_and_checkEnv_no_False_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hRefB : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hRefT : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
      (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15))
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn pT
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr
        seeds →
      WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision pB refClaimB ∨
     RoleTableBytesCollision pB bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision pT refClaimT ∨
     RoleTableBytesCollision pT bindAddr refRoleBytes ∨
     ConstBytesCollision pT refConstBytes) :=
  @verify_binding_and_checkEnv_no_False_runHashed_anyAdvice.{u + 1} VSet.{u}
    (VSet.setTheoryOfOmegaUniverses hΩ)
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
    refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr
    hBOk hTOk hB hRefB hKindB hT hRefT hKindT hSC hBindEq hRoleHash hRoleParse hSeedMem
    hFalseConst

/-- **Concrete `VSet.{u}` `Check` `SeedsInhabited` Corollary (`§3.6` + `§3.2`):**
under `VSet.OmegaUniverses.{u}`, every accepted self-contained `Check` claim admits a concrete
`Ix.Kernel.Model VSet.{u} env`, `Ix.Kernel.Consistent env`, and `SeedAllInhabited` on `VSet.{u}`. -/
theorem verify_check_seeds_inhabited_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      @SeedAllInhabited.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) rt p st env
        (parseAddr64 (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr :=
  @verify_check_seeds_inhabited.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 h hKind hSC

/-- **Concrete `VSet.{u}` `CheckEnv` `SeedsInhabited` Corollary (`§3.6` + `§3.2`):**
under `VSet.OmegaUniverses.{u}`, every accepted self-contained `CheckEnv` claim admits a concrete
`Ix.Kernel.Model VSet.{u} env`, `Ix.Kernel.Consistent env`, and `SeedAllInhabited` on `VSet.{u}`
for EVERY leaf `a ∈ seeds`. -/
theorem verify_checkEnv_seeds_inhabited_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (seeds : List Addr64) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      AuthATreeIn p (parseAddr64 (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr seeds ∧
      seeds ≠ [] ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      (∀ a ∈ seeds, @SeedAllInhabited.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) rt p st env a) :=
  @verify_checkEnv_seeds_inhabited.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 h hKind hSC

/-- **Concrete `VSet.{u}` Binding + `Check` Composition (`§3.6` + `§3.4`):**
under `VSet.OmegaUniverses.{u}` (zero `SetTheory` parameter remaining), composes accepted
`Binding` and self-contained `Check` runs sharing `bindAddr` with unconditional native-op
transport across `EnvExt` and `EnvExtThmBlind` and concrete `VSet.{u}` models. -/
theorem verify_binding_and_check_composed_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .check)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let targetAddr := (parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) ∧
    @CheckSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15) ∧
    (RoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (envB envT : Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envT) ∧
        Ix.Kernel.Consistent envT ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci) ∧
        SeedStoredInEnv rt pT envT targetAddr) :=
  @verify_binding_and_check_composed.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
    hB hKindB hT hKindT hSC hBindEq

/-- **Concrete `VSet.{u}` Binding + `CheckEnv` Composition (`§3.6` + `§3.4`).** -/
theorem verify_binding_and_checkEnv_composed_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let rootAddr := (parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) ∧
    @CheckEnvSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15) ∧
    (RoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (seeds : List Addr64) (envB envT : Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        AuthATreeIn pT rootAddr seeds ∧
        seeds ≠ [] ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envT) ∧
        Ix.Kernel.Consistent envT ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci) ∧
        (∀ a ∈ seeds, SeedStoredInEnv rt pT envT a)) :=
  @verify_binding_and_checkEnv_composed.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
    hB hKindB hT hKindT hSC hBindEq

/-- **Concrete `VSet.{u}` Binding + `Eval` Composition (`§3.6` + `§3.4`).** -/
theorem verify_binding_and_eval_composed_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .eval)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let pIn := parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest
    let pOut := parseAddr64 pIn.rest
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) ∧
    @EvalSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15) ∧
    (RoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (envB envT : Env .anon)
        (hsem : EvalSound.EvalPairSemantic envT (keyOfAddr rt pIn.addr) (keyOfAddr rt pOut.addr)),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envT) ∧
        Ix.Kernel.Consistent envT ∧
        Ix.Kernel.Rules.DefEq envT 0 hsem.vIn hsem.vOut ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci)) :=
  @verify_binding_and_eval_composed.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
    hB hKindB hT hKindT hSC hBindEq

/-! ## Section 2: Compiled-Circuit `IxVMCertChain` Concrete `VSet.{u}` Corollaries -/

/-- **Pure 3-Way Run-Hashed `Check` `no-False` Bridge on `IxVMKernelConclusion` (`VSet.{u}`,
ALL check validators `3, 4, 10, 11`, arbitrary `p.advice`, zero `ModelAdviceRemapsAddr`):**
unconditionally eliminates `ModelAdviceRemapsAddr` for arbitrary `p.advice`. -/
theorem ixvmC_conclusion_check_no_False_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
      (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
    RoleTableBytesCollision (toPureVerifyParams p)
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision (toPureVerifyParams p) refConstBytes :=
  verify_check_no_False_anyAdvice_VSet hΩ hConc.2.2.2.2.1
    (paramsByteListOk_toPureVerifyParams p) hRef hKind hSC hRoleHash hRoleParse hConstHash
    hFalseConst

/-- **Pure 3-Way Run-Hashed `Check` `no-False` Bridge on `IxVMKernelConclusion` (`VSet.{u}`,
ALL check validators `3, 4, 10, 11`, arbitrary `p.advice`, zero `ModelAdviceRemapsAddr`):**
alias of `ixvmC_conclusion_check_no_False_anyAdvice_VSet` concluding strictly the pure 3-way
run-hashed BLAKE3 collision. -/
theorem ixvmC_conclusion_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
      (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
    RoleTableBytesCollision (toPureVerifyParams p)
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision (toPureVerifyParams p) refConstBytes :=
  ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC hRoleHash
    hRoleParse hConstHash hFalseConst

/-- **Advice-Free (`p.advice = []`) Run-Hashed `no-False` Bridge on `IxVMKernelConclusion`:**
specialization of `ixvmC_conclusion_check_no_False_anyAdvice_VSet` (which already holds for
arbitrary `p.advice`). -/
theorem ixvmC_conclusion_check_no_False_noAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (_hNoAdv : p.advice = [])
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
      (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
    RoleTableBytesCollision (toPureVerifyParams p)
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision (toPureVerifyParams p) refConstBytes :=
  ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC hRoleHash hRoleParse
    hConstHash hFalseConst

/-- **Pure 3-Way Run-Hashed `CheckEnv` `no-False` Bridge on `IxVMKernelConclusion` (`VSet.{u}`,
ALL check validators `3, 4, 10, 11`, arbitrary `p.advice`, zero `ModelAdviceRemapsAddr`).** -/
theorem ixvmC_conclusion_checkEnv_no_False_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
      (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn (toPureVerifyParams p)
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
        seeds →
      WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
    RoleTableBytesCollision (toPureVerifyParams p)
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    ConstBytesCollision (toPureVerifyParams p) refConstBytes :=
  verify_checkEnv_no_False_anyAdvice_VSet hΩ hConc.2.2.2.2.1
    (paramsByteListOk_toPureVerifyParams p) hRef hKind hSC hRoleHash hRoleParse hSeedMem
    hFalseConst

/-- **Two-Run `Binding + Check` Run-Hashed `no-False` Bridge on `IxVMKernelConclusion` (`VSet.{u}`,
ALL check validators `3, 4, 10, 11`, arbitrary `pB.advice` & `pT.advice`, zero `ModelAdviceRemapsAddr`).** -/
theorem ixvmC_conclusion_binding_and_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : IxCC.AiurBackend.ParamsEntry.VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : G}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : G}
    {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRefB : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15)
    (hConcB : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) pB
      (goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hRefT : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
      goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15)
    (hConcT : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) pT
      (goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15))
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision (toPureVerifyParams pB) refClaimB ∨
     RoleTableBytesCollision (toPureVerifyParams pB) bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision (toPureVerifyParams pT) refClaimT ∨
     RoleTableBytesCollision (toPureVerifyParams pT) bindAddr refRoleBytes ∨
     ConstBytesCollision (toPureVerifyParams pT) refConstBytes) :=
  verify_binding_and_check_no_False_anyAdvice_VSet hΩ
    (paramsByteListOk_toPureVerifyParams pB) (paramsByteListOk_toPureVerifyParams pT)
    hConcB.2.2.2.2.1 hRefB hKindB hConcT.2.2.2.2.1 hRefT hKindT hSC hBindEq
    hRoleHash hRoleParse hConstHash hFalseConst

/-- **Two-Run `Binding + CheckEnv` Run-Hashed `no-False` Bridge on `IxVMKernelConclusion` (`VSet.{u}`,
ALL check validators `3, 4, 10, 11`, arbitrary `pB.advice` & `pT.advice`, zero `ModelAdviceRemapsAddr`).** -/
theorem ixvmC_conclusion_binding_and_checkEnv_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : IxCC.AiurBackend.ParamsEntry.VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : G}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : G}
    {refClaimB refClaimT refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRefB : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimB) =
      goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15)
    (hConcB : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) pB
      (goldilocksDigestWords dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15))
    (hKindB : (parseClaimHeader (byteListOfByteArray refClaimB)).kind = .binding)
    (hRefT : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaimT) =
      goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15)
    (hConcT : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) pT
      (goldilocksDigestWords dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15))
    (hKindT : (parseClaimHeader (byteListOfByteArray refClaimT)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaimT))
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader (byteListOfByteArray refClaimB)).rest).rest).addr =
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn (toPureVerifyParams pT)
        (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).rest).addr
        seeds →
      WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    let bindAddr :=
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaimT)).rest).bindingAddr
    (ClaimBytesCollision (toPureVerifyParams pB) refClaimB ∨
     RoleTableBytesCollision (toPureVerifyParams pB) bindAddr refRoleBytes ∨
     (allRolesBoundB rt = true ∧
      PrimEqnsBridge.AllEqnsBound rt ∧
      ∃ envB : Env .anon,
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB)) ∧
    (ClaimBytesCollision (toPureVerifyParams pT) refClaimT ∨
     RoleTableBytesCollision (toPureVerifyParams pT) bindAddr refRoleBytes ∨
     ConstBytesCollision (toPureVerifyParams pT) refConstBytes) :=
  verify_binding_and_checkEnv_no_False_anyAdvice_VSet hΩ
    (paramsByteListOk_toPureVerifyParams pB) (paramsByteListOk_toPureVerifyParams pT)
    hConcB.2.2.2.2.1 hRefB hKindB hConcT.2.2.2.2.1 hRefT hKindT hSC hBindEq
    hRoleHash hRoleParse hSeedMem hFalseConst

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_sound` (zero `SetTheory` parameter remaining).** -/
theorem ixvmC_sound_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound.{u + 1} VSet.{u} hc prepared lw hbc hix compiled physical certified bits
    groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded
    hbud hBound hEmpty hfuel

/-- **Run-Hashed `p`-Tied End-to-End Compiled-Circuit `no-False` Corollary (`ixvmC_sound`, `VSet.{u}`,
ALL check validators `3, 4, 10, 11`, closing `A2d-1` + `A2d-2` + `A2d-3`):**
ties the witness `p` directly to the accepted trace via `IxVMKernelConclusion`. -/
theorem ixvmC_sound_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let p' := toPureVerifyParams p
      let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
      PartitionGlue.ParamsByteListOk p' ∧
      IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
      (ClaimBytesCollision p' refClaim ∨
       RoleTableBytesCollision p'
         (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       ConstBytesCollision p' refConstBytes) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_VSet hΩ hc prepared lw hbc hix compiled physical certified bits
    groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded
    hbud hBound hEmpty hfuel
  exact ⟨p, paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1, hConc.2.2.2.2.2.1, hConc,
    ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC
      hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_sound_of_compileAndReplayParCertified`
(zero `SetTheory` parameter remaining).** -/
theorem ixvmC_sound_of_compileAndReplayParCertified_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system
      ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system
        ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums =
      some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    let compiled := compiledOfCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program prepared.entries
        compiled.circuit.artifact ∧
      (∃ replays maxChosenDeg,
        Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
          logBlowup extDegree isZk = .ok (compiled, replays, maxChosenDeg)) ∧
      ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
        @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
          (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound_of_compileAndReplayParCertified.{u + 1} VSet.{u} hc prepared lw hbc hix hcomp
    physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc
    hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows
    checked arguments decoded hbud hBound hEmpty hfuel

/-- **Run-Hashed `p`-Tied Certified `compileAndReplayParCertified` `no-False` Corollary (`VSet.{u}`,
ALL check validators `3, 4, 10, 11`, closing `A2d-1` + `A2d-2` + `A2d-3`):**
preserves `ArtifactValid` and ties `p` directly to the trace via `IxVMKernelConclusion`. -/
theorem ixvmC_certified_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld P4 cert sched lp bigPlan prepared.environment.source.world
      (bindings.map Prod.fst))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    {compCfg : Aiur.Optimized.Config} {perChipDegreeBudget : Bool}
    {logBlowup extDegree : Nat} {isZk : Bool}
    (hcomp : (Aiur.Trace.compileAndReplayParCertified prepared compCfg perChipDegreeBudget
      logBlowup extDegree isZk).isOk = true)
    (physical : Aiur.Optimized.Physical.Prepared
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit
      physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system
      ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message
        (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).circuit.system
        ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp).specialized.program.enums =
      some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound
      (compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp)
      rom rows.length bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    let compiled := compiledOfCertified prepared compCfg perChipDegreeBudget logBlowup extDegree isZk hcomp
    Aiur.Optimized.ArtifactValid compiled.circuit.inlined.program prepared.entries
        compiled.circuit.artifact ∧
      ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
        let p' := toPureVerifyParams p
        let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
        PartitionGlue.ParamsByteListOk p' ∧
        IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
          d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
        IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
        @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
        (ClaimBytesCollision p' refClaim ∨
         RoleTableBytesCollision p'
           (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
           refRoleBytes ∨
         ConstBytesCollision p' refConstBytes) := by
  obtain ⟨hValid, _, p, hConc⟩ := ixvmC_sound_of_compileAndReplayParCertified_VSet hΩ hc prepared lw
    hbc hix hcomp physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0
    desc hdesc hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside
    hrows checked arguments decoded hbud hBound hEmpty hfuel
  exact ⟨hValid, p, paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1, hConc.2.2.2.2.2.1, hConc,
    ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC
      hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_sound_inlineFuse`
(zero `SetTheory` parameter remaining).** -/
theorem ixvmC_sound_inlineFuse_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound_inlineFuse.{u + 1} VSet.{u} hc prepared hlow hbc hRunTier hRunSub hKp hix hdrv
    spec0 compiled physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0
    desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Run-Hashed `p`-Tied Fused `InlineFuse` End-to-End `no-False` Corollary (`VSet.{u}`, ALL check
validators `3, 4, 10, 11`, closing `A2d-1` + `A2d-2` + `A2d-3`).** -/
theorem ixvmC_fused_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hdrv : checkInlineFuseDriver prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorld prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorld prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let p' := toPureVerifyParams p
      let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
      PartitionGlue.ParamsByteListOk p' ∧
      IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
      (ClaimBytesCollision p' refClaim ∨
       RoleTableBytesCollision p'
         (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       ConstBytesCollision p' refConstBytes) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_inlineFuse_VSet hΩ hc prepared hlow hbc hRunTier hRunSub hKp
    hix hdrv spec0 compiled physical certified bits groupPlan activated selected hname hfun hsz
    hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0
    hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel
  exact ⟨p, paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1, hConc.2.2.2.2.2.1, hConc,
    ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC
      hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_sound_inlineFuse_except`
(zero `SetTheory` parameter remaining).** -/
theorem ixvmC_sound_inlineFuse_except_VSet (hΩ : VSet.OmegaUniverses.{u})
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound_inlineFuse_except.{u + 1} VSet.{u} hc prepared hlow hbc hRunTier hRunSub hKp
    hix hskipIO hdrv spec0 compiled physical certified bits groupPlan activated selected hname hfun
    hsz hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront
    hP0 hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Concrete `VSet.{u}` Multi-Leaf Partition Gluing Corollary (`§3.6`):**
zero `SetTheory` parameter remaining. -/
theorem ixvmC_partition_glued_sound_VSet (hΩ : VSet.OmegaUniverses.{u}) {n : Nat}
    {leafEnvs : Fin n → Env .anon} {X : Env .anon}
    (hsched : Ix.Kernel.PartitionSchedule n leafEnvs X) :
    @EnvModelT.{u + 1} .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) .verified X ∧
    Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) X) ∧
    Ix.Kernel.Consistent X ∧
    (∀ c ∈ X.consts, c.toConstantVal.type = .const emptyName [] → False) ∧
    (∀ (k : Fin n) (name : Key .anon) (c : ConstantInfo .anon),
      (leafEnvs k).find? name = some c →
      c.toConstantVal.type = .const falseName [] → False) ∧
    (∀ (k : Fin n) (name : Key .anon) (c : ConstantInfo .anon),
      (leafEnvs k).find? name = some c →
      c.toConstantVal.type = .const emptyName [] → False) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_partition_glued_sound.{u + 1} VSet.{u} hsched

/-! ## Section 3: Non-Vacuous Byte-Array `VSet.{u}` Corollaries (Validators `3, 4, 10, 11`, Axioms Trees, `_except_alias`) -/

/-- **Concrete `VSet.{u}` Validator `10`/`11` (`eval_root`) Self-Contained `Check` Semantic Soundness
(`§3.5` / `A2-F9` / `B1c-8`, zero `SetTheory` parameter remaining).** -/
theorem verify_check_v10_11_selfContained_semantic_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hVal : (parseClaimHeader p.claim).validator = 10 ∨
            (parseClaimHeader p.claim).validator = 11)
    (hSC : ClaimBytesSelfContained p.claim) :
    @CheckEvalAssumedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  @verify_check_v10_11_selfContained_semantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 h hKind hVal hSC

/-- **Concrete `VSet.{u}` Validator `10`/`11` (`eval_root`) Self-Contained `CheckEnv` Semantic Soundness
(`§3.5` / `A2-F9` / `B1c-8`, zero `SetTheory` parameter remaining).** -/
theorem verify_checkEnv_v10_11_selfContained_semantic_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hVal : (parseClaimHeader p.claim).validator = 10 ∨
            (parseClaimHeader p.claim).validator = 11)
    (hSC : ClaimBytesSelfContained p.claim) :
    @CheckEnvEvalAssumedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p (IxCCAiur.IxVM.Wire.addr64OfWords16 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) :=
  @verify_checkEnv_v10_11_selfContained_semantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 h hKind hVal hSC

/-- **Concrete `VSet.{u}` Axioms-Tree Non-Installation Theorem for `Check` (ALL validators `3, 4, 10, 11`,
`B1d-2`, `V1-10`, zero `SetTheory` parameter remaining).** -/
theorem verify_check_axiomsTree_sound_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim)
    (hHasAx : (parseClaimContext (parseClaimHeader p.claim).rest).hasAxioms = true) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pTarget := parseAddr64 pCtx.rest
    ∃ (axLeaves : List Addr64) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthATreeIn p pCtx.axiomsAddr axLeaves ∧
      AuthRoleTableIn p pCtx.bindingAddr rt ∧
      @EnvModelT.{u + 1} .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) .verified env ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      SeedStoredInEnv rt p env pTarget.addr ∧
      LoadedEnvInv p.index st ∧
      (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci) ∧
      (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) :=
  @verify_check_axiomsTree_sound.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 h hKind hSC hHasAx

/-- **Concrete `VSet.{u}` Axioms-Tree Non-Installation Theorem for `CheckEnv` (ALL validators `3, 4, 10, 11`,
`B1d-2`, `V1-10`, zero `SetTheory` parameter remaining).** -/
theorem verify_checkEnv_axiomsTree_sound_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim)
    (hHasAx : (parseClaimContext (parseClaimHeader p.claim).rest).hasAxioms = true) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pRoot := parseAddr64 pCtx.rest
    ∃ (axLeaves seeds : List Addr64) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthATreeIn p pCtx.axiomsAddr axLeaves ∧
      AuthATreeIn p pRoot.addr seeds ∧
      seeds ≠ [] ∧
      AuthRoleTableIn p pCtx.bindingAddr rt ∧
      @EnvModelT.{u + 1} .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) .verified env ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      (∀ a ∈ seeds, SeedStoredInEnv rt p env a) ∧
      LoadedEnvInv p.index st ∧
      (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci) ∧
      (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) :=
  @verify_checkEnv_axiomsTree_sound.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 h hKind hSC hHasAx

/-- **Concrete `VSet.{u}` Axioms-Tree Non-Installation Theorem for `Eval` (`B1d-2`, `V1-10`,
zero `SetTheory` parameter remaining).** -/
theorem verify_eval_axiomsTree_sound_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .eval)
    (hSC : ClaimBytesSelfContained p.claim)
    (hHasAx : (parseClaimContext (parseClaimHeader p.claim).rest).hasAxioms = true) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pIn := parseAddr64 pCtx.rest
    let pOut := parseAddr64 pIn.rest
    ∃ (axLeaves : List Addr64) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon)
      (hsem : EvalSound.EvalPairSemantic env (keyOfAddr rt pIn.addr) (keyOfAddr rt pOut.addr)),
      AuthATreeIn p pCtx.axiomsAddr axLeaves ∧
      AuthRoleTableIn p pCtx.bindingAddr rt ∧
      AuthConstStrictIn p pIn.addr ∧
      AuthConstStrictIn p pOut.addr ∧
      @EnvModelT.{u + 1} .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) .verified env ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      Ix.Kernel.Rules.DefEq env 0 hsem.vIn hsem.vOut ∧
      LoadedEnvInv p.index st ∧
      (∀ ci ∈ env.consts, ConstOriginInLoaded rt st ci) ∧
      (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) :=
  @verify_eval_axiomsTree_sound.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 h hKind hSC hHasAx

/-- **Run-Hashed Concrete `VSet.{u}` Binding + `Check` Composition (`A2c-3`, run-scoped byte-array
`GenuineRoleTableCollisionAt`).** -/
theorem verify_binding_and_check_composed_runHashed_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .check)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let targetAddr := (parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) ∧
    @CheckSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15) ∧
    (GenuineRoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (envB envT : Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envT) ∧
        Ix.Kernel.Consistent envT ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci) ∧
        SeedStoredInEnv rt pT envT targetAddr) :=
  @verify_binding_and_check_composed_runHashed.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
    hBOk hTOk hB hKindB hT hKindT hSC hBindEq

/-- **Run-Hashed Concrete `VSet.{u}` Binding + `CheckEnv` Composition (run-scoped byte-array
`GenuineRoleTableCollisionAt`).** -/
theorem verify_binding_and_checkEnv_composed_runHashed_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 : Nat}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddr64 (parseAddr64 (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let rootAddr := (parseAddr64 (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB (IxCCAiur.IxVM.Wire.addr64OfWords16 dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15) ∧
    @CheckEnvSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT (IxCCAiur.IxVM.Wire.addr64OfWords16 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15) ∧
    (GenuineRoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (seeds : List Addr64) (envB envT : Env .anon),
        AuthRoleTableIn pB bindAddr rt ∧
        AuthRoleTableIn pT bindAddr rt ∧
        AuthATreeIn pT rootAddr seeds ∧
        seeds ≠ [] ∧
        allRolesBoundB rt = true ∧
        PrimEqnsBridge.AllEqnsBound rt ∧
        PrimEqnsBridge.BindingRoleShapes envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB ∧
        Ix.Kernel.Binding.PrimEqnEnv envB.eraseThmVals ∧
        (∀ pe : PrimEnable, PrimEnableValid pe envB ∧ PrimEnableValidND pe envB) ∧
        (∀ X : Env .anon, EnvExt envB X → ∀ pe : PrimEnable, PrimEnableValid pe X) ∧
        (∀ X : Env .anon, EnvExtThmBlind envB X →
          ∀ pe : PrimEnable, PrimEnableValid pe X ∧ PrimEnableValidND pe X) ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envB) ∧
        Ix.Kernel.Consistent envB ∧
        Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) envT) ∧
        Ix.Kernel.Consistent envT ∧
        LoadedEnvInv pB.index stB ∧
        LoadedEnvInv pT.index stT ∧
        (∀ ci ∈ envB.consts, ConstOriginInLoaded rt stB ci) ∧
        (∀ ci ∈ envT.consts, ConstOriginInLoaded rt stT ci) ∧
        (∀ a ∈ seeds, SeedStoredInEnv rt pT envT a)) :=
  @verify_binding_and_checkEnv_composed_runHashed.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dB8 dB9 dB10 dB11 dB12 dB13 dB14 dB15 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 dT8 dT9 dT10 dT11 dT12 dT13 dT14 dT15
    hBOk hTOk hB hKindB hT hKindT hSC hBindEq

/-- **Concrete `VSet.{u}` Specialization of `ixvmC_sound_inlineFuse_except_alias`
(the canonical `"IxVM::verify_claim"` `--params-entry` alias-wrapper preset, zero `SetTheory`
parameter remaining).** -/
theorem ixvmC_sound_inlineFuse_except_alias_VSet (hΩ : VSet.OmegaUniverses.{u})
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name paramsEntryParamNames
      (.call (qualified entryName) (some []) (paramsEntryParamNames.map .var)))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound_inlineFuse_except_alias.{u + 1} VSet.{u} hc prepared hlow hbc hRunTier hRunSub
    hKp hix hskipIO hdrv spec0 compiled physical certified bits groupPlan activated selected hAlias
    hfun hsz hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Run-Hashed `p`-Tied Skip-Exempt Fused `InlineFuse` `no-False` Corollary (`VSet.{u}`, ALL check
validators `3, 4, 10, 11`, closing `A2d-1` + `A2d-2` + `A2d-3`).** -/
theorem ixvmC_inlineFuse_except_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hname : entry.resolved.name = qualified entryName)
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let p' := toPureVerifyParams p
      let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
      PartitionGlue.ParamsByteListOk p' ∧
      IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
      (ClaimBytesCollision p' refClaim ∨
       RoleTableBytesCollision p'
         (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       ConstBytesCollision p' refConstBytes) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_inlineFuse_except_VSet hΩ hc prepared hlow hbc hRunTier hRunSub
    hKp hix hskipIO hdrv spec0 compiled physical certified bits groupPlan activated selected hname
    hfun hsz hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel
  exact ⟨p, paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1, hConc.2.2.2.2.2.1, hConc,
    ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC
      hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Run-Hashed `p`-Tied Fused Alias-Wrapper (`"IxVM::verify_claim"` / `--params-entry`) `no-False`
Corollary (`VSet.{u}`, ALL check validators `3, 4, 10, 11`, closing `A2d-1` + `A2d-2` + `A2d-3`).** -/
theorem ixvmC_inlineFuse_except_alias_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {skip : List String}
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lpOrig lpRun : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)} {roots : List String}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (hlow : lowerProgramWithBigNat P4 cert sched true profileRows = .ok (lpOrig, bigPlan))
    (hbc : bigCoreProgram P4 cert bigPlan = true)
    (hRunTier : lpRun.tier = lpOrig.tier)
    (hRunSub : ∀ g ∈ lpOrig.program.functions,
      isUnboundFnName (bindings.map Prod.fst) g.name → g ∈ lpRun.program.functions)
    (hKp : bigPlan.isEmpty = false →
      IxCC.AiurBackend.KernelPrimSpec.checkKernelPrimWorld prepared.environment.source = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (hskipIO : skip.all (fun nm => !isIxVMIOQName nm) = true)
    (hdrv : checkInlineFuseDriverExcept skip prepared.environment.source roots lpRun = true)
    {u32D bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (spec0 : U32WorldSpecBounded
      (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) u32D)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name paramsEntryParamNames
      (.call (qualified entryName) (some []) (paramsEntryParamNames.map .var)))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches P4 cert root = true)
    (hclean : paramsBigRepClean P4 cert bigPlan desc root = true)
    (hEntryMem : paramsEntryFn desc entryName (funName root) ∈ lpRun.program.functions)
    (hR1 : streamToDataByteListFn desc.byteListDesc ∈ lpRun.program.functions)
    (hR2 : checkU32Fn ∈ lpRun.program.functions)
    (hR3 : readDigestFn desc ∈ lpRun.program.functions)
    (hR4 : readKeyedBytesFn desc ∈ lpRun.program.functions)
    (hR5 : readKeyedTagsFn desc ∈ lpRun.program.functions)
    (hR6 : readParamsFn desc ∈ lpRun.program.functions)
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan
        (unfusedWorldExcept skip prepared.environment.source.world lpRun.program.functions) g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    (bound : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let p' := toPureVerifyParams p
      let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
      PartitionGlue.ParamsByteListOk p' ∧
      IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
      (ClaimBytesCollision p' refClaim ∨
       RoleTableBytesCollision p'
         (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       ConstBytesCollision p' refConstBytes) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_inlineFuse_except_alias_VSet hΩ hc prepared hlow hbc hRunTier
    hRunSub hKp hix hskipIO hdrv spec0 compiled physical certified bits groupPlan activated selected
    hAlias hfun hsz hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound
    hEmpty hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments
    decoded hfuel
  exact ⟨p, paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1, hConc.2.2.2.2.2.1, hConc,
    ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC
      hRoleHash hRoleParse hConstHash hFalseConst⟩

/-! ### Certified Unfused Alias-Wrapper (`--certified-build` / `ixvmC_sound_alias`) Corollaries (`A2d-4`) -/

private theorem evalRhs_withExports_cc (P : Program) (es : List FunId)
    (ρ : IxCC.Fir.Env) (r : IxCC.Fir.Rhs) :
    IxCC.Fir.evalRhs { P with exports := es } ρ r = IxCC.Fir.evalRhs P ρ r := by
  cases r <;> rfl

private theorem eval_withExports_aux_cc (P : Program) (es : List FunId) :
    ∀ k : Nat,
      (∀ ρ J c, IxCC.Fir.eval { P with exports := es } k ρ J c = IxCC.Fir.eval P k ρ J c) ∧
      (∀ f vs, IxCC.Fir.evalCall { P with exports := es } k f vs = IxCC.Fir.evalCall P k f vs) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihK =>
    let P' : Program := { P with exports := es }
    have hCall : ∀ f vs, IxCC.Fir.evalCall P' k f vs = IxCC.Fir.evalCall P k f vs := by
      intro f vs
      have hfunEq : P'.fun? f = P.fun? f := rfl
      rw [IxCC.Fir.evalCall.eq_def, IxCC.Fir.evalCall.eq_def, hfunEq]
      cases P.fun? f with
      | none => rfl
      | some fd =>
        dsimp only
        by_cases hlen : vs.length = fd.params.length
        · simp only [hlen, ↓reduceIte]
          cases k with
          | zero => rfl
          | succ k' => exact (ihK k' (Nat.lt_succ_self k')).1 _ [] fd.body
        · simp only [hlen, ↓reduceIte]
    have hEvalM : ∀ m : Nat,
        (∀ ρ J c, c.size + IxCC.Fir.jweight J ≤ m →
          IxCC.Fir.eval P' k ρ J c = IxCC.Fir.eval P k ρ J c) ∧
        (∀ ρ J key alts d,
          IxCC.Fir.Code.altsSize alts + IxCC.Fir.Code.optSize d + IxCC.Fir.jweight J + 1 ≤ m →
          IxCC.Fir.evalAlts P' k ρ J key alts d = IxCC.Fir.evalAlts P k ρ J key alts d) := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun _ _ c hle => ?_, fun _ _ _ _ _ hle => by omega⟩
        have := IxCC.Fir.Code.size_pos c
        omega
      | succ m ihM =>
        refine ⟨?_, ?_⟩
        · intro ρ J c hle
          cases c with
          | bind x r c' =>
            have hsz : c'.size + IxCC.Fir.jweight J ≤ m := by
              simp only [IxCC.Fir.Code.size] at hle; omega
            cases r with
            | call f as =>
              rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
              cases IxCC.Fir.evalArgs ρ as with
              | none => rfl
              | some vs =>
                dsimp only
                rw [hCall f vs]
                cases IxCC.Fir.evalCall P k f vs with
                | ok _ => exact ihM.1 _ J c' hsz
                | timeout | resource _ | trap | stuck => rfl
            | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
              rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
              rw [evalRhs_withExports_cc P es]
              cases IxCC.Fir.evalRhs P ρ _ with
              | ok _ => exact ihM.1 _ J c' hsz
              | timeout | resource _ | trap | stuck => rfl
          | jp j ps isRec b c' =>
            rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
            have hsz : c'.size +
                IxCC.Fir.jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) ≤ m := by
              simp only [IxCC.Fir.Code.size, IxCC.Fir.jweight, IxCC.Fir.JEntry.weight,
                Bool.false_eq_true, ↓reduceIte] at hle ⊢
              omega
            exact ihM.1 ρ _ c' hsz
          | jmp j as =>
            cases hl : IxCC.Fir.lookupJ j J with
            | none =>
              rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
              rw [hl]
            | some er =>
              rcases er with ⟨e, rest⟩
              rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
              rw [hl]
              cases IxCC.Fir.evalArgs ρ as with
              | none => rfl
              | some vs =>
                dsimp only
                split
                · split
                  · cases k with
                    | zero => rfl
                    | succ k' => exact (ihK k' (Nat.lt_succ_self k')).1 _ _ e.body
                  · rename_i hnc
                    have hcf : e.charged = false := Bool.eq_false_iff.mpr hnc
                    have hw := IxCC.Fir.lookupJ_weight j hl
                    have hsz : e.body.size + IxCC.Fir.jweight (e.after rest) ≤ m := by
                      rw [IxCC.Fir.JEntry.jweight_after]
                      simp only [IxCC.Fir.JEntry.weight, hcf, Bool.false_eq_true, ↓reduceIte] at hw
                      simp only [IxCC.Fir.Code.size] at hle; omega
                    exact ihM.1 _ _ e.body hsz
                · rfl
          | case x alts d =>
            rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only [P']
            cases ρ.get? x with
            | none => rfl
            | some v =>
              dsimp only
              cases v.asCtor P.known with
              | none => rfl
              | some kc =>
                exact ihM.2 ρ J kc.1 alts d (by simp only [IxCC.Fir.Code.size] at hle; omega)
          | ret _ | trap =>
            rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]
          | tcall f as =>
            rw [IxCC.Fir.eval.eq_def, IxCC.Fir.eval.eq_def]; dsimp only
            cases IxCC.Fir.evalArgs ρ as with
            | none => rfl
            | some vs => exact hCall f vs
        · intro ρ J key alts d hle
          cases alts with
          | nil =>
            rw [IxCC.Fir.evalAlts.eq_def, IxCC.Fir.evalAlts.eq_def]; dsimp only
            cases d with
            | none => rfl
            | some c =>
              exact ihM.1 ρ J c (by
                simp only [IxCC.Fir.Code.altsSize, IxCC.Fir.Code.optSize] at hle; omega)
          | cons hd tl =>
            rcases hd with ⟨key', body⟩
            rw [IxCC.Fir.evalAlts.eq_def, IxCC.Fir.evalAlts.eq_def]; dsimp only
            split
            · exact ihM.1 ρ J body (by
                simp only [IxCC.Fir.Code.altsSize] at hle; omega)
            · exact ihM.2 ρ J key tl d (by
                simp only [IxCC.Fir.Code.altsSize] at hle
                have := IxCC.Fir.Code.size_pos body; omega)
    exact ⟨fun ρ J c => (hEvalM (c.size + IxCC.Fir.jweight J)).1 ρ J c (Nat.le_refl _), hCall⟩

private theorem firRun_withExports_cc (P : Program) (es : List FunId)
    (k : Nat) (f : FunId) (args : List IxCC.Fir.Val) :
    IxCC.Fir.run { P with exports := es } k f args = IxCC.Fir.run P k f args :=
  (eval_withExports_aux_cc P es k).2 f args

private theorem firEncBytes_withExports_cc (P : Program) (es : List FunId)
    (desc : ParamsDesc) (bs : List UInt8) :
    IxCC.AiurBackend.ParamsEntry.firEncBytes { P with exports := es } desc bs =
      IxCC.AiurBackend.ParamsEntry.firEncBytes P desc bs := by
  induction bs with
  | nil => rfl
  | cons b _ ih =>
    exact congrArg
      (fun tl => IxCC.Fir.Val.ctor (IxCC.AiurBackend.ParamsEntry.ctorInfoAt P desc.bytes.idxCons)
        [.lit (.nat b.toNat), tl]) ih

private theorem firEncBytesList_withExports_cc (P : Program) (es : List FunId)
    (desc : ParamsDesc) (xs : List (DigestWords × List UInt8)) :
    IxCC.AiurBackend.ParamsEntry.firEncBytesList { P with exports := es } desc xs =
      IxCC.AiurBackend.ParamsEntry.firEncBytesList P desc xs := by
  induction xs with
  | nil => rfl
  | cons kb _ ih =>
    have hhd : IxCC.AiurBackend.ParamsEntry.firEncBytesPair { P with exports := es } desc kb =
        IxCC.AiurBackend.ParamsEntry.firEncBytesPair P desc kb :=
      congrArg
        (fun b => IxCC.Fir.Val.ctor (IxCC.AiurBackend.ParamsEntry.ctorInfoAt P desc.bytesPair.idxMk)
          [IxCC.AiurBackend.ParamsEntry.firEncDigestVal P desc kb.1, b])
        (firEncBytes_withExports_cc P es desc kb.2)
    exact congrArg₂
      (fun hd tl => IxCC.Fir.Val.ctor (IxCC.AiurBackend.ParamsEntry.ctorInfoAt P desc.bytesList.idxCons) [hd, tl])
      hhd ih

private theorem firEncTagsList_withExports_cc (P : Program) (es : List FunId)
    (desc : ParamsDesc) (xs : List (DigestWords × Nat)) :
    IxCC.AiurBackend.ParamsEntry.firEncTagsList { P with exports := es } desc xs =
      IxCC.AiurBackend.ParamsEntry.firEncTagsList P desc xs := by
  induction xs with
  | nil => rfl
  | cons kt _ ih =>
    exact congrArg
      (fun tl => IxCC.Fir.Val.ctor (IxCC.AiurBackend.ParamsEntry.ctorInfoAt P desc.tagsList.idxCons)
        [IxCC.AiurBackend.ParamsEntry.firEncTagsPair P desc kt, tl]) ih

private theorem firEncParams_withExports_cc (P : Program) (es : List FunId)
    (desc : ParamsDesc) (p : IxCC.AiurBackend.ParamsEntry.VerifyParams) :
    IxCC.AiurBackend.ParamsEntry.firEncParams { P with exports := es } desc p =
      IxCC.AiurBackend.ParamsEntry.firEncParams P desc p := by
  change IxCC.Fir.Val.ctor (IxCC.AiurBackend.ParamsEntry.ctorInfoAt P desc.params.idxMk) _ =
    IxCC.Fir.Val.ctor (IxCC.AiurBackend.ParamsEntry.ctorInfoAt P desc.params.idxMk) _
  congr 1
  simp only [firEncBytes_withExports_cc, firEncBytesList_withExports_cc, firEncTagsList_withExports_cc]

/-- **Concrete `VSet.{u}` Unfused Alias-Wrapper Soundness (`ixvmC_sound_alias_VSet`, `A2d-4`):**
matches the `--certified-build` unfused `"IxVM::verify_claim"` alias entrypoint lowering on
`{ P4 with exports := exportsLow }` (zero `SetTheory` parameter remaining). -/
theorem ixvmC_sound_alias_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {exportsLow : List FunId}
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld { P4 with exports := exportsLow } cert sched lp bigPlan
      prepared.environment.source.world (bindings.map Prod.fst))
    (hbc : bigCoreProgram { P4 with exports := exportsLow } cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name paramsEntryParamNames
      (.call (qualified entryName) (some []) (paramsEntryParamNames.map .var)))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches { P4 with exports := exportsLow } cert root = true)
    (hclean : paramsBigRepClean { P4 with exports := exportsLow } cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { P4 with exports := exportsLow } cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative { P4 with exports := exportsLow } cert bigPlan
        prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  let P4Low : Program := { P4 with exports := exportsLow }
  obtain ⟨value, heap, hevalBnd, hrep, hcells, hromValid⟩ :=
    IxCC.AiurBackend.BigNatChainBridge.prepared_depth_grouped_activated_heap_sound_bounded_cells
      prepared compiled physical certified bits groupPlan activated selected valid signed rooted
      outside hrows Aiur.Optimized.Depth.goldilocks_characteristic checked arguments decoded
  have hvalUnit : value = .tuple [] := IxCC.AiurBackend.IxVMCertChain.represents_tuple_nil_eq hrep
  subst hvalUnit
  obtain ⟨dAlias, hltAlias, evEntry⟩ :=
    IxCC.AiurBackend.IxVMCertChain.evalFnN_alias_step
      (by decide : paramsEntryParamNames.Nodup) hAlias
      (IxCC.AiurBackend.Backward.EvalFnN.ofEvalFnBounded hevalBnd)
  have hcap : ∀ (dId : Nat) (v : IxCC.Fir.Val) (w : Aiur.SourceValue G),
      (IxCC.AiurBackend.BigNatWholeProof.bigFast P4Low cert).isPtrData dId = true →
      IxCC.AiurBackend.BigNatWholeProof.BTVR P4Low cert bigPlan
        (IxCC.AiurBackend.BigNatWholeProof.bigFast P4Low cert) heap (.base (.data dId)) v w →
      IxCC.AiurBackend.BigNatWholeProof.firValCtorDepth v ≤
        IxCC.AiurBackend.BigNatChainBridge.romValDepthBound
          (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) :=
    fun _ _ _ hptr hbtvr =>
      IxCC.AiurBackend.BigNatChainBridge.btvr_firValCtorDepth_le_romValDepthBound hromValid hcells hptr hbtvr
  obtain ⟨p, d, _, _, dRoot, hlt, hds, hdLt, hKeys, hHints, hPRel, evRoot⟩ :=
    IxCC.AiurBackend.ParamsEntry.paramsEntry_eval_root_N hix hreaders hentry
      (IxCC.AiurBackend.Backward.EvalFnN.mono (Nat.le_of_lt hltAlias) evEntry)
  have hStep : ∃ k : Nat,
      k ≤ ixvmGroupedClockBound compiled rom rows.length bindSlope bindSlack ptrSlope ptrSlack ∧
      IxCC.Fir.run P4Low k root
        (IxCC.AiurBackend.ParamsEntry.firEncParams P4Low desc p ::
          IxCC.AiurBackend.ParamsEntry.firEncDigestArgs d) =
        .ok (.lit (.nat 1)) := by
    cases hemp : bigPlan.isEmpty with
    | false =>
      obtain ⟨hbtvrs, hvalsOk, hRetEq, hRetFn⟩ :=
        IxCC.AiurBackend.IxVMCertChain.paramsAndDigest_to_btvrs_valsOk (P := P4Low)
          hfun hdesc hclean hKeys hHints hPRel hdLt
      obtain ⟨k, v, hk, hrun4, hbtvr⟩ :=
        IxCC.AiurBackend.BigNatChainBridge.typed_backward_sound_big_bound_nonempty_relative
          IxCC.AiurBackend.TypedGadgets.fieldCompatible64_goldilocks lw hemp hbc hbud hcap
          (hBound hemp) hfun hsz (Aiur.Heap.Extends.refl heap) hbtvrs hvalsOk evRoot
      rw [hRetEq] at hbtvr
      have hv1 : v = .lit (.nat 1) :=
        IxCC.AiurBackend.IxVMCertChain.btvr_fieldNat_eq_one
          IxCC.AiurBackend.TypedGadgets.fieldCompatible64_goldilocks hRetFn hbtvr
      subst hv1
      have hmul : (bindSlope + 1) * (dRoot + 1) ≤
          (bindSlope + 1) * IxCC.AiurBackend.BigNatChainBridge.groupedCircuitDepth compiled rows.length :=
        Nat.mul_le_mul_left (bindSlope + 1) hlt
      exact ⟨k, by unfold ixvmGroupedClockBound; omega, hrun4⟩
    | true =>
      have hbindNil : bindings = [] := hEmpty hemp
      subst hbindNil
      obtain ⟨htvrs, hvalsOk, hRetFn⟩ :=
        IxCC.AiurBackend.ParamsEntry.paramsAndDigest_to_tvrs_valsOk (P := P4Low)
          hfun hdesc hKeys hHints hPRel hdLt
      have hcore := IxCC.AiurBackend.BigNatWholeProof.coreProgram_of_bigCoreProgram_empty (P := P4Low) hbc hemp
      obtain ⟨k, v, hk, hrun4, htvr⟩ :=
        IxCC.AiurBackend.TypedBackward.typed_backward_sound_bounded
          IxCC.AiurBackend.TypedGadgets.fieldCompatible64_goldilocks
          (lw.toTypedLoweredWorld hemp) hcore hfun hsz
          (IxCC.AiurBackend.BigNatChainBridge.bigPtrEqClockBudgetRelative_to_ptrEqClockBudget hbc hemp hbud hcap)
          htvrs hvalsOk evRoot
      have hv1 : v = .lit (.nat 1) :=
        IxCC.AiurBackend.IxVMCertChain.tvr_fieldNat_eq_one_cc
          IxCC.AiurBackend.TypedGadgets.fieldCompatible64_goldilocks hRetFn htvr
      subst hv1
      have hdLe : IxCC.AiurBackend.BigNatChainBridge.groupedCircuitDepth compiled rows.length ≤
          (bindSlope + 1) * IxCC.AiurBackend.BigNatChainBridge.groupedCircuitDepth compiled rows.length :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos bindSlope)
      have hmaxR : ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound
            (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) + ptrSlack ≤
          Nat.max bindSlack (ptrSlope * IxCC.AiurBackend.BigNatChainBridge.romValDepthBound
            (IxCC.AiurBackend.BigNatChainBridge.decodedTraceROM compiled rom) + ptrSlack) :=
        Nat.le_max_right _ _
      exact ⟨k, by unfold ixvmGroupedClockBound; omega, hrun4⟩
  obtain ⟨k, hk, hrun4Low⟩ := hStep
  have hrun4 : IxCC.Fir.run P4 k root
      (IxCC.AiurBackend.ParamsEntry.firEncParams P4 desc p ::
        IxCC.AiurBackend.ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1)) := by
    dsimp only [P4Low] at hrun4Low
    rw [firRun_withExports_cc P4 exportsLow, firEncParams_withExports_cc P4 exportsLow] at hrun4Low
    exact hrun4Low
  have hkMin : k ≤ minFuel := hk.trans hfuel
  have heval4 : IxCC.Fir.evalCall P4 k root
      (IxCC.AiurBackend.ParamsEntry.firEncParams P4 desc p ::
        IxCC.AiurBackend.ParamsEntry.firEncDigestArgs d) =
      .ok (.lit (.nat 1)) := by
    rwa [IxCC.Fir.run_eq] at hrun4
  obtain ⟨v0, h0, hrel⟩ := IxCC.AiurBackend.FirPassCompose.evalCall_firChain hc hkMin hplan hexp0 heval4
  have hv01 : v0 = .lit (.nat 1) := IxCC.AiurBackend.DeadFieldErase.ValRel.eq_of_lit hrel
  subst hv01
  obtain ⟨hdEq, hdLt'⟩ := IxCC.AiurBackend.IxVMCertChain.digestWords_eq_goldilocks hds hdLt
  subst hdEq
  have hrunFront : IxCC.Fir.run front.fir k root
      (IxCC.AiurBackend.ParamsEntry.firEncParams P4 desc p ::
        IxCC.AiurBackend.ParamsEntry.firEncDigestArgs (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)) =
      .ok (.lit (.nat 1)) := by
    rw [hP0, IxCC.Fir.run_eq]
    exact h0
  have hv := IxCC.AiurBackend.IxVMCertChain.verify_eq_one_of_fir_run_one
    hFront hsrc hexpFront hCD3 hKeys hHints hdLt' hrunFront
  exact ⟨p, IxCC.AiurBackend.IxVMCertChain.ixvmKernelConclusion_of_verify_eq_one.{u + 1}
    VSet.{u} hdLt' hKeys hHints hv⟩

/-- **Run-Hashed `p`-Tied Certified Unfused Alias-Wrapper `no-False` Corollary (`ixvmC_alias_check_no_False_VSet`,
`VSet.{u}`, ALL check validators `3, 4, 10, 11`, closing `A2d-1` + `A2d-2` + `A2d-3` + `A2d-4`):**
directly matches the `--certified-build` unfused `"IxVM::verify_claim"` alias entrypoint lowering on
`{ P4 with exports := exportsLow }`, ties `p` via `IxVMKernelConclusion`, and concludes strictly
run-hashed `ByteArray` collisions or run-authenticated `ModelAdviceRemapsAddr` (ready for
`Translate/PureVerifyBridge.lean`'s `h10_ixvmC_check_no_False_VSet_of_certifiedCutover` and
`ClosureManifest` pinning). -/
theorem ixvmC_alias_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {exportsLow : List FunId}
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld { P4 with exports := exportsLow } cert sched lp bigPlan
      prepared.environment.source.world (bindings.map Prod.fst))
    (hbc : bigCoreProgram { P4 with exports := exportsLow } cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name paramsEntryParamNames
      (.call (qualified entryName) (some []) (paramsEntryParamNames.map .var)))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches { P4 with exports := exportsLow } cert root = true)
    (hclean : paramsBigRepClean { P4 with exports := exportsLow } cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { P4 with exports := exportsLow } cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative { P4 with exports := exportsLow } cert bigPlan
        prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let p' := toPureVerifyParams p
      let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
      PartitionGlue.ParamsByteListOk p' ∧
      IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
      (ClaimBytesCollision p' refClaim ∨
       RoleTableBytesCollision p'
         (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       ConstBytesCollision p' refConstBytes) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_alias_VSet hΩ hc prepared lw hbc hix compiled physical certified
    bits groupPlan activated selected hAlias hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded hbud
    hBound hEmpty hfuel
  exact ⟨p, paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1, hConc.2.2.2.2.2.1, hConc,
    ixvmC_conclusion_check_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC
      hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Run-Hashed `p`-Tied Certified Unfused Alias-Wrapper `CheckEnv` `no-False` Corollary
(`ixvmC_alias_checkEnv_no_False_VSet`, `VSet.{u}`, ALL check validators `3, 4, 10, 11`,
arbitrary `p.advice`, zero `ModelAdviceRemapsAddr`, zero `∀ p` quantifier):**
ties `p` directly to the accepted trace (`ParamsByteListOk p'`, `verify p' d = 1`,
`b2m16PureAddr64 p'.claim = d`, `IxVMKernelConclusion`) and whenever `refConstBytes` lies in the
authenticated `CheckEnv` seed tree of `p'`, forces a pure 3-way run-hashed BLAKE3 collision. -/
theorem ixvmC_alias_checkEnv_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : IxCC.AiurBackend.FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {exportsLow : List FunId}
    {cert : ShapeCert} {sched : CircuitSchedule}
    {lp : LoweredProgram} {bigPlan : BigNatPlan}
    {bindings : List (FunId × String)}
    {moduleProg : Aiur.Modules.Program G}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : BigLoweredWorld { P4 with exports := exportsLow } cert sched lp bigPlan
      prepared.environment.source.world (bindings.map Prod.fst))
    (hbc : bigCoreProgram { P4 with exports := exportsLow } cert bigPlan = true)
    (hix : IxVMIOWorld prepared.environment.source.world)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external entryName : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    (hAlias : WorldHasFn prepared.environment.source.world entry.resolved.name paramsEntryParamNames
      (.call (qualified entryName) (some []) (paramsEntryParamNames.map .var)))
    {root : FunId} {fd : Fun} (hfun : P4.fun? root = some fd) (hsz : root < P4.size)
    (hplan : fuelPlan.get? root = none) (hexp0 : root ∈ P0.exports)
    (desc : ParamsDesc) (hdesc : desc.matches { P4 with exports := exportsLow } cert root = true)
    (hclean : paramsBigRepClean { P4 with exports := exportsLow } cert bigPlan desc root = true)
    (hentry : WorldHasFn prepared.environment.source.world (qualified entryName)
      paramsEntryParamNames (IxCC.AiurBackend.Lower.qualifyExprF G (paramsEntryBody desc (funName root))))
    (hreaders : ParamsReadersWorld prepared.environment.source.world desc)
    {recheckCfg : IxCC.Recheck.Config} {Psrc : IxCC.Src.Program} {recheckCert : IxCC.Recheck.Cert}
    {front : IxCC.Recheck.FrontFir} {rootIdx : Nat}
    {rootAddr : IxCC.Ixon.Address} {srcRoot : IxCC.Src.CId}
    (hFront : IxCC.Recheck.runFir recheckCfg Psrc recheckCert = .ok front)
    (hP0 : front.fir = P0)
    (hsrc : front.src.roots[rootIdx]? = some (rootAddr, srcRoot))
    (hexpFront : front.fir.exports[rootIdx]? = some root)
    (hCD3 : CD3RootAgreement recheckCfg Psrc recheckCert front rootIdx srcRoot desc P4)
    {rom : Aiur.WidthROM G} (valid : rom.Valid)
    {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : G}
    {wires : List (Aiur.WireValue G)} {output : Aiur.WireValue G}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {rootMsg : Aiur.Circuit.Message G}
    (rooted : Aiur.Optimized.Depth.erase cfg rootMsg =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : rootMsg.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow G)}
    {bindSlope bindSlack ptrSlope ptrSlack : Nat}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) rootMsg rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative { P4 with exports := exportsLow } cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative { P4 with exports := exportsLow } cert bigPlan
        prepared.environment.source.world g chip bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : Addr64}
    (hRef : WireLift.addr64OfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.addr64OfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      let p' := toPureVerifyParams p
      let d := goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15
      PartitionGlue.ParamsByteListOk p' ∧
      IxCCAiur.IxVM.verify p' d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1 ∧
      IxCCAiur.IxVM.b2m16PureAddr64 p'.claim = d ∧
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p d ∧
      ((∀ seeds,
          AuthATreeIn p'
            (parseAddr64 (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
            seeds →
          WireLift.addr64OfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds) →
       ClaimBytesCollision p' refClaim ∨
       RoleTableBytesCollision p'
         (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
         refRoleBytes ∨
       ConstBytesCollision p' refConstBytes) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_alias_VSet hΩ hc prepared lw hbc hix compiled physical certified
    bits groupPlan activated selected hAlias hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded hbud
    hBound hEmpty hfuel
  exact ⟨p, paramsByteListOk_toPureVerifyParams p, hConc.2.2.2.2.1, hConc.2.2.2.2.2.1, hConc,
    fun hSeedMem =>
      ixvmC_conclusion_checkEnv_no_False_anyAdvice_VSet hΩ hRef hConc hKind hSC
        hRoleHash hRoleParse hSeedMem hFalseConst⟩

/-! ## Section 4: Mechanical Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_selfContained_semantic_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_selfContained_semantic_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_no_False_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_no_False_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_seeds_inhabited_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_seeds_inhabited_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_seeds_inhabited_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_seeds_inhabited_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_check_composed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_check_composed_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_check_composed_runHashed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_check_composed_runHashed_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_checkEnv_composed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_checkEnv_composed_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_eval_composed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_eval_composed_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_v10_11_selfContained_semantic_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_v10_11_selfContained_semantic_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_v10_11_selfContained_semantic_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_v10_11_selfContained_semantic_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_axiomsTree_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_axiomsTree_sound_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_axiomsTree_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_axiomsTree_sound_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_eval_axiomsTree_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_eval_axiomsTree_sound_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_noAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_check_no_False_noAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_of_compileAndReplayParCertified_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_of_compileAndReplayParCertified_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_certified_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_certified_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_inlineFuse_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_fused_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_fused_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_inlineFuse_except_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_inlineFuse_except_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_inlineFuse_except_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_inlineFuse_except_alias_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except_alias_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_inlineFuse_except_alias_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_inlineFuse_except_alias_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_alias_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_alias_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_check_no_False_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_check_no_False_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_checkEnv_no_False_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_checkEnv_no_False_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_checkEnv_composed_runHashed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_checkEnv_composed_runHashed_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_check_no_False_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_checkEnv_no_False_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_checkEnv_no_False_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_binding_and_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_binding_and_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_binding_and_checkEnv_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_binding_and_checkEnv_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_alias_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_alias_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_alias_checkEnv_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_alias_checkEnv_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_partition_glued_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_partition_glued_sound_VSet

/-! ## Section 3: Concrete `VSet.{u}` Single-Leaf Content-Fidelity Corollaries (`IxCCAiur.IxVM.Fidelity`) -/

/-- Concrete `VSet.{u}` self-contained single-leaf advice-free content-fidelity & `no-False`
corollary (re-exported cleanly alongside `ConsistencyCorollary`'s existing `VSet.{u}` suite). -/
theorem verify_leaf_fidelity_VSet
    (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d : Addr64} {r : ConditionalSound.LeafRunSpec}
    (hver : IxCCAiur.IxVM.verify p d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = 1)
    (hRun : Fidelity.leafRun? p.index d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
      d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r)
    (hNoAsmSteps : ∀ cis, ClaimVerify.InterleavedStep.assumed cis ∉ r.steps)
    (hPrim : r.fin.prim = PrimEnable.none) :
    letI := VSet.setTheoryOfOmegaUniverses hΩ
    IxCCAiur.IxVM.b2m16PureAddr64 p.claim = d ∧
    (∀ k, Ix.Kernel.finalFind? r.fin.trie k = r.env.find? k) ∧
    (∀ a ∈ r.seeds, Fidelity.LeafSeedStored r a) ∧
    Fidelity.OwnedPublicFidelity r ∧
    EnvModelT VSet.{u} .verified r.env ∧
    Nonempty (Ix.Kernel.Model VSet.{u} r.env) ∧
    (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
    (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const emptyName [] → False) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hHash, hFind, hSeeds, hFid, _, hMT, hM, ⟨hNF, hNE⟩, _, _, _, _, _⟩ :=
    Fidelity.verify_leaf_fidelity_selfContained_VSet hΩ hver hRun hNoAsmSteps hPrim
  exact ⟨hHash, hFind, hSeeds, hFid, hMT, hM, hNF, hNE⟩

/-- Compiled-circuit `IxVMKernelConclusion` concrete `VSet.{u}` advice-free content-fidelity &
`no-False` corollary: upgrades any compiled-circuit `IxVMKernelConclusion` on a self-contained
kernel claim to full `OwnedPublicFidelity`, `VSet.{u}` model soundness, consistency, and
`no-False` / `no-Empty` / `no-alias-False` (for arbitrary retired `p.advice`). -/
theorem ixvmC_conclusion_fidelity_VSet
    (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d : Addr64}
    {r : ConditionalSound.LeafRunSpec}
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p d)
    (hRun : Fidelity.leafRun? (toPureVerifyParams p).index
      d.lo.w0 d.lo.w1 d.lo.w2 d.lo.w3 d.lo.w4 d.lo.w5 d.lo.w6 d.lo.w7
        d.hi.w0 d.hi.w1 d.hi.w2 d.hi.w3 d.hi.w4 d.hi.w5 d.hi.w6 d.hi.w7 = some r)
    (hNoAsmSteps : ∀ cis, ClaimVerify.InterleavedStep.assumed cis ∉ r.steps)
    (hPrim : r.fin.prim = PrimEnable.none) :
    letI := VSet.setTheoryOfOmegaUniverses hΩ
    IxCCAiur.IxVM.b2m16PureAddr64 (toPureVerifyParams p).claim = d ∧
    (∀ k, Ix.Kernel.finalFind? r.fin.trie k = r.env.find? k) ∧
    (∀ a ∈ r.seeds, Fidelity.LeafSeedStored r a) ∧
    Fidelity.OwnedPublicFidelity r ∧
    EnvModelT VSet.{u} .verified r.env ∧
    Nonempty (Ix.Kernel.Model VSet.{u} r.env) ∧
    (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const falseName [] → False) ∧
    (∀ ci ∈ r.env.consts, ci.toConstantVal.type = .const emptyName [] → False) ∧
    (∀ pName cvP hint ciT,
      r.env.find? pName = some (.defnInfo cvP (.const falseName []) hint) →
      cvP.levelParams = [] →
      ciT ∈ r.env.consts →
      ciT.toConstantVal.type = .const pName [] → False) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  have hver := hConc.2.2.2.2.1
  obtain ⟨hHash, hFind, hSeeds, hFid, _, hMT, hM, _, _, _, _, _, _⟩ :=
    Fidelity.verify_leaf_fidelity_selfContained_VSet hΩ hver hRun hNoAsmSteps hPrim
  obtain ⟨hNF, hNE, hNA⟩ :=
    Fidelity.verify_leaf_fidelity_no_False_VSet hΩ hver hRun hNoAsmSteps hPrim
  exact ⟨hHash, hFind, hSeeds, hFid, hMT, hM, hNF, hNE, hNA⟩

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_leaf_fidelity_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_leaf_fidelity_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_fidelity_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_fidelity_VSet

end IxCCAiur.IxVM.ConsistencyCorollary
