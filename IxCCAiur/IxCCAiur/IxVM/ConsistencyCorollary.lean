import IxCCAiur.IxVM.VerifySemantics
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
1. **Section 1 — Pure `IxCCAiur.IxVM.verify` Concrete `VSet.{u}` Corollaries (Legacy `ClosureManifest`-Compatible Signatures):**
   - `verify_selfContained_semantic_VSet`, `verify_check_seeds_inhabited_VSet`,
     `verify_checkEnv_seeds_inhabited_VSet`, `verify_binding_and_{check,checkEnv,eval}_composed_VSet`,
     and legacy `Blake3CollisionAt` signatures (retained unchanged for `ClosureManifest` compatibility;
     superseded for non-vacuous byte-array collision escapes by Section 3).
2. **Section 2 — Compiled-Circuit `IxVMCertChain` Concrete `VSet.{u}` Corollaries (`ClosureManifest`-Pinned Roots):**
   - `ixvmC_sound_VSet`, `ixvmC_sound_of_compileAndReplayParCertified_VSet`,
     `ixvmC_sound_inlineFuse_VSet`, `ixvmC_sound_inlineFuse_except_VSet`,
     `ixvmC_partition_glued_sound_VSet`, plus legacy `ClosureManifest`-pinned
     `ixvmC_*_check_no_False_VSet` signatures (superseded by the non-vacuous byte-array Section 3
     corollaries below).
3. **Section 3 — Non-Vacuous Byte-Array `VSet.{u}` Corollaries (Validators `3, 4, 10, 11`, Axioms Trees, `_except_alias`, Closing `§3.5`, `A2c-1`, `A2c-2`, `A2c-3`, `A2c-5`, `N4`):**
   - Validators `10` & `11` (`Ix.DynamicLink.deEvalAssumedClaim` + `eval_root`) and axioms-tree
     non-installation on `VSet.{u}`:
     `verify_check_v10_11_selfContained_semantic_VSet`,
     `verify_checkEnv_v10_11_selfContained_semantic_VSet`,
     `verify_check_axiomsTree_sound_VSet`, `verify_checkEnv_axiomsTree_sound_VSet`.
   - Non-vacuous byte-array `verify` corollaries under `PartitionGlue.ParamsByteListOk` (zero
     `Blake3CollisionAt` `ByteList` vacuity, zero `∀ rt`, zero `∀ mk`, zero `∀ blobs`):
     `verify_check_no_False_genuine_VSet`, `verify_check_no_False_genuine_anyAdvice_VSet`,
     `verify_checkEnv_no_False_genuine_VSet`, `verify_binding_and_check_composed_genuine_VSet`.
   - Compiled-circuit `IxVMCertChain` non-vacuous byte-array `VSet.{u}` corollaries
     (discharging `ParamsByteListOk` automatically via `paramsByteListOk_toPureVerifyParams`,
     covering ALL check validators `3, 4, 10, 11` and including the `"IxVM::verify_claim"`
     `--params-entry` alias wrapper):
     `ixvmC_sound_inlineFuse_except_alias_VSet`,
     `ixvmC_conclusion_check_no_False_genuine_VSet`,
     `ixvmC_sound_check_no_False_genuine_VSet`,
     `ixvmC_certified_check_no_False_genuine_VSet`,
     `ixvmC_fused_check_no_False_genuine_VSet`,
     `ixvmC_inlineFuse_except_check_no_False_genuine_VSet`, and
     `ixvmC_inlineFuse_except_alias_check_no_False_genuine_VSet`.

## Scope & Honest Foundations Note (`E1b-5`, `A2c-7`)
- `Ix.Kernel.VSet.OmegaUniverses.{u}` (`IxCK/Kernel/SetTheory/FiniteChain.lean`) is an explicit
  pure-Lean set-theoretic assumption postulating an ω-chain of Grothendieck universes
  (`IsTGUniverse`) inside Aczel's `VSet.{u}` (unprovable unconditionally inside Lean by Gödel's
  second incompleteness theorem; every finite prefix `FiniteSetTheory n` is unconditionally
  inhabited in Lean's universe hierarchy via `VSet.finiteSetTheory0` .. `VSet.finiteSetTheory4`).
  This module does NOT claim a formally proved equivalence between `VSet.OmegaUniverses` and
  Carneiro's Mathlib `OmegaInaccessibles` predicate or Lean's exact consistency strength.
- Remaining non-certified boundaries outside the Lean proof chain remain unchanged: Rust
  Multi-STARK/FRI/LogUp cryptographic soundness, `aiur⟦⟧` DSL elaboration, Rust vs pure-Lean
  BLAKE3 (`@[implemented_by]`), and the explicit compiler/circuit hypotheses of `ixvmC_sound*`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`.
Every headline theorem depends strictly on `[propext, Classical.choice, Quot.sound]`. -/

set_option autoImplicit false

namespace IxCCAiur.IxVM.ConsistencyCorollary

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
  (G toPureVerifyParams paramsByteListOk_toPureVerifyParams CollidesWith goldilocksDigestWords
   paramsBigRepClean CD3RootAgreement IxVMKernelConclusion ixvmGroupedClockBound
   ixvmInlineFuseClockBound ixvmC_sound ixvmC_sound_of_compileAndReplayParCertified
   compiledOfCertified ixvmC_sound_inlineFuse ixvmC_sound_inlineFuse_except
   ixvmC_sound_inlineFuse_except_alias ixvmC_sound_consumer_ref_of_conclusion
   ixvmC_partition_glued_sound isIxVMIOQName)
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
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind :
      let hdr := parseClaimHeader p.claim
      hdr.kind = .eval ∨ hdr.kind = .check ∨ hdr.kind = .checkEnv ∨ hdr.kind = .binding)
    (hSC : ClaimBytesSelfContained p.claim) :
    @VerifySelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact verify_selfContained_semantic.{u + 1} VSet.{u} h hKind
    (claimStoreFrontier_eq_none_of_claimBytes hSC)

/-- **Concrete `VSet.{u}` Byte-Tied `Check` `no-False` Corollary (`§3.6` + `§3.2`, arbitrary `p.advice`):**
under `VSet.OmegaUniverses.{u}` (zero `SetTheory` parameter remaining), if `IxCCAiur.IxVM.verify`
accepts a self-contained `Check` claim targeting raw singleton bytes `raw` (non-reserved key,
declaring type `False`), then `Blake3CollisionAt raw`. -/
theorem verify_check_no_False_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {raw : ByteList} {pc : ParsedWConst}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim)
    (hRawHash : blake3PureWords raw =
      (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt mk blobs hintTag d₀ pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      ModelKeysOnlyAux mk →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPreWith rt mk (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    Blake3CollisionAt raw :=
  @verify_check_no_False_bytes_anyAdvice.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 raw pc h hKind hSC hRawHash hParse hSing hNotRes hTypeFalse

/-- **Concrete `VSet.{u}` Byte-Tied `Check` `no-False` Corollary (`§3.6` + `§3.2`, plain `wSingletonToDeclPre`):**
under `VSet.OmegaUniverses.{u}` (zero `SetTheory` parameter remaining), if `IxCCAiur.IxVM.verify`
accepts a self-contained `Check` claim (`p.advice = []`) targeting raw singleton bytes `raw`
(non-reserved key, declaring type `False`), then `Blake3CollisionAt raw`. -/
theorem verify_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {raw : ByteList} {pc : ParsedWConst}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim)
    (hNoAdv : p.advice = [])
    (hRawHash : blake3PureWords raw =
      (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt blobs hintTag d₀ pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPre rt (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    Blake3CollisionAt raw :=
  @verify_check_no_False_bytes.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 raw pc h hKind hSC hNoAdv hRawHash hParse hSing hNotRes hTypeFalse

/-- **Concrete `VSet.{u}` Byte-Tied `CheckEnv` `no-False` Corollary (`§3.6` + `§3.2`):**
under `VSet.OmegaUniverses.{u}` (zero `SetTheory` parameter remaining), if `IxCCAiur.IxVM.verify`
accepts a self-contained `CheckEnv` claim (`p.advice = []`) whose seed tree includes `raw`
(non-reserved singleton declaring type `False`), then `Blake3CollisionAt raw`. -/
theorem verify_checkEnv_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {raw : ByteList} {pc : ParsedWConst}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim)
    (hNoAdv : p.advice = [])
    (hSeedMem : ∀ seeds,
      AuthATreeIn p (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr seeds →
      blake3PureWords raw ∈ seeds)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt blobs hintTag d₀ pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPre rt (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    Blake3CollisionAt raw :=
  @verify_checkEnv_no_False_bytes.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 raw pc h hKind hSC hNoAdv hSeedMem hParse hSing hNotRes hTypeFalse

/-- **Concrete `VSet.{u}` `Check` `SeedsInhabited` Corollary (`§3.6` + `§3.2`):**
under `VSet.OmegaUniverses.{u}`, every accepted self-contained `Check` claim admits a concrete
`Ix.Kernel.Model VSet.{u} env`, `Ix.Kernel.Consistent env`, and `SeedAllInhabited` on `VSet.{u}`. -/
theorem verify_check_seeds_inhabited_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      (p.advice = [] → st.modelKeys = .empty) ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      @SeedAllInhabited.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) rt p st env
        (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr :=
  @verify_check_seeds_inhabited.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 h hKind hSC

/-- **Concrete `VSet.{u}` `CheckEnv` `SeedsInhabited` Corollary (`§3.6` + `§3.2`):**
under `VSet.OmegaUniverses.{u}`, every accepted self-contained `CheckEnv` claim admits a concrete
`Ix.Kernel.Model VSet.{u} env`, `Ix.Kernel.Consistent env`, and `SeedAllInhabited` on `VSet.{u}`
for EVERY leaf `a ∈ seeds`. -/
theorem verify_checkEnv_seeds_inhabited_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim) :
    ∃ (rt : WRoleTable) (st : LoadedEnv) (seeds : List DigestWords) (env : Env .anon),
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt ∧
      AuthATreeIn p (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr seeds ∧
      seeds ≠ [] ∧
      LoadedEnvInv p.index st ∧
      BlobTrieAuthIn p st.blobs ∧
      (p.advice = [] → st.modelKeys = .empty) ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      (∀ a ∈ seeds, @SeedAllInhabited.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) rt p st env a) :=
  @verify_checkEnv_seeds_inhabited.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 h hKind hSC

/-- **Concrete `VSet.{u}` Byte-Tied Alias-`False` Refutation (`def P : Prop := False; t : P`, `§3.6` + `§3.2`):**
under `VSet.OmegaUniverses.{u}` (zero `SetTheory` parameter remaining), an accepted self-contained
`CheckEnv` claim (`p.advice = []`) whose seed tree contains both a zero-level safe non-projection
definition `P := False` (`rawP`) and a singleton constant `t : P` (`rawT`) yields
`Blake3CollisionAt rawP ∨ Blake3CollisionAt rawT`. -/
theorem verify_checkEnv_no_alias_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {rawP rawT : ByteList} {pcP pcT : ParsedWConst} {wdP : WDef}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim)
    (hNoAdv : p.advice = [])
    (hSeedsMem : ∀ seeds,
      AuthATreeIn p (parseAddrWords (parseClaimContext (parseClaimHeader p.claim).rest).rest).addr seeds →
      blake3PureWords rawP ∈ seeds ∧ blake3PureWords rawT ∈ seeds)
    (hParseP : parseWConstantWithRefs rawP = some pcP)
    (hInfoP : pcP.c.info = .defn wdP) (hKindP : wdP.kind = .defn) (hSafeP : wdP.safety = .safe)
    (hLvlsP : wdP.lvls = 0) (hNoProjP : wProjDefnTarget? pcP.c wdP = none)
    (hParseT : parseWConstantWithRefs rawT = some pcT)
    (hSingT : (∃ wd, pcT.c.info = .defn wd) ∨ (∃ a, pcT.c.info = .axio a))
    (hNotResP : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords rawP)) = false)
    (hNotResT : ∀ rt, AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords rawT)) = false)
    (hValP : ∀ rt blobs hintTag cv₀ val₀ hint pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPre rt (blake3PureWords rawP) pcP.c (hintOfTag hintTag) blobs =
        some (.defnDecl cv₀ val₀ hint, pre1) →
      val₀ = .const falseName [])
    (hTypeT : ∀ rt blobs hintTag d₀ pre1,
      AuthRoleTableIn p (parseClaimContext (parseClaimHeader p.claim).rest).bindingAddr rt →
      BlobTrieAuthIn p blobs →
      wSingletonToDeclPre rt (blake3PureWords rawT) pcT.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const (keyOfAddr rt (blake3PureWords rawP)) []
      | _ => False) :
    Blake3CollisionAt rawP ∨ Blake3CollisionAt rawT :=
  @verify_checkEnv_no_alias_False_bytes.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 rawP rawT pcP pcT wdP h hKind hSC hNoAdv hSeedsMem
    hParseP hInfoP hKindP hSafeP hLvlsP hNoProjP hParseT hSingT hNotResP hNotResT hValP hTypeT

/-- **Concrete `VSet.{u}` Binding + `Check` Composition (`§3.6` + `§3.4`):**
under `VSet.OmegaUniverses.{u}` (zero `SetTheory` parameter remaining), composes accepted
`Binding` and self-contained `Check` runs sharing `bindAddr` with unconditional native-op
transport across `EnvExt` and `EnvExtThmBlind` and concrete `VSet.{u}` models. -/
theorem verify_binding_and_check_composed_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .check)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let targetAddr := (parseAddrWords (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩ ∧
    @CheckSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩ ∧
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
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7
    hB hKindB hT hKindT hSC hBindEq

/-- **Concrete `VSet.{u}` Binding + `CheckEnv` Composition (`§3.6` + `§3.4`).** -/
theorem verify_binding_and_checkEnv_composed_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let rootAddr := (parseAddrWords (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩ ∧
    @CheckEnvSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩ ∧
    (RoleTableCollisionAt pB pT bindAddr ∨
      ∃ (rt : WRoleTable) (stB stT : LoadedEnv) (seeds : List DigestWords) (envB envT : Env .anon),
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
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7
    hB hKindB hT hKindT hSC hBindEq

/-- **Concrete `VSet.{u}` Binding + `Eval` Composition (`§3.6` + `§3.4`).** -/
theorem verify_binding_and_eval_composed_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .eval)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let pIn := parseAddrWords (parseClaimContext (parseClaimHeader pT.claim).rest).rest
    let pOut := parseAddrWords pIn.rest
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩ ∧
    @EvalSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩ ∧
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
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7
    hB hKindB hT hKindT hSC hBindEq

/-! ## Section 2: Compiled-Circuit `IxVMCertChain` Concrete `VSet.{u}` Corollaries -/

/-- **Consumer-Reference `no-False` Bridge on `IxVMKernelConclusion` (`VSet.{u}`, zero `SetTheory` parameter):**
given `hΩ : VSet.OmegaUniverses.{u}`, an accepted compiled-circuit conclusion `hConc` at
`goldilocksDigestWords d0..d7` matching `Address.blake3Pure refClaim`, where `refClaim` is a
self-contained `Check` claim targeting non-reserved singleton `raw` of type `False`, EITHER
`CollidesWith (toPureVerifyParams p) refClaim` (claim-bytes BLAKE3 collision) OR
`Blake3CollisionAt raw` (constant-bytes BLAKE3 collision). Works for arbitrary `p.advice`. -/
theorem ixvmC_conclusion_check_no_False_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : G}
    {refClaim : ByteArray} {raw : ByteList} {pc : ParsedWConst}
    (hRef : WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
      (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRawHash : blake3PureWords raw =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, AuthRoleTableIn (toPureVerifyParams p)
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr rt →
      reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt mk blobs hintTag d₀ pre1,
      AuthRoleTableIn (toPureVerifyParams p)
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr rt →
      ModelKeysOnlyAux mk →
      BlobTrieAuthIn (toPureVerifyParams p) blobs →
      wSingletonToDeclPreWith rt mk (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    CollidesWith (toPureVerifyParams p) refClaim ∨ Blake3CollisionAt raw := by
  have hRefRes :=
    @ixvmC_sound_consumer_ref_of_conclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p d0 d1 d2 d3 d4 d5 d6 d7 refClaim hRef hConc
  rcases hRefRes.2 with hCol | hClaimArrEq
  · exact Or.inl hCol
  · have hByteOk := hConc.2.2.2.1
    have hv := hConc.2.2.2.2.1
    have hClaimEq : (toPureVerifyParams p).claim = byteListOfByteArray refClaim := by
      rw [← hClaimArrEq, WireLift.byteListOfByteArray_ofByteList hByteOk]
    exact Or.inr (verify_check_no_False_anyAdvice_VSet (raw := raw) (pc := pc) hΩ hv
      (by rw [hClaimEq]; exact hKind)
      (by rw [hClaimEq]; exact hSC)
      (by rw [hClaimEq]; exact hRawHash)
      hParse hSing
      (by rw [hClaimEq]; exact hNotRes)
      (by rw [hClaimEq]; exact hTypeFalse))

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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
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
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound.{u + 1} VSet.{u} hc prepared lw hbc hix compiled physical certified bits
    groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded
    hbud hBound hEmpty hfuel

/-- **End-to-End Compiled-Circuit `no-False` Corollary on `VSet.{u}` (`§3.6` + `§3.2`, zero `SetTheory` parameter):**
from an accepted Goldilocks grouped depth-checked trace on `Address.blake3Pure refClaim`
targeting a non-reserved singleton `raw` of type `False`, under `VSet.OmegaUniverses.{u}`,
the trace-extracted witness `p` satisfies `CollidesWith (toPureVerifyParams p) refClaim ∨ Blake3CollisionAt raw`. -/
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim : ByteArray} {raw : ByteList} {pc : ParsedWConst}
    (hRef : WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRawHash : blake3PureWords raw =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt mk blobs hintTag d₀ pre1,
      ModelKeysOnlyAux mk →
      wSingletonToDeclPreWith rt mk (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      CollidesWith (toPureVerifyParams p) refClaim ∨ Blake3CollisionAt raw := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_VSet hΩ hc prepared lw hbc hix compiled physical certified bits
    groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded
    hbud hBound hEmpty hfuel
  exact ⟨p, ixvmC_conclusion_check_no_False_VSet hΩ hRef hConc hKind hSC hRawHash hParse hSing
    (fun rt _ => hNotRes rt) (fun rt mk blobs ht d₀ pre1 _ hmk _ hsing => hTypeFalse rt mk blobs ht d₀ pre1 hmk hsing)⟩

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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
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
          (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound_of_compileAndReplayParCertified.{u + 1} VSet.{u} hc prepared lw hbc hix hcomp
    physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc
    hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows
    checked arguments decoded hbud hBound hEmpty hfuel

/-- **Certified `compileAndReplayParCertified` `no-False` Corollary on `VSet.{u}` (`§3.6` + `§3.2`):**
zero `SetTheory` parameter remaining. -/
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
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
    {refClaim : ByteArray} {raw : ByteList} {pc : ParsedWConst}
    (hRef : WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRawHash : blake3PureWords raw =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt mk blobs hintTag d₀ pre1,
      ModelKeysOnlyAux mk →
      wSingletonToDeclPreWith rt mk (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      CollidesWith (toPureVerifyParams p) refClaim ∨ Blake3CollisionAt raw := by
  obtain ⟨_, _, p, hConc⟩ := ixvmC_sound_of_compileAndReplayParCertified_VSet hΩ hc prepared lw
    hbc hix hcomp physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0
    desc hdesc hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside
    hrows checked arguments decoded hbud hBound hEmpty hfuel
  exact ⟨p, ixvmC_conclusion_check_no_False_VSet hΩ hRef hConc hKind hSC hRawHash hParse hSing
    (fun rt _ => hNotRes rt) (fun rt mk blobs ht d₀ pre1 _ hmk _ hsing => hTypeFalse rt mk blobs ht d₀ pre1 hmk hsing)⟩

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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound_inlineFuse.{u + 1} VSet.{u} hc prepared hlow hbc hRunTier hRunSub hKp hix hdrv
    spec0 compiled physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0
    desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0 hsrc
    hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Fused `InlineFuse` End-to-End `no-False` Corollary on `VSet.{u}` (`§3.6` + `§3.2`):**
zero `SetTheory` parameter remaining. -/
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim : ByteArray} {raw : ByteList} {pc : ParsedWConst}
    (hRef : WireLift.digestWordsOfAddress (Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRawHash : blake3PureWords raw =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hParse : parseWConstantWithRefs raw = some pc)
    (hSing : (∃ wd, pc.c.info = .defn wd) ∨ (∃ a, pc.c.info = .axio a))
    (hNotRes : ∀ rt, reservedBasisNames.contains (keyOfAddr rt (blake3PureWords raw)) = false)
    (hTypeFalse : ∀ rt mk blobs hintTag d₀ pre1,
      ModelKeysOnlyAux mk →
      wSingletonToDeclPreWith rt mk (blake3PureWords raw) pc.c (hintOfTag hintTag) blobs = some (d₀, pre1) →
      match d₀ with
      | .defnDecl cv _ _ | .thmDecl cv _ | .opaqueDecl cv _ | .axiomDecl cv =>
        cv.type = .const falseName []
      | _ => False) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      CollidesWith (toPureVerifyParams p) refClaim ∨ Blake3CollisionAt raw := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_inlineFuse_VSet hΩ hc prepared hlow hbc hRunTier hRunSub hKp
    hix hdrv spec0 compiled physical certified bits groupPlan activated selected hname hfun hsz
    hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0
    hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel
  exact ⟨p, ixvmC_conclusion_check_no_False_VSet hΩ hRef hConc hKind hSC hRawHash hParse hSing
    (fun rt _ => hNotRes rt) (fun rt mk blobs ht d₀ pre1 _ hmk _ hsing => hTypeFalse rt mk blobs ht d₀ pre1 hmk hsing)⟩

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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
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
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hVal : (parseClaimHeader p.claim).validator = 10 ∨
            (parseClaimHeader p.claim).validator = 11)
    (hSC : ClaimBytesSelfContained p.claim) :
    @CheckEvalAssumedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ :=
  @verify_check_v10_11_selfContained_semantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 h hKind hVal hSC

/-- **Concrete `VSet.{u}` Validator `10`/`11` (`eval_root`) Self-Contained `CheckEnv` Semantic Soundness
(`§3.5` / `A2-F9` / `B1c-8`, zero `SetTheory` parameter remaining).** -/
theorem verify_checkEnv_v10_11_selfContained_semantic_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hVal : (parseClaimHeader p.claim).validator = 10 ∨
            (parseClaimHeader p.claim).validator = 11)
    (hSC : ClaimBytesSelfContained p.claim) :
    @CheckEnvEvalAssumedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      p ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ :=
  @verify_checkEnv_v10_11_selfContained_semantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 h hKind hVal hSC

/-- **Concrete `VSet.{u}` Axioms-Tree Non-Installation Theorem for `Check` (ALL validators `3, 4, 10, 11`,
`§3.5`, zero `SetTheory` parameter remaining).** -/
theorem verify_check_axiomsTree_sound_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .check)
    (hSC : ClaimBytesSelfContained p.claim)
    (hHasAx : (parseClaimContext (parseClaimHeader p.claim).rest).hasAxioms = true) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pTarget := parseAddrWords pCtx.rest
    ∃ (axLeaves : List DigestWords) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthATreeIn p pCtx.axiomsAddr axLeaves ∧
      AuthRoleTableIn p pCtx.bindingAddr rt ∧
      @EnvModelT.{u + 1} .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) .verified env ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      SeedStoredInEnv rt p env pTarget.addr ∧
      LoadedEnvInv p.index st ∧
      (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) :=
  @verify_check_axiomsTree_sound.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 h hKind hSC hHasAx

/-- **Concrete `VSet.{u}` Axioms-Tree Non-Installation Theorem for `CheckEnv` (ALL validators `3, 4, 10, 11`,
`§3.5`, zero `SetTheory` parameter remaining).** -/
theorem verify_checkEnv_axiomsTree_sound_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hKind : (parseClaimHeader p.claim).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained p.claim)
    (hHasAx : (parseClaimContext (parseClaimHeader p.claim).rest).hasAxioms = true) :
    let hdr := parseClaimHeader p.claim
    let pCtx := parseClaimContext hdr.rest
    let pRoot := parseAddrWords pCtx.rest
    ∃ (axLeaves seeds : List DigestWords) (rt : WRoleTable) (st : LoadedEnv) (env : Env .anon),
      AuthATreeIn p pCtx.axiomsAddr axLeaves ∧
      AuthATreeIn p pRoot.addr seeds ∧
      seeds ≠ [] ∧
      AuthRoleTableIn p pCtx.bindingAddr rt ∧
      @EnvModelT.{u + 1} .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) .verified env ∧
      Nonempty (@Ix.Kernel.Model .anon VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) env) ∧
      Ix.Kernel.Consistent env ∧
      (∀ a ∈ seeds, SeedStoredInEnv rt p env a) ∧
      LoadedEnvInv p.index st ∧
      (∀ cv, ConstantInfo.axiomInfo cv ∈ env.consts → AxiomPolicyInLoaded rt st cv) :=
  @verify_checkEnv_axiomsTree_sound.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 h hKind hSC hHasAx

/-- **Non-Vacuous Concrete `VSet.{u}` Consumer-Usable `Check` `no-False` Corollary (`p.advice = []`,
ALL check validators `3, 4, 10, 11`, closing `A2c-1` + `A2c-2` + `A2c-3` + `A2c-5` + `A2-F9` + `N4`):**
pure 3-way genuine `ByteArray` BLAKE3 collision disjunct with zero `∀ rt`, zero `∀ mk`, zero
`∀ blobs`, and zero `ByteList` collision vacuity. -/
theorem verify_check_no_False_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hNoAdv : p.advice = [])
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    GenuineBlake3CollisionAt refConstBytes :=
  @verify_check_no_False_genuine.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 refClaim refRoleBytes refConstBytes rt falseAddr
    h hPOk hNoAdv hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-- **Non-Vacuous Concrete `VSet.{u}` Consumer-Usable `Check` `no-False` Corollary (arbitrary
`p.advice`, ALL check validators `3, 4, 10, 11`).** -/
theorem verify_check_no_False_genuine_anyAdvice_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    GenuineBlake3CollisionAt refConstBytes ∨
    (p.advice ≠ [] ∧ ∃ st : LoadedEnv,
      LoadedEnvInv p.index st ∧ (addrModelLookup st.modelKeys falseAddr).isSome) :=
  @verify_check_no_False_genuine_anyAdvice.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 refClaim refRoleBytes refConstBytes rt falseAddr
    h hPOk hRef hKind hSC hRoleHash hRoleParse hConstHash hFalseConst

/-- **Non-Vacuous Concrete `VSet.{u}` Consumer-Usable `CheckEnv` `no-False` Corollary (`p.advice = []`,
ALL check validators `3, 4, 10, 11`).** -/
theorem verify_checkEnv_no_False_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : Nat}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (h : IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 = 1)
    (hPOk : PartitionGlue.ParamsByteListOk p)
    (hNoAdv : p.advice = [])
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .checkEnv)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hSeedMem : ∀ seeds,
      AuthATreeIn p
        (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr
        seeds →
      WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) ∈ seeds)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision p refClaim ∨
    RoleTableBytesCollision p
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    GenuineBlake3CollisionAt refConstBytes :=
  @verify_checkEnv_no_False_genuine.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    p d0 d1 d2 d3 d4 d5 d6 d7 refClaim refRoleBytes refConstBytes rt falseAddr
    h hPOk hNoAdv hRef hKind hSC hRoleHash hRoleParse hSeedMem hFalseConst

/-- **Non-Vacuous Concrete `VSet.{u}` Binding + `Check` Composition (`A2c-3`, genuine byte-array
`GenuineRoleTableCollisionAt`).** -/
theorem verify_binding_and_check_composed_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
    {pB pT : VerifyParams}
    {dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 : Nat}
    {dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 : Nat}
    (hBOk : PartitionGlue.ParamsByteListOk pB)
    (hTOk : PartitionGlue.ParamsByteListOk pT)
    (hB : IxCCAiur.IxVM.verify pB dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 = 1)
    (hKindB : (parseClaimHeader pB.claim).kind = .binding)
    (hT : IxCCAiur.IxVM.verify pT dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7 = 1)
    (hKindT : (parseClaimHeader pT.claim).kind = .check)
    (hSC : ClaimBytesSelfContained pT.claim)
    (hBindEq :
      (parseAddrWords (parseAddrWords (parseClaimHeader pB.claim).rest).rest).addr =
        (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr) :
    let bindAddr := (parseClaimContext (parseClaimHeader pT.claim).rest).bindingAddr
    let targetAddr := (parseAddrWords (parseClaimContext (parseClaimHeader pT.claim).rest).rest).addr
    @BindingSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pB ⟨dB0, dB1, dB2, dB3, dB4, dB5, dB6, dB7⟩ ∧
    @CheckSelfContainedSemantic.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
      pT ⟨dT0, dT1, dT2, dT3, dT4, dT5, dT6, dT7⟩ ∧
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
  @verify_binding_and_check_composed_genuine.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ)
    pB pT dB0 dB1 dB2 dB3 dB4 dB5 dB6 dB7 dT0 dT1 dT2 dT3 dT4 dT5 dT6 dT7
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
        (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7) := by
  let : Ix.Kernel.SetTheory VSet.{u} := VSet.setTheoryOfOmegaUniverses hΩ
  exact ixvmC_sound_inlineFuse_except_alias.{u + 1} VSet.{u} hc prepared hlow hbc hRunTier hRunSub
    hKp hix hskipIO hdrv spec0 compiled physical certified bits groupPlan activated selected hAlias
    hfun hsz hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel

/-- **Non-Vacuous Consumer-Usable `no-False` Bridge on `IxVMKernelConclusion` (`VSet.{u}`, ALL
check validators `3, 4, 10, 11`, closing `A2c-1` + `A2c-2` + `A2c-3` + `A2c-5` + `A2-F9` + `N4`):**
automatically discharges `PartitionGlue.ParamsByteListOk (toPureVerifyParams p)` via
`paramsByteListOk_toPureVerifyParams p`, eliminates ALL unsatisfiable `∀ rt`/`∀ mk`/`∀ blobs`
quantifiers, and narrows claim/role collisions strictly to `p.claim` and `p.roles` (`ByteArray`
equality, never `ByteList`). -/
theorem ixvmC_conclusion_check_no_False_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
    {p : IxCC.AiurBackend.ParamsEntry.VerifyParams} {d0 d1 d2 d3 d4 d5 d6 d7 : G}
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hConc : @IxVMKernelConclusion.{u + 1} VSet.{u} (VSet.setTheoryOfOmegaUniverses hΩ) p
      (goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7))
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
    RoleTableBytesCollision (toPureVerifyParams p)
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
      refRoleBytes ∨
    GenuineBlake3CollisionAt refConstBytes ∨
    (p.advice ≠ [] ∧ ∃ st : LoadedEnv,
      LoadedEnvInv (toPureVerifyParams p).index st ∧
      (addrModelLookup st.modelKeys falseAddr).isSome) := by
  rcases verify_check_no_False_genuine_anyAdvice_VSet hΩ hConc.2.2.2.2.1
      (paramsByteListOk_toPureVerifyParams p) hRef hKind hSC hRoleHash hRoleParse hConstHash
      hFalseConst with h1 | h2 | h3 | ⟨hNe, st, hInv, hAdv⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr ⟨fun hEmpty => hNe (by simp [toPureVerifyParams, hEmpty]), st, hInv, hAdv⟩))

/-- **Non-Vacuous End-to-End Compiled-Circuit `no-False` Corollary (`ixvmC_sound`, `VSet.{u}`,
ALL check validators `3, 4, 10, 11`, zero unsatisfiable hypotheses).** -/
theorem ixvmC_sound_check_no_False_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hbud : BigPtrEqClockBudgetRelative P4 cert sched bigPlan ptrSlope ptrSlack)
    (hBound : bigPlan.isEmpty = false → ∀ g chip, (g, chip) ∈ bindings →
      BigBoundSoundRelative P4 cert bigPlan prepared.environment.source.world g chip
        bindSlope bindSlack)
    (hEmpty : bigPlan.isEmpty = true → bindings = [])
    (hfuel : ixvmGroupedClockBound compiled rom rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
      RoleTableBytesCollision (toPureVerifyParams p)
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
        refRoleBytes ∨
      GenuineBlake3CollisionAt refConstBytes ∨
      (p.advice ≠ [] ∧ ∃ st : LoadedEnv,
        LoadedEnvInv (toPureVerifyParams p).index st ∧
        (addrModelLookup st.modelKeys falseAddr).isSome) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_VSet hΩ hc prepared lw hbc hix compiled physical certified bits
    groupPlan activated selected hname hfun hsz hplan hexp0 desc hdesc hclean hentry hreaders
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside hrows checked arguments decoded
    hbud hBound hEmpty hfuel
  exact ⟨p, ixvmC_conclusion_check_no_False_genuine_VSet hΩ hRef hConc hKind hSC
    hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Non-Vacuous Certified `compileAndReplayParCertified` `no-False` Corollary (`VSet.{u}`,
ALL check validators `3, 4, 10, 11`, zero unsatisfiable hypotheses).** -/
theorem ixvmC_certified_check_no_False_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      wires (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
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
    {rt : WRoleTable} {falseAddr : DigestWords}
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
      RoleTableBytesCollision (toPureVerifyParams p)
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
        refRoleBytes ∨
      GenuineBlake3CollisionAt refConstBytes ∨
      (p.advice ≠ [] ∧ ∃ st : LoadedEnv,
        LoadedEnvInv (toPureVerifyParams p).index st ∧
        (addrModelLookup st.modelKeys falseAddr).isSome) := by
  obtain ⟨_, _, p, hConc⟩ := ixvmC_sound_of_compileAndReplayParCertified_VSet hΩ hc prepared lw
    hbc hix hcomp physical certified bits groupPlan activated selected hname hfun hsz hplan hexp0
    desc hdesc hclean hentry hreaders hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside
    hrows checked arguments decoded hbud hBound hEmpty hfuel
  exact ⟨p, ixvmC_conclusion_check_no_False_genuine_VSet hΩ hRef hConc hKind hSC
    hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Non-Vacuous Fused `InlineFuse` `no-False` Corollary (`VSet.{u}`, ALL check validators
`3, 4, 10, 11`, zero unsatisfiable hypotheses).** -/
theorem ixvmC_fused_check_no_False_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
      RoleTableBytesCollision (toPureVerifyParams p)
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
        refRoleBytes ∨
      GenuineBlake3CollisionAt refConstBytes ∨
      (p.advice ≠ [] ∧ ∃ st : LoadedEnv,
        LoadedEnvInv (toPureVerifyParams p).index st ∧
        (addrModelLookup st.modelKeys falseAddr).isSome) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_inlineFuse_VSet hΩ hc prepared hlow hbc hRunTier hRunSub hKp
    hix hdrv spec0 compiled physical certified bits groupPlan activated selected hname hfun hsz
    hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty hFront hP0
    hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel
  exact ⟨p, ixvmC_conclusion_check_no_False_genuine_VSet hΩ hRef hConc hKind hSC
    hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Non-Vacuous Skip-Exempt Fused `InlineFuse` `no-False` Corollary (`VSet.{u}`, ALL check
validators `3, 4, 10, 11`, zero unsatisfiable hypotheses).** -/
theorem ixvmC_inlineFuse_except_check_no_False_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
      RoleTableBytesCollision (toPureVerifyParams p)
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
        refRoleBytes ∨
      GenuineBlake3CollisionAt refConstBytes ∨
      (p.advice ≠ [] ∧ ∃ st : LoadedEnv,
        LoadedEnvInv (toPureVerifyParams p).index st ∧
        (addrModelLookup st.modelKeys falseAddr).isSome) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_inlineFuse_except_VSet hΩ hc prepared hlow hbc hRunTier hRunSub
    hKp hix hskipIO hdrv spec0 compiled physical certified bits groupPlan activated selected hname
    hfun hsz hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound hEmpty
    hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments decoded hfuel
  exact ⟨p, ixvmC_conclusion_check_no_False_genuine_VSet hΩ hRef hConc hKind hSC
    hRoleHash hRoleParse hConstHash hFalseConst⟩

/-- **Non-Vacuous Alias-Wrapper (`"IxVM::verify_claim"` / `--params-entry`) `no-False` Corollary
(`VSet.{u}`, ALL check validators `3, 4, 10, 11`, zero unsatisfiable hypotheses).** -/
theorem ixvmC_inlineFuse_except_alias_check_no_False_genuine_VSet (hΩ : VSet.OmegaUniverses.{u})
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
    (hlow : lowerProgramWithBigNat P4 cert sched = .ok (lpOrig, bigPlan))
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
    {d0 d1 d2 d3 d4 d5 d6 d7 : G}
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
      (Aiur.entryValues ([d0, d1, d2, d3, d4, d5, d6, d7].map Aiur.Value.field)))
    (decoded : output.decode compiled.specialized.program.enums = some (.tuple []))
    (hfuel : ixvmInlineFuseClockBound compiled rom u32D rows.length
      bindSlope bindSlack ptrSlope ptrSlack ≤ minFuel)
    {refClaim refRoleBytes refConstBytes : ByteArray}
    {rt : WRoleTable} {falseAddr : DigestWords}
    (hRef : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refClaim) =
      goldilocksDigestWords d0 d1 d2 d3 d4 d5 d6 d7)
    (hKind : (parseClaimHeader (byteListOfByteArray refClaim)).kind = .check)
    (hSC : ClaimBytesSelfContained (byteListOfByteArray refClaim))
    (hRoleHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refRoleBytes) =
      (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr)
    (hRoleParse : parseWRoleTableExact (byteListOfByteArray refRoleBytes) = some rt)
    (hConstHash : WireLift.digestWordsOfAddress (_root_.Address.blake3Pure refConstBytes) =
      (parseAddrWords (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).rest).addr)
    (hFalseConst : IsRefFalseConst rt refConstBytes falseAddr) :
    ∃ p : IxCC.AiurBackend.ParamsEntry.VerifyParams,
      ClaimBytesCollision (toPureVerifyParams p) refClaim ∨
      RoleTableBytesCollision (toPureVerifyParams p)
        (parseClaimContext (parseClaimHeader (byteListOfByteArray refClaim)).rest).bindingAddr
        refRoleBytes ∨
      GenuineBlake3CollisionAt refConstBytes ∨
      (p.advice ≠ [] ∧ ∃ st : LoadedEnv,
        LoadedEnvInv (toPureVerifyParams p).index st ∧
        (addrModelLookup st.modelKeys falseAddr).isSome) := by
  obtain ⟨p, hConc⟩ := ixvmC_sound_inlineFuse_except_alias_VSet hΩ hc prepared hlow hbc hRunTier
    hRunSub hKp hix hskipIO hdrv spec0 compiled physical certified bits groupPlan activated selected
    hAlias hfun hsz hplan hexp0 desc hdesc hclean hEntryMem hR1 hR2 hR3 hR4 hR5 hR6 hbud hBound
    hEmpty hFront hP0 hsrc hexpFront hCD3 valid signed rooted outside bound checked arguments
    decoded hfuel
  exact ⟨p, ixvmC_conclusion_check_no_False_genuine_VSet hΩ hRef hConc hKind hSC
    hRoleHash hRoleParse hConstHash hFalseConst⟩

/-! ## Section 4: Mechanical Axiom Audit Fences -/

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_selfContained_semantic_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_selfContained_semantic_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_no_False_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_seeds_inhabited_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_seeds_inhabited_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_seeds_inhabited_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_seeds_inhabited_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_no_alias_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_alias_False_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_check_composed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_check_composed_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_checkEnv_composed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_checkEnv_composed_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_eval_composed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_eval_composed_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_check_no_False_VSet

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

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_partition_glued_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_partition_glued_sound_VSet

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

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_genuine_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_check_no_False_genuine_anyAdvice_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_check_no_False_genuine_anyAdvice_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_checkEnv_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_checkEnv_no_False_genuine_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.verify_binding_and_check_composed_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_binding_and_check_composed_genuine_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_inlineFuse_except_alias_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_inlineFuse_except_alias_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_conclusion_check_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_conclusion_check_no_False_genuine_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_sound_check_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_sound_check_no_False_genuine_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_certified_check_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_certified_check_no_False_genuine_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_fused_check_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_fused_check_no_False_genuine_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_inlineFuse_except_check_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_inlineFuse_except_check_no_False_genuine_VSet

/-- info: 'IxCCAiur.IxVM.ConsistencyCorollary.ixvmC_inlineFuse_except_alias_check_no_False_genuine_VSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ixvmC_inlineFuse_except_alias_check_no_False_genuine_VSet

end IxCCAiur.IxVM.ConsistencyCorollary
