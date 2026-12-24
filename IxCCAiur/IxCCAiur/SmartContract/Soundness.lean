import IxCCAiur.SmartContract.Pipeline
import IxCCAiur.SmartContract.ProbSoundness

set_option autoImplicit false

/-! # Capstone End-to-End Certified Smart-Contract Soundness (`IxCCAiur.SmartContract.Soundness`)

Ties the pure, executable `.ix → .ixe → IxCK/IxCC FrontFir → Formal Aiur (.ixa) → Multi-STARK VK`
compiler (`IxCCAiur.SmartContract.Pipeline`) directly to:
1. cryptographic source/package/VK content-address bindings and concrete `Ix.Kernel.VSet.{u}`
   strong-model existence (`ContractBindingFacts`, `certifiedContract_bindingFacts`,
   `certifiedContract_hasStrongModel`, `certifiedContract_hasStrongModel_VSet`,
   `compileStringToVk_exists_certified`);
2. deterministic trace-to-kernel soundness on `CertifiedContract` for both `Nat^k → Nat` and
   `Nat^k → Enum` smart contracts (`certifiedContract_nat_trace_sound_*`,
   `certifiedContract_enum_trace_sound_*`);
3. ~124-bit CertiFRI Byte-ROM soundness on `CertifiedContract` for both fixed-table
   (`noFixedOk = false`) and table-free (`noFixedOk = true`, directly against `c.core.vkBytes`
   with `blake3Addr c.core.vkBytes = c.binding.vkDigest`) verifying keys, unified into single
   fixed/table-free dichotomy theorems (`certifiedContract_nat_vk_soundness_VSet`,
   `certifiedContract_enum_vk_soundness_VSet`) and top-level compiler entrypoint theorems
   (`compileStringToCertifiedContract_nat_soundness_VSet`,
   `compileStringToCertifiedContract_enum_soundness_VSet`).

Strictly 0/0 TCB-clean (zero direct or transitive `IxVM_A` imports under
`Scripts/CheckTcbDisjointness.lean` Fence 2c). Zero `sorry`, zero custom `axiom`,
zero `native_decide`, zero `bv_decide`. Every theorem depends strictly on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace IxCC.AiurBackend.SmartContract.Soundness

open CertiFri CertiFri.P3
open CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark
open CertiFri.P3.Wire (Key decodeKey encodeKey)
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned Encoding
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open Ix.Cert.MultiStark
open Ix.Cert.ProgramBridge (certBytecodeOf)
open Ix.Cert.IxVMBridge (batchClaimsFp callableIndexFast callableIndexFast_eq)
open IxCC.AiurBackend.SmartContract
open IxCC.AiurBackend.SmartContract.KeyBridge
open IxCC.AiurBackend.SmartContract.ProbSoundness

universe u w

/-! ## 1. `EnumCtorBinding` → `ProbSoundness.EnumCtorMapping` Bridge -/

/-- Convert a pipeline `EnumCtorBinding fir ind` directly into a `ProbSoundness.EnumCtorMapping`. -/
theorem EnumCtorBinding.toMapping {fir : IxCC.Fir.Program} {ind : IxCC.Src.CId}
    (b : EnumCtorBinding fir ind) :
    ProbSoundness.EnumCtorMapping fir b.ctorNames b.cidAt := fun j =>
  let ⟨entry, hget, hkey, hnm⟩ := b.entryAt j
  ⟨b.idxAt j, entry, hget, hkey, hnm⟩

/-! ## 2. Code ↔ VK Cryptographic Binding & Kernel Model Existence -/

/-- Complete cryptographic and kernel-grounding binding invariants satisfied by every
`CertifiedContract src declName opts`. -/
structure ContractBindingFacts.{v} (src : String) (declName : String) (opts : CompileOptions)
    (c : CertifiedContract src declName opts) : Prop where
  sourceAddrEq : c.binding.sourceAddr = blake3Addr src.toUTF8
  vkDigestEq : c.binding.vkDigest = blake3Addr c.core.vkBytes
  vkDecodeEq : CertiFri.P3.Wire.decodeKey c.core.vkBytes = some c.core.key
  packageDigestEq : c.binding.packageDigest = blake3Addr c.core.ixaBytes
  keySafe : KeyBridge.contractKeySafetyOk c.core.key = true
  groundedFront : GroundCompose.GroundedFrontWitness.{v}
    c.core.gf.front.input.env opts.kernelLimits c.core.gf.front.cfg
    c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels
  targetKeyEq : IxCC.Correct.keyOf c.core.gf.front.input.kernel.acc c.fe.targetAddr =
    some (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)

private theorem groundShapeCheckFir_targetKey
    {k : IxCC.Src.KernelFront.Kernel} {f : IxCC.Recheck.FrontFir}
    {c : IxCC.Recheck.Cert} {sc : IxCC.SrcShape.Cert}
    {target : IxCC.Ixon.Address} {root : IxCC.Src.CId} {abi : IxCC.Correct.Abi}
    (hgs : GroundCompose.groundShapeCheckFir k f c sc target = .ok abi)
    (hroot : f.src.roots.head? = some (target, root)) :
    IxCC.Correct.keyOf k.acc target = some (IxCC.Correct.keyMap k.rd root) := by
  unfold GroundCompose.groundShapeCheckFir at hgs
  cases hg : GroundCompose.groundCheckFir k f c target with
  | error e => rw [hg] at hgs; cases hgs
  | ok abi' =>
    obtain ⟨root', _, hroot', _, hkey, _, _, _⟩ := GroundCompose.groundCheck_spec hg
    have hrr : root' = root := (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
    subst hrr
    exact hkey

/-- Every `CertifiedContract` satisfies all cryptographic and kernel-grounding binding
invariants in `ContractBindingFacts`. -/
theorem certifiedContract_bindingFacts {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) :
    ContractBindingFacts.{w} src declName opts c where
  sourceAddrEq := c.sourceAddr_eq
  vkDigestEq := c.vkDigest_eq
  vkDecodeEq := c.core.vk_decode_roundtrip
  packageDigestEq := c.packageDigest_eq
  keySafe := c.core.hKeySafe
  groundedFront := GroundCompose.groundedFrontWitness_of_checks.{w}
    c.core.gf.hAccept c.core.gf.hReading c.core.gf.hCanonRel c.core.gf.hRunFir
  targetKeyEq := by
    have hkey := groundShapeCheckFir_targetKey c.core.gf.hGroundShape c.core.gf.hRootHead
    rwa [c.core.hTarget] at hkey

/-- Every `CertifiedContract` admits a strong set-theoretic model in every set theory
`(V : Type w) [Ix.Kernel.SetTheory V]`. -/
theorem certifiedContract_hasStrongModel (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) :
    Nonempty (Ix.Kernel.Cached.StrongModel V c.core.gf.front.input.kernel.acc.env) :=
  (groundedFrontResult_hasStrongModel V c.core.gf).1

/-- Every `CertifiedContract` admits a concrete `Ix.Kernel.VSet.{u}` strong model under
`hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}` (zero abstract `SetTheory` parameter). -/
theorem certifiedContract_hasStrongModel_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts) :
    Nonempty (@Ix.Kernel.Cached.StrongModel .anon Ix.Kernel.VSet.{u}
      (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) c.core.gf.front.input.kernel.acc.env) :=
  (groundedFrontResult_hasStrongModel_VSet hΩ c.core.gf).1

/-- Any successful `compileStringToVk` invocation is backed by a `CertifiedContract` whose
projected artifact equals `art` and satisfies `ContractBindingFacts`. -/
theorem compileStringToVk_exists_certified {src declName : String} {opts : CompileOptions}
    {art : ContractArtifact}
    (h : compileStringToVk src declName opts = .ok art) :
    ∃ c : CertifiedContract src declName opts,
      compileStringToCertifiedContract src declName opts = .ok c ∧
      c.artifact = art ∧
      ContractBindingFacts.{w} src declName opts c := by
  unfold compileStringToVk at h
  cases hc : compileStringToCertifiedContract src declName opts with
  | error e => simp [hc] at h
  | ok c =>
    simp [hc] at h
    exact ⟨c, rfl, h, certifiedContract_bindingFacts.{w} c⟩

/-! ## Internal ABI Extraction Helpers -/

private theorem natAbiWitness_extract {ixeBytes : ByteArray} {targetAddr : IxCC.Ixon.Address}
    {opts : CompileOptions} (core : CertifiedContractCore ixeBytes targetAddr opts)
    (hNat : core.gf.correctAbi.result = .nat) :
    core.gf.correctAbi.arity = core.abiWitness.arity ∧
    core.retRep.isFieldNat = true ∧
    KeyBridge.rootChecksScalarNatB core.cert
      (FormalKey.callableIndexOf (certBytecodeOf core.cert core.ex))
      core.entryIdx core.abiWitness.arity = true := by
  cases hw : core.abiWitness with
  | nat arity hArity _ hRetNat hRootCheck =>
    rw [callableIndexFast_eq] at hRootCheck
    exact ⟨hArity, hRetNat, hRootCheck⟩
  | «enum» _ _ ind hResEnum _ _ _ _ =>
    exfalso
    obtain ⟨_, hshape⟩ := GroundCompose.groundShapeCheckFir_nat_spec core.gf.hGroundShape hNat
    have hnat := Progress.natRootOk_of_checkShapeCanonNat hshape
    unfold IxCC.SrcShape.natRootOk at hnat
    have hroot0 : core.gf.front.levels.src.roots[0]? =
        some (core.gf.targetAddr, core.gf.rootCid) := by
      rw [← List.head?_eq_getElem?]
      exact core.gf.hRootHead
    rw [hroot0] at hnat
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hnat
    have hresNat := GroundCompose.resTy_nat_of_resultTy hnat.2
    rw [hresNat] at hResEnum
    cases hResEnum

/-! ## 3. Deterministic Trace-to-Kernel Soundness on `CertifiedContract` -/

section DeterministicContract

/-- **Deterministic trace-to-kernel soundness on `CertifiedContract` (`Nat^k → Nat`, arbitrary
set-theoretic model `V`)**: works uniformly for both fixed-table and table-free keys via
`KeyBridge.contractFixedTrace`. -/
theorem certifiedContract_nat_trace_sound_model (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = c.binding.arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf c.core.entryIdx (p.1.1 ++ [p.2])]) :
    GroundCompose.GroundedFrontWitness.{w} c.core.gf.front.input.env opts.kernelLimits
        c.core.gf.front.cfg c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels ∧
      StrongModelDenotesEq V c.core.gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE p.2.val) := by
  have ⟨hArity, hRetNat, hRootCheck⟩ := natAbiWitness_extract c.core hNat
  have hWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source c.core.lp = true :=
    c.core.worldOk_of_isPlain hPlain
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding] at *
  subst hEntryNameEq
  obtain ⟨-, L, -⟩ :=
    contractProgramLink_of_formalKey hBuild hEx hKey hSys (rootFactsScalarNat_of_checks hRootCheck)
  exact contract_nat_trace_sound_model V gf hNat hNatCore hLower prepared hWorld hExport0 hRetRep
    hRetNat hSelected hEntries hEntryStr hArity.symm L h hmsg hrows hheights htwo hlk hclaims

/-- **Deterministic trace-to-kernel soundness on `CertifiedContract` (`Nat^k → Nat`, concrete
`Ix.Kernel.VSet.{u}`)**: zero abstract `SetTheory` parameter under `hΩ`. -/
theorem certifiedContract_nat_trace_sound_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = c.binding.arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf c.core.entryIdx (p.1.1 ++ [p.2])]) :
    GroundCompose.GroundedFrontWitness.{u + 1} c.core.gf.front.input.env opts.kernelLimits
        c.core.gf.front.cfg c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels ∧
      GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (IxCC.Grounding.litE p.2.val) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact certifiedContract_nat_trace_sound_model Ix.Kernel.VSet.{u} c hPlain hNat h hmsg hrows hheights
    htwo hlk hclaims

/-- **Exact numerical equality against kernel `DefEq` on `CertifiedContract` (`Nat^k → Nat`,
arbitrary `V`)**: if kernel `DefEq` reduces the root application on `p.1.1` to `litE n`, then
literally `p.2.val = n`. -/
theorem certifiedContract_nat_trace_sound_defEq_eq (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = c.binding.arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf c.core.entryIdx (p.1.1 ++ [p.2])])
    {n : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer c.core.gf.front.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN
        (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
        ((p.1.1.map ZMod.val).map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer c.core.gf.front.input.kernel.acc.env .full 0
      (IxCC.Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq c.core.gf.front.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN
        (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
        ((p.1.1.map ZMod.val).map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE n)) :
    p.2.val = n := by
  have ⟨hArity, hRetNat, hRootCheck⟩ := natAbiWitness_extract c.core hNat
  have hWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source c.core.lp = true :=
    c.core.worldOk_of_isPlain hPlain
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding] at *
  subst hEntryNameEq
  obtain ⟨-, L, -⟩ :=
    contractProgramLink_of_formalKey hBuild hEx hKey hSys (rootFactsScalarNat_of_checks hRootCheck)
  exact contract_nat_trace_sound_defEq_eq V gf hNat hNatRec hNatCore hLower prepared hWorld
    hExport0 hRetRep hRetNat hSelected hEntries hEntryStr hArity.symm L h hmsg hrows hheights htwo
    hlk hclaims hi₁ hi₂ hde

/-- Concrete `VSet.OmegaUniverses.{u}` specialization of
`certifiedContract_nat_trace_sound_defEq_eq`. -/
theorem certifiedContract_nat_trace_sound_defEq_eq_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = c.binding.arity } × Fp}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre = [claimFpOf c.core.entryIdx (p.1.1 ++ [p.2])])
    {n : Nat} {t₁ t₂ : IxCC.Grounding.KExpr}
    (hi₁ : Ix.Kernel.Rules.Infer c.core.gf.front.input.kernel.acc.env .full 0
      (Ix.Kernel.Expr.mkAppN
        (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
        ((p.1.1.map ZMod.val).map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr))) t₁)
    (hi₂ : Ix.Kernel.Rules.Infer c.core.gf.front.input.kernel.acc.env .full 0
      (IxCC.Grounding.litE n) t₂)
    (hde : Ix.Kernel.Rules.DefEq c.core.gf.front.input.kernel.acc.env 0
      (Ix.Kernel.Expr.mkAppN
        (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
        ((p.1.1.map ZMod.val).map fun m => (IxCC.Grounding.litE m : IxCC.Grounding.KExpr)))
      (IxCC.Grounding.litE n)) :
    p.2.val = n := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact certifiedContract_nat_trace_sound_defEq_eq Ix.Kernel.VSet.{u} c hPlain hNat h hmsg hrows hheights
    htwo hlk hclaims hi₁ hi₂ hde

/-- **Deterministic trace-to-kernel soundness on `CertifiedContract` (`Nat^k → Enum`, arbitrary
set-theoretic model `V`)**: works uniformly for both fixed-table and table-free keys via
`KeyBridge.contractFixedTrace`. -/
theorem certifiedContract_enum_trace_sound_model (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (_hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre =
      [claimFpOf c.core.entryIdx (p.1.1 ++ enumTagWords ctors.ctorNames.length p.2.1)]) :
    GroundCompose.GroundedFrontWitness.{w} c.core.gf.front.input.env opts.kernelLimits
        c.core.gf.front.cfg c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels ∧
      StrongModelDenotesEq V c.core.gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd (ctors.cidAt p.2)) []) := by
  clear _hEnum
  rw [callableIndexFast_eq] at hRootCheck
  have hWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source c.core.lp = true :=
    c.core.worldOk_of_isPlain hPlain
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding] at *
  subst hEntryNameEq
  rw [hRetEnum] at hRetRep
  obtain ⟨-, L, -⟩ :=
    contractProgramLink_of_formalKey hBuild hEx hKey hSys
      (rootFactsScalarEnum_of_checks hRootCheck)
  exact contract_enum_trace_sound_model V gf hResEnum hNatCore hLower prepared hWorld hExport0
    hRetRep (EnumCtorBinding.toMapping ctors) hSelected hEntries hEntryStr hArity.symm L h hmsg hrows hheights htwo
    hlk hclaims

/-- **Deterministic trace-to-kernel soundness on `CertifiedContract` (`Nat^k → Enum`, concrete
`Ix.Kernel.VSet.{u}`)**: zero abstract `SetTheory` parameter under `hΩ`. -/
theorem certifiedContract_enum_trace_sound_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    {B : CertiFri.Stark.BatchBounds}
    {pre : CertiFri.Stark.BatchPreamble Goldilocks Digest}
    {p : { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length}
    (h : BatchStatementHoldsFieldPlainBase GoldilocksExt3.starkModel c.core.sys
      (KeyBridge.contractFixedTrace c.core.key c.core.sys (certBytecodeOf c.core.cert c.core.ex))
      Goldilocks.toZMod B pre)
    (hmsg : Pinned.messagesOk c.core.key pre.headers.size pre.messages = true)
    (hrows : Pinned.batchRowsOk c.core.key pre = true)
    (hheights : ∀ q ∈ shardPairs pre,
      (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight = 0 ∨
      2 ^ q.2.1.logDegrees.getD q.2.2.2 0 =
        (c.core.sys.circuits.getD q.2.2.1 default).preprocessedHeight)
    (htwo : ∀ q ∈ shardPairs pre,
      q.2.1.logDegrees.getD q.2.2.2 0 ≤ TwoAdicOps.twoAdicity (F := Goldilocks))
    (hlk : Stark.Admissible.preambleRows (fun c => c.graph.lookups.size) c.core.sys pre + 1 <
      2 ^ 63)
    (hclaims : batchClaimsFp pre =
      [claimFpOf c.core.entryIdx (p.1.1 ++ enumTagWords ctors.ctorNames.length p.2.1)]) :
    GroundCompose.GroundedFrontWitness.{u + 1} c.core.gf.front.input.env opts.kernelLimits
        c.core.gf.front.cfg c.core.gf.front.input c.core.gf.front.cert c.core.gf.front.levels ∧
      GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
        (Ix.Kernel.Expr.mkAppN
          (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid) [])
          ((p.1.1.map ZMod.val).map fun n => (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
        (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd (ctors.cidAt p.2)) []) := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact certifiedContract_enum_trace_sound_model Ix.Kernel.VSet.{u} c hPlain hEnum h hmsg hrows hheights
    htwo hlk hclaims

end DeterministicContract

/-! ## 4. Probabilistic ~124-Bit CertiFRI Byte-ROM Soundness on `CertifiedContract` -/

section ProbabilisticContractFixed

/-- **Probabilistic ~124-bit Byte-ROM soundness on `CertifiedContract` (`Nat^k → Nat`,
fixed-table keys `noFixedOk c.core.key = false`, arbitrary set-theoretic model `V`)**. -/
theorem certifiedContract_nat_vk_soundness_prob_fixed_model (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    (hfix : Pinned.noFixedOk c.core.key = false)
    (s₀ : Digest) :
    let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
          (encodeKey (keyWith c.core.key d)) claimsBytes
          (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor c.core.entryIdx ((pubOf out.1.2).1.1 ++ [(pubOf out.1.2).2])
                (output out.1.2).1 ∧
              ¬ StrongModelDenotesEq V c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1.2).2.val))
            (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  have ⟨hArity, hRetNat, hRootCheck⟩ := natAbiWitness_extract c.core hNat
  have hWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source c.core.lp = true :=
    c.core.worldOk_of_isPlain hPlain
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding,
    CertifiedContractCore.fixedSource] at hArity hRetNat hRootCheck hWorld ⊢
  subst hEntryNameEq
  obtain ⟨hVer, hKd, hRest⟩ :=
    contract_nat_vk_soundness_prob_fixed_model V gf hNat hNatCore hLower prepared hWorld hExport0
      hRetRep hRetNat hSelected hEntries hEntryStr hArity.symm hBuild hEx hKey hSys hKeySafe hfix
      hRootCheck s₀
  exact ⟨hVer, by rw [hKd, hVkBytes], hRest⟩

/-- **Probabilistic ~124-bit Byte-ROM soundness on `CertifiedContract` (`Nat^k → Nat`,
fixed-table keys `noFixedOk c.core.key = false`, concrete `Ix.Kernel.VSet.{u}`)**: zero
abstract `SetTheory` parameter under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem certifiedContract_nat_vk_soundness_prob_fixed_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    (hfix : Pinned.noFixedOk c.core.key = false)
    (s₀ : Digest) :
    let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
          (encodeKey (keyWith c.core.key d)) claimsBytes
          (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor c.core.entryIdx ((pubOf out.1.2).1.1 ++ [(pubOf out.1.2).2])
                (output out.1.2).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1.2).2.val))
            (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact certifiedContract_nat_vk_soundness_prob_fixed_model Ix.Kernel.VSet.{u} c hPlain hNat hfix s₀

/-- **Probabilistic ~124-bit Byte-ROM soundness on `CertifiedContract` (`Nat^k → Enum`,
fixed-table keys `noFixedOk c.core.key = false`, arbitrary set-theoretic model `V`)**. -/
theorem certifiedContract_enum_vk_soundness_prob_fixed_model (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (_hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    (hfix : Pinned.noFixedOk c.core.key = false)
    (s₀ : Digest) :
    let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
          (encodeKey (keyWith c.core.key d)) claimsBytes
          (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor c.core.entryIdx
                ((pubOf out.1.2).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1.2).2.1)
                (output out.1.2).1 ∧
              ¬ StrongModelDenotesEq V c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                      (ctors.cidAt (pubOf out.1.2).2))
                    []))
            (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  clear _hEnum
  rw [callableIndexFast_eq] at hRootCheck
  have hWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source c.core.lp = true :=
    c.core.worldOk_of_isPlain hPlain
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding,
    CertifiedContractCore.fixedSource] at *
  subst hEntryNameEq
  rw [hRetEnum] at hRetRep
  obtain ⟨hVer, hKd, hRest⟩ :=
    contract_enum_vk_soundness_prob_fixed_model V gf hResEnum hNatCore hLower prepared hWorld
      hExport0 hRetRep (EnumCtorBinding.toMapping ctors) hSelected hEntries hEntryStr hArity.symm hBuild hEx hKey
      hSys hKeySafe hfix hRootCheck s₀
  exact ⟨hVer, by rw [hKd, hVkBytes], hRest⟩

/-- **Probabilistic ~124-bit Byte-ROM soundness on `CertifiedContract` (`Nat^k → Enum`,
fixed-table keys `noFixedOk c.core.key = false`, concrete `Ix.Kernel.VSet.{u}`)**: zero
abstract `SetTheory` parameter under `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`. -/
theorem certifiedContract_enum_vk_soundness_prob_fixed_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    (hfix : Pinned.noFixedOk c.core.key = false)
    (s₀ : Digest) :
    let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
    (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
          (encodeKey (keyWith c.core.key d)) claimsBytes
          (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                  (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
              ClaimsFor c.core.entryIdx
                ((pubOf out.1.2).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1.2).2.1)
                (output out.1.2).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                      (ctors.cidAt (pubOf out.1.2).2))
                    []))
            (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
              fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
          tightBound P.bounds.shards NT N SQ Q W := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact certifiedContract_enum_vk_soundness_prob_fixed_model Ix.Kernel.VSet.{u} c hPlain hEnum hfix s₀

end ProbabilisticContractFixed

section ProbabilisticContractNoFixed

/-- **Probabilistic ~124-bit Byte-ROM soundness on `CertifiedContract` (`Nat^k → Nat`,
table-free keys `noFixedOk c.core.key = true`, arbitrary set-theoretic model `V`)**:
stated directly on `c.core.vkBytes` (with `blake3Addr c.core.vkBytes = c.binding.vkDigest`). -/
theorem certifiedContract_nat_vk_soundness_prob_noFixed_model (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    (hnf : Pinned.noFixedOk c.core.key = true)
    (s₀ : Digest) :
    blake3Addr c.core.vkBytes = c.binding.vkDigest ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes c.core.vkBytes claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest c.core.vkBytes
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf c.core.key c.core.sys G pb) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G c.core.vkBytes
                  (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1).2.1 (output out.1).2.2 = true ∧
              ClaimsFor c.core.entryIdx ((pubOf out.1).1.1 ++ [(pubOf out.1).2])
                (output out.1).1 ∧
              ¬ StrongModelDenotesEq V c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1).2.val))
            (byteExperiment verifyM (adv c.core.vkBytes) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
          tightBound P.bounds.shards 0 N SQ Q W := by
  have ⟨hArity, hRetNat, hRootCheck⟩ := natAbiWitness_extract c.core hNat
  have hWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source c.core.lp = true :=
    c.core.worldOk_of_isPlain hPlain
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding] at *
  subst hEntryNameEq
  subst hVkBytes
  exact ⟨hVkDigest.symm,
    contract_nat_vk_soundness_prob_noFixed_model V gf hNat hNatCore hLower prepared hWorld
      hExport0 hRetRep hRetNat hSelected hEntries hEntryStr hArity.symm hBuild hEx hKey hSys
      hKeySafe hnf hRootCheck s₀⟩

/-- **Probabilistic ~124-bit Byte-ROM soundness on `CertifiedContract` (`Nat^k → Nat`,
table-free keys `noFixedOk c.core.key = true`, concrete `Ix.Kernel.VSet.{u}`)**: stated directly
on `c.core.vkBytes` with zero abstract `SetTheory` parameter under `hΩ`. -/
theorem certifiedContract_nat_vk_soundness_prob_noFixed_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    (hnf : Pinned.noFixedOk c.core.key = true)
    (s₀ : Digest) :
    blake3Addr c.core.vkBytes = c.binding.vkDigest ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes c.core.vkBytes claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest c.core.vkBytes
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf c.core.key c.core.sys G pb) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G c.core.vkBytes
                  (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1).2.1 (output out.1).2.2 = true ∧
              ClaimsFor c.core.entryIdx ((pubOf out.1).1.1 ++ [(pubOf out.1).2])
                (output out.1).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (IxCC.Grounding.litE (pubOf out.1).2.val))
            (byteExperiment verifyM (adv c.core.vkBytes) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
          tightBound P.bounds.shards 0 N SQ Q W := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact certifiedContract_nat_vk_soundness_prob_noFixed_model Ix.Kernel.VSet.{u} c hPlain hNat hnf s₀

/-- **Probabilistic ~124-bit Byte-ROM soundness on `CertifiedContract` (`Nat^k → Enum`,
table-free keys `noFixedOk c.core.key = true`, arbitrary set-theoretic model `V`)**:
stated directly on `c.core.vkBytes` (with `blake3Addr c.core.vkBytes = c.binding.vkDigest`). -/
theorem certifiedContract_enum_vk_soundness_prob_noFixed_model (V : Type w) [Ix.Kernel.SetTheory V]
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (_hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    (hnf : Pinned.noFixedOk c.core.key = true)
    (s₀ : Digest) :
    blake3Addr c.core.vkBytes = c.binding.vkDigest ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes c.core.vkBytes claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest c.core.vkBytes
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf c.core.key c.core.sys G pb) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G c.core.vkBytes
                  (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1).2.1 (output out.1).2.2 = true ∧
              ClaimsFor c.core.entryIdx
                ((pubOf out.1).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1).2.1)
                (output out.1).1 ∧
              ¬ StrongModelDenotesEq V c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                      (ctors.cidAt (pubOf out.1).2))
                    []))
            (byteExperiment verifyM (adv c.core.vkBytes) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
          tightBound P.bounds.shards 0 N SQ Q W := by
  clear _hEnum
  rw [callableIndexFast_eq] at hRootCheck
  have hWorld : TypedWorld.checkTypedWorld c.core.prepared.environment.source c.core.lp = true :=
    c.core.worldOk_of_isPlain hPlain
  rcases c with ⟨fe, hFe, core⟩
  rcases core with ⟨gf, hTarget, shapeCert, lp, hNatCore, hLower, gFun, hExport0, retRep, hRetRep,
    moduleProg, entryName, hEntryStr, prepared, linkEvidence, hEntries, entrySel, hSelected,
    hEntryNameEq, id, cert, hBuild, ex, hEx, entryIdx, key, hKey, sys, hSys, hKeySafe, hNatRec,
    abiWitness, vkBytes, hVkBytes, vkDigest, hVkDigest, ixaBytes, hIxaBytes, packageDigest,
    hPkgDigest⟩
  dsimp only [CertifiedContract.binding, CertifiedContractCore.toBinding] at *
  subst hEntryNameEq
  subst hVkBytes
  rw [hRetEnum] at hRetRep
  exact ⟨hVkDigest.symm,
    contract_enum_vk_soundness_prob_noFixed_model V gf hResEnum hNatCore hLower prepared hWorld
      hExport0 hRetRep (EnumCtorBinding.toMapping ctors) hSelected hEntries hEntryStr hArity.symm hBuild hEx hKey
      hSys hKeySafe hnf hRootCheck s₀⟩

/-- **Probabilistic ~124-bit Byte-ROM soundness on `CertifiedContract` (`Nat^k → Enum`,
table-free keys `noFixedOk c.core.key = true`, concrete `Ix.Kernel.VSet.{u}`)**: stated directly
on `c.core.vkBytes` with zero abstract `SetTheory` parameter under `hΩ`. -/
theorem certifiedContract_enum_vk_soundness_prob_noFixed_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    (hnf : Pinned.noFixedOk c.core.key = true)
    (s₀ : Digest) :
    blake3Addr c.core.vkBytes = c.binding.vkDigest ∧
    (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
      Ix.Cert.MultiStark.verifyBatchBytes c.core.vkBytes claimsBytes proofBytes
        maxLogDeg? = true →
        Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
        (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest c.core.vkBytes
          claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
    let P := Pinned.aiurProfile c.core.key
    let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
    let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
    ∃ verifyM,
      ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf c.core.key c.core.sys G pb) N
        verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
        ∀ (output : A → ByteArray × ByteArray × ByteArray)
          (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                P.verifyBytesPinnedOf G c.core.vkBytes
                  (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
              Pinned.batchPolicyOk c.core.key (output out.1).2.1 (output out.1).2.2 = true ∧
              ClaimsFor c.core.entryIdx
                ((pubOf out.1).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1).2.1)
                (output out.1).1 ∧
              ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                  (Ix.Kernel.Expr.mkAppN
                    (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                      [])
                    (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                      (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                  (.const
                    (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                      (ctors.cidAt (pubOf out.1).2))
                    []))
            (byteExperiment verifyM (adv c.core.vkBytes) fun a => pinnedBatchOf (output a).2.2)
              [] ≤
          tightBound P.bounds.shards 0 N SQ Q W := by
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  exact certifiedContract_enum_vk_soundness_prob_noFixed_model Ix.Kernel.VSet.{u} c hPlain hEnum hnf s₀

end ProbabilisticContractNoFixed

/-! ## 5. Unified Fixed/Table-Free Dichotomy & Compiler Entrypoint Headlines -/

section UnifiedHeadlines

/-- **Unified end-to-end ~124-bit Byte-ROM soundness for any `Nat^k → Nat` `CertifiedContract`
in concrete `Ix.Kernel.VSet.{u}`**: bundles `ContractBindingFacts` together with BOTH the
fixed-table (`noFixedOk c.core.key = false`) and table-free (`noFixedOk c.core.key = true`)
Byte-ROM soundness bounds. -/
theorem certifiedContract_nat_vk_soundness_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    (s₀ : Digest) :
    ContractBindingFacts.{u + 1} src declName opts c ∧
    (Pinned.noFixedOk c.core.key = false →
      let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
      (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes
          proofBytes maxLogDeg? = true →
          Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
          (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
            (encodeKey (keyWith c.core.key d)) claimsBytes
            (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
      encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
      let P := Pinned.aiurProfile c.core.key
      let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
      let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ (output : A → ByteArray × ByteArray × ByteArray)
            (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
                ClaimsFor c.core.entryIdx ((pubOf out.1.2).1.1 ++ [(pubOf out.1.2).2])
                  (output out.1.2).1 ∧
                ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                    (Ix.Kernel.Expr.mkAppN
                      (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                        [])
                      (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                        (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                    (IxCC.Grounding.litE (pubOf out.1.2).2.val))
              (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W) ∧
    (Pinned.noFixedOk c.core.key = true →
      blake3Addr c.core.vkBytes = c.binding.vkDigest ∧
      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        Ix.Cert.MultiStark.verifyBatchBytes c.core.vkBytes claimsBytes proofBytes
          maxLogDeg? = true →
          Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
          (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest c.core.vkBytes
            claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := Pinned.aiurProfile c.core.key
      let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
      let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
      ∃ verifyM,
        ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf c.core.key c.core.sys G pb) N
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ (output : A → ByteArray × ByteArray × ByteArray)
            (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G c.core.vkBytes
                    (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
                Pinned.batchPolicyOk c.core.key (output out.1).2.1 (output out.1).2.2 = true ∧
                ClaimsFor c.core.entryIdx ((pubOf out.1).1.1 ++ [(pubOf out.1).2])
                  (output out.1).1 ∧
                ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                    (Ix.Kernel.Expr.mkAppN
                      (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                        [])
                      (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                        (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                    (IxCC.Grounding.litE (pubOf out.1).2.val))
              (byteExperiment verifyM (adv c.core.vkBytes) fun a => pinnedBatchOf (output a).2.2)
                [] ≤
            tightBound P.bounds.shards 0 N SQ Q W) :=
  ⟨certifiedContract_bindingFacts.{u + 1} c,
   fun hfix => certifiedContract_nat_vk_soundness_prob_fixed_VSet hΩ c hPlain hNat hfix s₀,
   fun hnf => certifiedContract_nat_vk_soundness_prob_noFixed_VSet hΩ c hPlain hNat hnf s₀⟩

/-- **Unified end-to-end ~124-bit Byte-ROM soundness for any `Nat^k → Enum` `CertifiedContract`
in concrete `Ix.Kernel.VSet.{u}`**: bundles `ContractBindingFacts` together with BOTH the
fixed-table (`noFixedOk c.core.key = false`) and table-free (`noFixedOk c.core.key = true`)
Byte-ROM soundness bounds. -/
theorem certifiedContract_enum_vk_soundness_VSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    (c : CertifiedContract src declName opts)
    (hPlain : c.core.isPlain = true)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    (s₀ : Digest) :
    ContractBindingFacts.{u + 1} src declName opts c ∧
    (Pinned.noFixedOk c.core.key = false →
      let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
      (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes
          proofBytes maxLogDeg? = true →
          Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
          (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
            (encodeKey (keyWith c.core.key d)) claimsBytes
            (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
      encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
      let P := Pinned.aiurProfile c.core.key
      let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
      let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ (output : A → ByteArray × ByteArray × ByteArray)
            (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
                ClaimsFor c.core.entryIdx
                  ((pubOf out.1.2).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1.2).2.1)
                  (output out.1.2).1 ∧
                ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                    (Ix.Kernel.Expr.mkAppN
                      (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                        [])
                      (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                        (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                    (.const
                      (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                        (ctors.cidAt (pubOf out.1.2).2))
                      []))
              (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W) ∧
    (Pinned.noFixedOk c.core.key = true →
      blake3Addr c.core.vkBytes = c.binding.vkDigest ∧
      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        Ix.Cert.MultiStark.verifyBatchBytes c.core.vkBytes claimsBytes proofBytes
          maxLogDeg? = true →
          Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
          (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest c.core.vkBytes
            claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := Pinned.aiurProfile c.core.key
      let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
      let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
      ∃ verifyM,
        ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf c.core.key c.core.sys G pb) N
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ (output : A → ByteArray × ByteArray × ByteArray)
            (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G c.core.vkBytes
                    (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
                Pinned.batchPolicyOk c.core.key (output out.1).2.1 (output out.1).2.2 = true ∧
                ClaimsFor c.core.entryIdx
                  ((pubOf out.1).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1).2.1)
                  (output out.1).1 ∧
                ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                    (Ix.Kernel.Expr.mkAppN
                      (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                        [])
                      (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                        (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                    (.const
                      (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                        (ctors.cidAt (pubOf out.1).2))
                      []))
              (byteExperiment verifyM (adv c.core.vkBytes) fun a => pinnedBatchOf (output a).2.2)
                [] ≤
            tightBound P.bounds.shards 0 N SQ Q W) :=
  ⟨certifiedContract_bindingFacts.{u + 1} c,
   fun hfix => certifiedContract_enum_vk_soundness_prob_fixed_VSet hΩ c hPlain hEnum hfix s₀,
   fun hnf => certifiedContract_enum_vk_soundness_prob_noFixed_VSet hΩ c hPlain hEnum hnf s₀⟩

/-- **Top-level compiler entrypoint soundness (`compileStringToCertifiedContract`, `Nat^k → Nat`,
concrete `Ix.Kernel.VSet.{u}`)**: whenever `compileStringToCertifiedContract src declName opts`
returns `.ok c` with a `Nat` ABI, `compileStringToVk src declName opts = .ok c.artifact`,
`ContractBindingFacts` holds, and CertiFRI's ~124-bit Byte-ROM soundness binds accepted batch
proofs against `c.core.key` / `c.core.vkBytes` directly to concrete `VSet.{u}` kernel denotation
equality. -/
theorem compileStringToCertifiedContract_nat_soundness_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    {c : CertifiedContract src declName opts}
    (hCompile : compileStringToCertifiedContract src declName opts = .ok c)
    (hPlain : c.core.isPlain = true)
    (hNat : c.core.gf.correctAbi.result = .nat)
    (s₀ : Digest) :
    compileStringToVk src declName opts = .ok c.artifact ∧
    ContractBindingFacts.{u + 1} src declName opts c ∧
    (Pinned.noFixedOk c.core.key = false →
      let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
      (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes
          proofBytes maxLogDeg? = true →
          Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
          (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
            (encodeKey (keyWith c.core.key d)) claimsBytes
            (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
      encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
      let P := Pinned.aiurProfile c.core.key
      let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
      let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ (output : A → ByteArray × ByteArray × ByteArray)
            (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
                ClaimsFor c.core.entryIdx ((pubOf out.1.2).1.1 ++ [(pubOf out.1.2).2])
                  (output out.1.2).1 ∧
                ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                    (Ix.Kernel.Expr.mkAppN
                      (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                        [])
                      (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                        (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                    (IxCC.Grounding.litE (pubOf out.1.2).2.val))
              (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W) ∧
    (Pinned.noFixedOk c.core.key = true →
      blake3Addr c.core.vkBytes = c.binding.vkDigest ∧
      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        Ix.Cert.MultiStark.verifyBatchBytes c.core.vkBytes claimsBytes proofBytes
          maxLogDeg? = true →
          Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
          (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest c.core.vkBytes
            claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := Pinned.aiurProfile c.core.key
      let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
      let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
      ∃ verifyM,
        ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf c.core.key c.core.sys G pb) N
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ (output : A → ByteArray × ByteArray × ByteArray)
            (pubOf : A → { as : List Fp // as.length = c.binding.arity } × Fp),
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G c.core.vkBytes
                    (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
                Pinned.batchPolicyOk c.core.key (output out.1).2.1 (output out.1).2.2 = true ∧
                ClaimsFor c.core.entryIdx ((pubOf out.1).1.1 ++ [(pubOf out.1).2])
                  (output out.1).1 ∧
                ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                    (Ix.Kernel.Expr.mkAppN
                      (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                        [])
                      (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                        (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                    (IxCC.Grounding.litE (pubOf out.1).2.val))
              (byteExperiment verifyM (adv c.core.vkBytes) fun a => pinnedBatchOf (output a).2.2)
                [] ≤
            tightBound P.bounds.shards 0 N SQ Q W) :=
  ⟨by simp [compileStringToVk, hCompile],
   certifiedContract_nat_vk_soundness_VSet hΩ c hPlain hNat s₀⟩

/-- **Top-level compiler entrypoint soundness (`compileStringToCertifiedContract`, `Nat^k → Enum`,
concrete `Ix.Kernel.VSet.{u}`)**: whenever `compileStringToCertifiedContract src declName opts`
returns `.ok c` with an `Enum` ABI, `compileStringToVk src declName opts = .ok c.artifact`,
`ContractBindingFacts` holds, and CertiFRI's ~124-bit Byte-ROM soundness binds accepted batch
proofs against `c.core.key` / `c.core.vkBytes` directly to concrete `VSet.{u}` kernel denotation
equality. -/
theorem compileStringToCertifiedContract_enum_soundness_VSet
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {src declName : String} {opts : CompileOptions}
    {c : CertifiedContract src declName opts}
    (hCompile : compileStringToCertifiedContract src declName opts = .ok c)
    (hPlain : c.core.isPlain = true)
    {arity : Nat} {hArity : c.core.gf.correctAbi.arity = arity}
    {ind : IxCC.Src.CId}
    {hResEnum : IxCC.Correct.resTy c.core.gf.front.levels.src c.core.gf.rootCid = some (.enum ind)}
    {hRetEnum : c.core.retRep = .enum ind}
    {ctors : EnumCtorBinding c.core.gf.front.levels.fir ind}
    {hCtorAddrs : ctors.ctorAddrs = ctors.ctorCids.map c.core.gf.front.levels.src.addr}
    {hRootCheck : KeyBridge.rootChecksScalarEnumB c.core.cert
      (callableIndexFast (certBytecodeOf c.core.cert c.core.ex))
      c.core.entryIdx arity ind ctors.ctorNames = true}
    (hEnum : c.core.abiWitness =
      .enum arity hArity ind hResEnum hRetEnum ctors hCtorAddrs hRootCheck)
    (s₀ : Digest) :
    compileStringToVk src declName opts = .ok c.artifact ∧
    ContractBindingFacts.{u + 1} src declName opts c ∧
    (Pinned.noFixedOk c.core.key = false →
      let T := FixedTables.fixedTrace c.core.sys c.core.fixedSource.fixedTables
      (∀ (d : Digest) (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        Ix.Cert.MultiStark.verifyBatchBytes (encodeKey (keyWith c.core.key d)) claimsBytes
          proofBytes maxLogDeg? = true →
          Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
          (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest
            (encodeKey (keyWith c.core.key d)) claimsBytes
            (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
      encodeKey (keyWith c.core.key (FixedKeygen.fixedRoot c.core.sys T)) = c.core.vkBytes ∧
      let P := Pinned.aiurProfile c.core.key
      let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
      let NT := fixedRootQueries GoldilocksExt3.starkModel c.core.sys T
      let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
      ∃ verifyM, ComputesByteVerifier (fixedCheckOf P c.core.key c.core.sys T) (NT + N) verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ (output : A → ByteArray × ByteArray × ByteArray)
            (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G (encodeKey (keyWith c.core.key out.1.1))
                    (output out.1.2).1 (output out.1.2).2.1 (output out.1.2).2.2 = true) ∧
                Pinned.batchPolicyOk c.core.key (output out.1.2).2.1 (output out.1.2).2.2 = true ∧
                ClaimsFor c.core.entryIdx
                  ((pubOf out.1.2).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1.2).2.1)
                  (output out.1.2).1 ∧
                ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                    (Ix.Kernel.Expr.mkAppN
                      (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                        [])
                      (((pubOf out.1.2).1.1.map ZMod.val).map fun n =>
                        (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                    (.const
                      (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                        (ctors.cidAt (pubOf out.1.2).2))
                      []))
              (byteExperiment verifyM (keyedAdversary c.core.key c.core.sys T adv)
                fun p => (p.1, pinnedBatchOf (output p.2).2.2)) [] ≤
            tightBound P.bounds.shards NT N SQ Q W) ∧
    (Pinned.noFixedOk c.core.key = true →
      blake3Addr c.core.vkBytes = c.binding.vkDigest ∧
      (∀ (claimsBytes proofBytes : ByteArray) (maxLogDeg? : Option Nat),
        Ix.Cert.MultiStark.verifyBatchBytes c.core.vkBytes claimsBytes proofBytes
          maxLogDeg? = true →
          Pinned.batchPolicyOk c.core.key (Pinned.proofMessagesBytes proofBytes) proofBytes = true ∧
          (Pinned.aiurProfile c.core.key).verifyBytesPinnedOf keyedDigest c.core.vkBytes
            claimsBytes (Pinned.proofMessagesBytes proofBytes) proofBytes = true) ∧
      let P := Pinned.aiurProfile c.core.key
      let N := ByteQueries.pinnedBatchQueries c.core.sys.fri.numQueries P.bounds.shards
      let SQ := P.bounds.shards * shardQueriesPinnedSponge c.core.sys P.bounds.toBounds 32
      ∃ verifyM,
        ComputesByteVerifier (fun G pb => P.pinnedBatchCheckOf c.core.key c.core.sys G pb) N
          verifyM ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (P.bounds.shards + 1)) W) →
          ∀ (output : A → ByteArray × ByteArray × ByteArray)
            (pubOf : A → { as : List Fp // as.length = arity } × Fin ctors.ctorNames.length),
            prob (fun out l =>
                (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                  P.verifyBytesPinnedOf G c.core.vkBytes
                    (output out.1).1 (output out.1).2.1 (output out.1).2.2 = true) ∧
                Pinned.batchPolicyOk c.core.key (output out.1).2.1 (output out.1).2.2 = true ∧
                ClaimsFor c.core.entryIdx
                  ((pubOf out.1).1.1 ++ enumTagWords ctors.ctorNames.length (pubOf out.1).2.1)
                  (output out.1).1 ∧
                ¬ GroundCompose.StrongModelDenotesEqVSet hΩ c.core.gf.front.input.kernel.acc.env
                    (Ix.Kernel.Expr.mkAppN
                      (.const (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd c.core.gf.rootCid)
                        [])
                      (((pubOf out.1).1.1.map ZMod.val).map fun n =>
                        (IxCC.Grounding.litE n : IxCC.Grounding.KExpr)))
                    (.const
                      (IxCC.Correct.keyMap c.core.gf.front.input.kernel.rd
                        (ctors.cidAt (pubOf out.1).2))
                      []))
              (byteExperiment verifyM (adv c.core.vkBytes) fun a => pinnedBatchOf (output a).2.2)
                [] ≤
            tightBound P.bounds.shards 0 N SQ Q W) :=
  ⟨by simp [compileStringToVk, hCompile],
   certifiedContract_enum_vk_soundness_VSet hΩ c hPlain hEnum s₀⟩

end UnifiedHeadlines

/-! ## Axiom Fences -/

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.EnumCtorBinding.toMapping' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms EnumCtorBinding.toMapping

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_bindingFacts' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_bindingFacts

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_hasStrongModel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_hasStrongModel

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_hasStrongModel_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_hasStrongModel_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.compileStringToVk_exists_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compileStringToVk_exists_certified

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_trace_sound_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_trace_sound_model

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_trace_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_trace_sound_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_trace_sound_defEq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_trace_sound_defEq_eq

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_trace_sound_defEq_eq_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_trace_sound_defEq_eq_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_enum_trace_sound_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_enum_trace_sound_model

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_enum_trace_sound_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_enum_trace_sound_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_vk_soundness_prob_fixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_vk_soundness_prob_fixed_model

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_vk_soundness_prob_fixed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_vk_soundness_prob_fixed_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_enum_vk_soundness_prob_fixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_enum_vk_soundness_prob_fixed_model

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_enum_vk_soundness_prob_fixed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_enum_vk_soundness_prob_fixed_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_vk_soundness_prob_noFixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_vk_soundness_prob_noFixed_model

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_vk_soundness_prob_noFixed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_vk_soundness_prob_noFixed_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_enum_vk_soundness_prob_noFixed_model' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_enum_vk_soundness_prob_noFixed_model

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_enum_vk_soundness_prob_noFixed_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_enum_vk_soundness_prob_noFixed_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_nat_vk_soundness_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_nat_vk_soundness_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.certifiedContract_enum_vk_soundness_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms certifiedContract_enum_vk_soundness_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.compileStringToCertifiedContract_nat_soundness_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compileStringToCertifiedContract_nat_soundness_VSet

/--
info: 'IxCC.AiurBackend.SmartContract.Soundness.compileStringToCertifiedContract_enum_soundness_VSet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms compileStringToCertifiedContract_enum_soundness_VSet

end IxCC.AiurBackend.SmartContract.Soundness
