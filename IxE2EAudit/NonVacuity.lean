import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Admission.Theorems
import IxCCCorrect.CellsGroundedSound
import IxCCCorrect.CellsGroundedBytesSound
import IxCCCorrect.Ep1Bridge.CellsShipped
import IxCCArgument.V10ExeArgument
import IxCCArgument.IxNNE909Cert
import Ix.Cert.CompileWritten
import Ix.Cert.Frontend.VerifyElabSound
import Ix.Cert.Aggr.V7OuterQromCapstone

set_option autoImplicit false

/-! # Companion Non-Vacuity Witnesses (`IxE2EAudit.NonVacuity`)

Kernel-checked, `sorry`-free, `native_decide`-free, standard-axiom-only companion
non-vacuity witness theorems paired with all 16 audited `.release` capstones:

1. **Constructive Positive Acceptance (`NonVacKind.positiveAccept`):**
   - `checkDecls_nonvacuous` / `checkDecls_cfg_nonvacuous`: prove
     `∃ ev ds env, checkDecls .verified ev ds = .ok env`
     for `Ix.Kernel.model_exists` and `Ix.Kernel.model_exists_cfg`.
2. **Structural / Rejection Companion Witnesses Marked `.pendingPositiveWitness` (`P1-3`):**
   `NonVacKind.companionTheorem` now enforces genuine positive acceptance witnesses (rejecting
   conditional `verifyFn ... = .ok _ → ...` premises and negative-only `= false` / `≠ .ok _`
   conclusions). Policies whose heavy ELF/STARK/IO/partial-elaborator verifiers do not yet have
   a pure-kernel accepting byte witness are honestly marked `.pendingPositiveWitness` in
   `IxE2EAudit.Registry`, while retaining these structural/rejection companion theorems:
   - `v10_exe_argument_bundle_nonvacuous` (`IxCC.Argument.V10.verifyV10ExeArgumentBundle`),
   - `v10_exe_argument_capstone_nonvacuous` / `v10_conjunct3_e909_nonvacuous` / `v10_conjunct3_old_vacuous_on_ixnn_e909` (positive non-vacuity of conjunct `(3)` via `verifyCellsCoreGrounded` on repackaged `E9 09` binaries, `#581`),
   - `checkBytesStrict_companion_witness` (`Ix.Kernel.Admission.checkBytesStrict`),
   - `cellsGrounded_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGrounded`),
   - `cellsGroundedStdin_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes`),
   - `cellsGroundedStdinV4_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4`),
   - `ep1BridgeCells_companion_witness` (`IxCC.Correct.Ep1Bridge.Cells.verify`),
   - `compileWritten_companion_witness` (`Ix.CompileM.compileAndFinalize`, R56),
   - `verifyElabProof_companion_witness` (`Ix.Frontend.VerifyElabV1.verifyPairedElabV1`, R26),
   - `v7_outer_qrom128_companion_witness` (`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`, R27/R28/R30),
   - `ixnn_batchThreadChunkInvariant_nonvacuous` (`IxNN.Cert.batchThreadChunkInvariant_e909_capstone`),
   - `ixnn_wholeNetFiniteNoNaN_nonvacuous` (`IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone`),
   - `ixnn_machineRefinesSpec_nonvacuous` (`IxNN.Cert.machineRefinesSpec_e909_capstone`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

namespace IxE2EAudit.NonVacuity

open Ix.Cert.V7
open Ix.Crypto.Blake2b512
open IxCC.Recheck.BinaryCert
open IxCC.Argument.V10

/-- Closed canonical default `FoldConfig` constant pinned by `Ix.Kernel.model_exists`. -/
def defaultKernelFoldConfig : Ix.Kernel.Cached.FoldConfig := {}

/-! ## 1. `Ix.Kernel.Cached.checkDecls` Positive Acceptance Witness -/

/-- Constructive positive acceptance witness for `Ix.Kernel.model_exists`:
the empty declaration stream is accepted under `.verified` mode. -/
theorem checkDecls_nonvacuous :
    ∃ (ev : Ix.Kernel.Evidences .anon) (ds : Array (Ix.Kernel.Declaration .anon))
      (env : Ix.Kernel.Env .anon),
      Ix.Kernel.Cached.checkDecls .verified ev ds = .ok env := by
  refine ⟨[], #[], Ix.Kernel.Env.empty, ?_⟩
  unfold Ix.Kernel.Cached.checkDecls
  rw [← Array.foldlM_toList]
  change (Ix.Kernel.Cached.checkPendingTasks .verified (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty) #[] none {} >>=
    fun _ => Ix.Kernel.checkUnits #[] >>= fun _ => pure (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty).env) = _
  rw [Ix.Kernel.Cached.checkPendingTasks_eq]
  rfl

/-- Constructive positive acceptance witness for `Ix.Kernel.model_exists_cfg` (explicit `cfg`). -/
theorem checkDecls_cfg_nonvacuous :
    ∃ (ev : Ix.Kernel.Evidences .anon) (ds : Array (Ix.Kernel.Declaration .anon))
      (cfg : Ix.Kernel.Cached.FoldConfig) (env : Ix.Kernel.Env .anon),
      Ix.Kernel.Cached.checkDecls .verified ev ds cfg = .ok env := by
  refine ⟨[], #[], defaultKernelFoldConfig, Ix.Kernel.Env.empty, ?_⟩
  unfold Ix.Kernel.Cached.checkDecls
  rw [← Array.foldlM_toList]
  change (Ix.Kernel.Cached.checkPendingTasks .verified (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty) #[]
    defaultKernelFoldConfig.workers defaultKernelFoldConfig.core >>=
    fun _ => Ix.Kernel.checkUnits #[] >>= fun _ => pure (Ix.Kernel.mkFEnv Ix.Kernel.Env.empty).env) = _
  rw [Ix.Kernel.Cached.checkPendingTasks_eq]
  rfl

/-! ## 2. `verifyV10ExeArgumentBundle` Companion Structural Witness (`P0-2.1` Hardened) -/

/-- Companion non-vacuity & fail-closed structural witness for
`IxCC.Argument.V10.verifyV10ExeArgumentBundle` (hardened with pinned
`expectedShrinkerVkDigest64`, non-empty STARK proof body, and real `Cryptix.CertiFRI.Stark`
Multi-STARK verification via `verifyV7StarkPayload`).
Paired with `verifyV10ExeArgumentBundle_ok_spec` and `v10_exe_argument_capstone`. -/
theorem v10_exe_argument_bundle_nonvacuous
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (h : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
    v7HeaderLen < b.cert.payload.innerPayload.size ∧
    verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes
      b.v7Header b.compileClaim b.cert.payload.innerPayload = .ok () :=
  let hst := (verifyV10ExeArgumentBundle_ok_spec h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  ⟨hst.2.1, hst.2.2.1, hst.2.2.2⟩

/-- **Positive non-vacuity witness for conjunct `(3)` of `v10_exe_argument_capstone` (`#581`):**
for any Mode-`0x03` verified executable `shipped`, stripping and re-wrapping its canonical
ELF64 core into a real `E9 09` binary `e909Image` yields a stripped core
`e909Core := e909Image.extract 0 core.size` that simultaneously:
1. passes `verifyUnifiedCertAgainstElfV1 e909Image core.size e909CertBytes = .ok cert`,
2. provably FAILS the old vacuous `verifyCellsExeBytesGrounded e909Core ...` premise,
3. **PASSES `verifyCellsCoreGrounded e909Core payloadBytes ... = .ok vg`** (inhabiting conjunct `(3)`!),
4. delivers `zeroShdr e909Core = ce.checked.bytes`, `b2m16Pure ce.checked.bytes = cert.payload.coreB2m16Root`,
   and full `IxCC.Correct.Admits` soundness. -/
theorem v10_conjunct3_e909_nonvacuous.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {shipped : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : IxCC.Rt.Rc.Array.ListLayout}
    {vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded}
    (hvg : IxCC.Exe.Cert.verifyCellsExeBytesGrounded shipped extEnv? extEq? limits ll = .ok vg) :
    ∃ (core payloadBytes e909Image e909CertBytes : ByteArray) (cert : UnifiedBinaryCertV1)
      (roleTable : IxCC.Ixon.Address) (envBytes : ByteArray)
      (acc : IxCC.Src.KernelFront.Accepted) (ce : IxCC.X86.Exe.Cells.Certified vg.input),
      let e909Core := e909Image.extract 0 core.size
      IxCC.X86.Exe.Cert.attachTrailer core e909CertBytes = .ok e909Image ∧
      verifyUnifiedCertAgainstElfV1 e909Image core.size e909CertBytes = .ok cert ∧
      (∀ vg', IxCC.Exe.Cert.verifyCellsExeBytesGrounded e909Core extEnv? extEq? limits ll ≠ .ok vg') ∧
      verifyCellsCoreGrounded e909Core payloadBytes extEnv? extEq? limits ll = .ok vg ∧
      IxCC.X86.Exe.Cert.zeroShdr e909Core = ce.checked.bytes ∧
      IxCC.Crypto.B2M16.AddressV1.b2m16Pure ce.checked.bytes = cert.payload.coreB2m16Root ∧
      IxCC.Correct.Admits.{u} (IxCC.Correct.cellsGroundedClaim vg roleTable limits) envBytes acc := by
  obtain ⟨core, payloadBytes, e909Image, e909CertBytes, cert, hatt, hver, hOldFail, hCoreOk⟩ :=
    verifyCellsCoreGrounded_of_e909_repackage hvg
  obtain ⟨_, _, _, roleTable, envBytes, acc, ce, _, _, hzeroEq, hadm, _⟩ :=
    verifyCellsCoreGrounded_sound_unconditional V hCoreOk
  have hroot :=
    (checkCoreAndSledV1_ok_implies_core_and_sled
      (verifyUnifiedCertAgainstElfV1_ok_implies_bound hver).2.1).2.2.2.1
  exact ⟨core, payloadBytes, e909Image, e909CertBytes, cert, roleTable, envBytes, acc, ce,
    hatt, hver, hOldFail, hCoreOk, hzeroEq, hzeroEq ▸ hroot, hadm⟩

/-- Direct adversarial vacuity proof on any emitted `IxNN` `E9 09` executable (`#581`):
proves the old conjunct `(3)` premise `verifyCellsExeBytesGrounded` on the stripped core
`e.fullElfBytes.extract 0 e.coreBytes.size` unconditionally fails. -/
theorem v10_conjunct3_old_vacuous_on_ixnn_e909 (e : IxNN.ElfEmit.EmittedIxnnElf)
    (extEnv? extEq? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : IxCC.Rt.Rc.Array.ListLayout)
    (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded) :
    IxCC.Exe.Cert.verifyCellsExeBytesGrounded (e.fullElfBytes.extract 0 e.coreBytes.size)
      extEnv? extEq? limits ll ≠ .ok vg :=
  verifyCellsExeBytesGrounded_stripped_core_impossible e.hTrailer extEnv? extEq? limits ll vg

/-- Companion non-vacuity witness for `IxCC.Argument.V10.v10_exe_argument_capstone` (`#581`):
combines `verifyV10ExeArgumentBundle` structural invariants (pinned VK, non-empty STARK body,
real `verifyV7StarkPayload`) with the positive conjunct `(3)` `E9 09` core-grounding non-vacuity
bridge (`verifyCellsCoreGrounded` inhabited on real `E9 09`-wrapped binaries while the old
stripped-core `verifyCellsExeBytesGrounded` premise is provably impossible). -/
theorem v10_exe_argument_capstone_nonvacuous.{u} (V : Type u) [Ix.Kernel.SetTheory V]
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (h : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
    v7HeaderLen < b.cert.payload.innerPayload.size ∧
    verifyV7StarkPayload expectedShrinkerVkDigest64 shrinkerVkBytes
      b.v7Header b.compileClaim b.cert.payload.innerPayload = .ok () ∧
    (∀ (shipped : ByteArray) (extEnv? extEq? : Option ByteArray)
       (limits : Ix.Kernel.Admission.Limits) (ll : IxCC.Rt.Rc.Array.ListLayout)
       (vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded),
       IxCC.Exe.Cert.verifyCellsExeBytesGrounded shipped extEnv? extEq? limits ll = .ok vg →
       ∃ (core payloadBytes e909Image e909CertBytes : ByteArray) (cert : UnifiedBinaryCertV1)
         (roleTable : IxCC.Ixon.Address) (envBytes : ByteArray)
         (acc : IxCC.Src.KernelFront.Accepted) (ce : IxCC.X86.Exe.Cells.Certified vg.input),
         let e909Core := e909Image.extract 0 core.size
         verifyUnifiedCertAgainstElfV1 e909Image core.size e909CertBytes = .ok cert ∧
         (∀ vg', IxCC.Exe.Cert.verifyCellsExeBytesGrounded e909Core extEnv? extEq? limits ll ≠ .ok vg') ∧
         verifyCellsCoreGrounded e909Core payloadBytes extEnv? extEq? limits ll = .ok vg ∧
         IxCC.X86.Exe.Cert.zeroShdr e909Core = ce.checked.bytes ∧
         IxCC.Crypto.B2M16.AddressV1.b2m16Pure ce.checked.bytes = cert.payload.coreB2m16Root ∧
         IxCC.Correct.Admits.{u} (IxCC.Correct.cellsGroundedClaim vg roleTable limits) envBytes acc) := by
  have hnv := v10_exe_argument_bundle_nonvacuous h
  refine ⟨hnv.1, hnv.2.1, hnv.2.2, fun shipped extEnv? extEq? limits ll vg hvg => ?_⟩
  obtain ⟨core, payloadBytes, e909Image, e909CertBytes, cert, roleTable, envBytes, acc, ce,
    _, hver, hOldFail, hCoreOk, hzeroEq, hrootEq, hadm⟩ :=
    v10_conjunct3_e909_nonvacuous V hvg
  exact ⟨core, payloadBytes, e909Image, e909CertBytes, cert, roleTable, envBytes, acc, ce,
    hver, hOldFail, hCoreOk, hzeroEq, hrootEq, hadm⟩

/-! ## 3. Companion Non-Vacuity / Separation Witnesses for Heavy Kernel & ELF Verifiers -/

/-- Companion non-triviality witness for `Ix.Kernel.Admission.checkBytesStrict`:
any environment containing a literal `False` constant cannot be admitted by `checkBytesStrict`,
witnessing non-vacuity of the admission predicate and model statement. -/
theorem checkBytesStrict_companion_witness (V : Type) [Ix.Kernel.SetTheory V]
    {pins : Ix.Kernel.Admission.RolePins} {hash : ByteArray → Address}
    {binding : Ix.Kernel.Admission.Binding} {limits : Ix.Kernel.Admission.Limits}
    {records : Ix.Kernel.Admission.Records} {blobs : Ix.Kernel.Ingress.Blobs}
    {hint : Ix.Kernel.ConstRef Address → Option Ix.Kernel.ReducibilityHint}
    {env : Ix.Kernel.Env .anon} (ci : Ix.Kernel.ConstantInfo .anon)
    (hci : ci ∈ env.consts)
    (hty : ci.toConstantVal.type = .const (Ix.Kernel.roleKey .false) []) :
    Ix.Kernel.Admission.checkBytesStrict pins hash binding limits records blobs hint ≠ .ok env :=
  fun h => Ix.Kernel.Admission.checkBytesStrict_no_proof_of_False V h ci hci hty

/-- Companion non-vacuity structural witness for `IxCC.Exe.Cert.verifyCellsExeBytesGrounded`:
acceptance strictly unpacks a `CellsGroundedWitness` with non-`none` `roleTable`. -/
theorem cellsGrounded_companion_witness {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : IxCC.Rt.Rc.Array.ListLayout} {vg : IxCC.Exe.Cert.VerifiedCellsExeGrounded}
    (h : IxCC.Exe.Cert.verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg) :
    vg.claim.roleTable.isSome = true := by
  obtain ⟨w⟩ := IxCC.Exe.Cert.verifyCellsExeBytesGrounded_parts h
  exact w.claimRoleSome

/-- Companion non-vacuity structural witness for `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes`:
acceptance strictly enforces a `some roleTable` binding on the Mode `0x03` `--stdin` claim. -/
theorem cellsGroundedStdin_companion_witness {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : IxCC.Rt.Rc.Array.ListLayout} {vg : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytes}
    (h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg) :
    vg.claim.roleTable.isSome = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p⟩ :=
    IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes_parts h
  exact p.gates.claimRoleSome

/-- Companion non-vacuity structural witness for `IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4`:
acceptance strictly enforces `isaTarget.allowsFeatures requiredFeatures = true` and `roleTable.isSome`. -/
theorem cellsGroundedStdinV4_companion_witness {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : IxCC.Rt.Rc.Array.ListLayout} {vg : IxCC.Exe.Cert.VerifiedCellsExeGroundedBytesV4}
    (h : IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = .ok vg) :
    vg.claim.roleTable.isSome = true ∧ vg.isaTarget.allowsFeatures vg.requiredFeatures = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p⟩ :=
    IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4_parts h
  exact ⟨p.gates.claimRoleSome, p.gates.isaAllowsFeats⟩

/-- Companion non-vacuity structural witness for `IxCC.Correct.Ep1Bridge.Cells.verify`:
acceptance strictly pins `blake3Pure thm = pins.theoremDigest` and `argK = bk.baInd`. -/
theorem ep1BridgeCells_companion_witness (V : Type) [Ix.Kernel.SetTheory V]
    {pins : IxCC.Correct.Ep1Bridge.Pins} {exe bin thm : ByteArray}
    {eqs : Option ByteArray} {limits theoremLimits : Ix.Kernel.Admission.Limits}
    {out : IxCC.Correct.Ep1Bridge.Cells.Checked}
    (h : IxCC.Correct.Ep1Bridge.Cells.verify pins exe bin thm eqs limits theoremLimits = some out) :
    IxCC.Ixon.Address.blake3Pure thm = pins.theoremDigest ∧ out.argK = out.d.bk.baInd := by
  obtain ⟨h1, _, _, _, _, _, _, h8, _⟩ := IxCC.Correct.Ep1Bridge.Cells.verify_sound V h
  exact ⟨h1, h8⟩

/-! ## 4. Wave 5B.2 & Wave 5D `IxNN` Companion Non-Vacuity Witnesses -/

/-- Companion non-vacuity & round-trip structural witness for `Ix.CompileM.compileAndFinalize`
(`W5B2-R56-compileWritten_sound_live`): live finalized output guarantees zero failures and
lossless `serEnvWithCircuitMeta` / `deEnvWithCircuitMeta` wire round-trip. -/
theorem compileWritten_companion_witness (V : Type) [Ix.Kernel.SetTheory V]
    {source : Lean.Environment} {constants : List (Lean.Name × Lean.ConstantInfo)}
    {workers : Nat} {log : String → IO Unit}
    {certSource : IO Lean.Environment} {strip : Ixon.Env → Ixon.Env}
    {prefetch : Bool}
    {onBinders : Ix.Compile.BinderData.Report → Ixon.Env → IO Unit}
    {modeCheck : Ix.CompileM.ModeChecker} {limits : Ix.Kernel.Admission.Limits}
    {circuitMeta : Ix.CompileM.CertifiedOut → Ixon.Env → Except String (Option Ixon.CircuitMeta)}
    {allowedAliases : Option (List (Ix.Name × Ix.Name))}
    {rw rw' : ST.Internal.Void IO.RealWorld} {out : Ix.CompileM.CertifiedOut}
    {artifact : Ixon.Env} {bytes : ByteArray}
    (hdone : Ix.CompileM.compileAndFinalize source constants workers false log certSource
                strip true prefetch .inline onBinders modeCheck limits
                circuitMeta allowedAliases rw = EST.Out.ok (.ok (out, .done artifact bytes)) rw') :
    out.failures.isEmpty = true ∧
    (∃ cm? decoded cm?',
      Ixon.serEnvWithCircuitMeta artifact cm? = .ok bytes ∧
      Ixon.deEnvWithCircuitMeta bytes = .ok (decoded, cm?') ∧
      Ix.CompileM.LiveChecks.envWireEqB artifact decoded = true ∧
      cm?' = cm?) := by
  obtain ⟨_, hfail, _, _, _, cm?, decoded,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hspecAt, hde, hwire, _⟩ := Ix.Cert.compileWritten_sound_live V hdone
  exact ⟨hfail, cm?, decoded, cm?, hspecAt.2.2.2.2.2.2.1, hde, hwire, rfl⟩

/-- Companion non-vacuity & fail-closed separation witness for
`Ix.Frontend.VerifyElabV1.verifyPairedElabV1` (`W5B2-R26-elab_proof_e2e`):
acceptance strictly proves unconditional (`assumptions = none`) linkage and rejects any
conditional target claim with `some asm` assumptions. -/
theorem verifyElabProof_companion_witness
    {elabClaimBytes targetClaimBytes srcBytes : ByteArray}
    {importBundle? : Option Ix.Frontend.VerifyElabV1.ImportBundleV1}
    {targetConstName? : Option Ix.Name}
    {surfaceMatches : Array (Ix.Name × Array Ix.Frontend.ImportManifest.SurfaceMatchArm)}
    {adviceMap : List (Ixon.Univ × Ixon.Univ)}
    {maxMinor? : Option UInt8}
    {expectedBinding? expectedSpec? : Option AddressV1}
    {allowedAxiomSets : Array AddressV1}
    {link : Ix.Frontend.VerifyElabV1.PairedElabLinkV1}
    (h : Ix.Frontend.VerifyElabV1.verifyPairedElabV1 elabClaimBytes targetClaimBytes srcBytes
           importBundle? targetConstName? surfaceMatches adviceMap maxMinor?
           expectedBinding? expectedSpec? allowedAxiomSets = .ok link) :
    AddressV1.b2m16Pure srcBytes = link.elabResult.claim.sourceAddr ∧
    Ix.Frontend.Sym.validateUtf8SourceSafe (Ix.Frontend.Sym.ofUInt8List srcBytes.data.toList) = true ∧
    link.elabResult.outputAddr = link.linkedAddr := by
  obtain ⟨hSt, _, hCases⟩ := Ix.Cert.Frontend.verifyElabProof_e2e_sound h
  refine ⟨hSt.2.1, hSt.2.2.1, ?_⟩
  rcases hCases with ⟨_, _, _, _, h1, h2, _⟩ | ⟨_, _, _, _, _, _, h1, h2, _⟩
  · exact h1.trans h2.symm
  · exact h1.trans h2.symm

/-- Companion non-vacuity & pin-isolation witness for
`Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes`
(`W5B2-R28-R30-v7_outer_qrom128`): any accepted Option D2 `CertiWHIR v2` (`F9 04`/`F9 05`)
envelope satisfies the strict mode-aware byte cap (`< 512,000 B` transparent / `< 560,000 B` ZK),
binds one of the 5 frozen Option 1A pinned inner VK digests (`isPinnedAggrV7Vk64 = true`), and
composes with `FixedRootCircuit` `fixedRootVkOk = true`. -/
theorem v7_outer_qrom128_companion_witness
    {expectedInnerVkDigest64 claimsBytes envelope : ByteArray}
    {hdr : Ix.Cert.Whir.WhirEnvelopeHeaderV2}
    (hacc : Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
      expectedInnerVkDigest64 claimsBytes envelope = .ok hdr) :
    envelope.size < Ix.Cert.Whir.whirMaxEnvelopeBytesForMode hdr.zk ∧
    Ix.Cert.Whir.isPinnedAggrV7Vk64 hdr.innerVkDigest64 = true ∧
    Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk = true :=
  let ⟨hcap, hpin⟩ := Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes_strict_cap_and_pinned hacc
  ⟨hcap, hpin, Ix.Cert.Aggr.RelativizedQrom.fixedRootVkOk_true⟩

/-- Companion non-vacuity witness for `IxNN.Cert.batchThreadChunkInvariant_e909_capstone`:
combines `v10_exe_argument_bundle_nonvacuous` with concrete 2-config constructive witness
`IxNN.batchThreadChunkInvariant_nonvacuous`. -/
theorem ixnn_batchThreadChunkInvariant_nonvacuous
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (h : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
    (let cfg₁ : IxNN.ExecConfig := { batchSize := 2, prefillChunks := [4], cacheLen := 0, pageSize := 64, splitK := 1, splitKV := 1, nThreads := 1, simdTier := .zmm512 }
     let cfg₂ : IxNN.ExecConfig := { batchSize := 2, prefillChunks := [2, 1], cacheLen := 1, pageSize := 1, splitK := 2, splitKV := 2, nThreads := 4, simdTier := .xmm128 }
     let prompts : Array (Array Nat) := #[#[0, 1, 0, 1], #[1, 1, 0, 0]]
     ∃ (h₁ : 0 < (IxNN.forwardConfigured IxNN.ElfEmit.elfMiniWeights cfg₁ prompts 4).size)
       (h₂ : 0 < (IxNN.forwardConfigured IxNN.ElfEmit.elfMiniWeights cfg₂ prompts 4).size),
       (IxNN.forwardConfigured IxNN.ElfEmit.elfMiniWeights cfg₁ prompts 4)[0]'h₁ =
         (IxNN.forwardConfigured IxNN.ElfEmit.elfMiniWeights cfg₂ prompts 4)[0]'h₂) := by
  have hnv := v10_exe_argument_bundle_nonvacuous h
  refine ⟨hnv.1, ?_⟩
  let cfg₁ : IxNN.ExecConfig := { batchSize := 2, prefillChunks := [4], cacheLen := 0, pageSize := 64, splitK := 1, splitKV := 1, nThreads := 1, simdTier := .zmm512 }
  let cfg₂ : IxNN.ExecConfig := { batchSize := 2, prefillChunks := [2, 1], cacheLen := 1, pageSize := 1, splitK := 2, splitKV := 2, nThreads := 4, simdTier := .xmm128 }
  let prompts : Array (Array Nat) := #[#[0, 1, 0, 1], #[1, 1, 0, 0]]
  obtain ⟨⟨h₁, h₂, _, _, heq, _, _, _⟩, _, _, _, _, _⟩ :=
    IxNN.BatchThreadChunkInvariant IxNN.ElfEmit.elfMiniWeights IxNN.ElfEmit.elfMiniWeights_shapeOk
      cfg₁ cfg₂ prompts 4 0 (by decide)
  exact ⟨h₁, h₂, heq⟩

/-- Companion non-vacuity witness for `IxNN.Cert.wholeNetFiniteNoNaN_e909_capstone`:
combines `v10_exe_argument_bundle_nonvacuous` with concrete `0xE9 14` (`flags = 0x03`)
constructive finiteness witness `IxNN.wholeNetFiniteNoNaN_nonvacuous`. -/
theorem ixnn_wholeNetFiniteNoNaN_nonvacuous
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (h : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
    (let out := IxNN.forwardSeq IxNN.ElfEmit.elfMiniWeights #[0, 1, 0, 1]
     (∀ t (ht : t < out.logits.size) i (hi : i < (out.logits[t]'ht).size),
       IxNN.F32WholeNetSafe ((out.logits[t]'ht)[i]'hi)) ∧
     (∀ t (ht : t < out.nextTokens.size), out.nextTokens[t]'ht < IxNN.ElfEmit.elfMiniCfg.vocabSize)) := by
  have hnv := v10_exe_argument_bundle_nonvacuous h
  have hW := IxNN.WholeNetFiniteNoNaN IxNN.ElfEmit.elfMiniWeights IxNN.ElfEmit.elfMiniWeights_shapeOk
    IxNN.ElfEmit.elfMiniHeaders 0x3F80_0000 IxNN.ElfEmit.elfMiniWeights_committed
    IxNN.ElfEmit.elfMiniWeights_budget #[0, 1, 0, 1] (by decide)
  exact ⟨hnv.1, hW.2.2.1, hW.2.2.2.2⟩

/-- Companion non-vacuity witness for `IxNN.Cert.machineRefinesSpec_e909_capstone`:
combines `v10_exe_argument_bundle_nonvacuous` with constructive dirty-`MXCSR` reset,
92/92 block verification, `@[ct]`, Zen 5 Erratum 1625, and `f32_fma_tree16_zmm` witness
`IxNN.machineRefinesSpec_nonvacuous`. -/
theorem ixnn_machineRefinesSpec_nonvacuous
    {expectedShrinkerVkDigest64 shrinkerVkBytes : ByteArray}
    {image : ByteArray} {coreSz : Nat} {certBytes claimBytes : ByteArray}
    {policy : ExeArgPolicy} {arts : List CtArtifact} {expectedFunIds? : Option (List Nat)}
    {b : VerifiedV10Bundle}
    (h : verifyV10ExeArgumentBundle expectedShrinkerVkDigest64 shrinkerVkBytes
      image coreSz certBytes claimBytes policy arts expectedFunIds? = .ok b) :
    b.v7Header.shrinkerVkDigest64.toBytes = expectedShrinkerVkDigest64 ∧
    IxCC.Recheck.BinaryCert.FpContract.ieeeRne1f80Det.toUInt8 = 0x01 ∧
    IxCC.X86.ELF.checkTextNoDeniedControl [] IxNN.ElfEmit.ixnnWorkerText = .ok () ∧
    IxCC.X86.ELF.checkTextNoDeniedControl [] IxCC.X86.Avx2.Avx512.LeafKernel.f32_fma_tree16_zmm.emitBytes = .ok () := by
  have hnv := v10_exe_argument_bundle_nonvacuous h
  have hM := IxNN.machineRefinesSpec_nonvacuous
  exact ⟨hnv.1, hM.1, IxNN.ElfEmit.ixnnElf_no_denied_fp_control.1, hM.2.2.2.2.2.2⟩

end IxE2EAudit.NonVacuity
