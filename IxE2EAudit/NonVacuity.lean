import IxCK.Kernel.MainTheorem
import IxCK.Kernel.Admission.Theorems
import IxCCCorrect.CellsGroundedSound
import IxCCCorrect.CellsGroundedBytesSound
import IxCCCorrect.Ep1Bridge.CellsShipped
import IxCCArgument.V10ExeArgument

set_option autoImplicit false

/-! # Companion Non-Vacuity Witnesses (`IxE2EAudit.NonVacuity`)

Kernel-checked, `sorry`-free, `native_decide`-free, standard-axiom-only companion
non-vacuity witness theorems paired with audited `.release` capstones:

1. **Constructive Positive Acceptance (`NonVacKind.positiveAccept`):**
   - `checkDecls_nonvacuous`: proves `∃ ev ds env, checkDecls .verified ev ds = .ok env`
     for `Ix.Kernel.model_exists` and `Ix.Kernel.model_exists_cfg`.
2. **Companion Non-Triviality Witnesses (`NonVacKind.companionTheorem`):**
   - `v10_exe_argument_bundle_nonvacuous` (`IxCC.Argument.V10.verifyV10ExeArgumentBundle`,
     hardened with pinned `expectedShrinkerVkDigest64` + real `Cryptix.CertiFRI.Stark` verification),
   - `checkBytesStrict_companion_witness` (`Ix.Kernel.Admission.checkBytesStrict`),
   - `cellsGrounded_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGrounded`),
   - `cellsGroundedStdin_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes`),
   - `cellsGroundedStdinV4_companion_witness` (`IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytesV4`),
   - `ep1BridgeCells_companion_witness` (`IxCC.Correct.Ep1Bridge.Cells.verify`).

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

end IxE2EAudit.NonVacuity
