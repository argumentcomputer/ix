import IxCC.Exe.Cells.BytesExe
import IxCC.Exe.Cert.CellsGrounded
import IxCCCorrect.VerifySoundStdinA
import IxCCCorrect.GroundArrayL
import IxCCCorrect.GroundExt
import IxCCCorrect.CellsGroundedSound

/-!
# End-to-End Shipped Soundness for Mode `0x03` Counted-Cells `--stdin` Executables
(`IxCCCorrect.CellsGroundedBytesSound`)

Proves unconditional end-to-end kernel-meaning soundness (`ReadsClaim ∧ LayoutIs ∧ Tier1Stdin ∧
Tier2`) and source trap-freedom directly from an accepted Mode `0x03` (`isStdin := true`)
counted-cells standard-input verification
`IxCC.Exe.Cert.verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg`, across
BOTH unoptimized (`runCellsBytes`) and `--opt` + GC (`runOptCellsBytes`) replay paths and BOTH
native-array (`cellsUsesNativeBytes = true`) and cons-list (`cellsUsesNativeBytes = false`)
`ByteArray` layouts, with ZERO `hnoTrap` or `hroleSome` hypotheses.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Grounding
open IxCC.Sem (Obs Result Lang Sim Behaviour)
open IxCC.Recheck.RcReplay (CellsCert CellsOptCert CellsFront CellsArtifact
  CellsReplayBytesEntriesCover treeViewOf runCellsBytes runOptCellsBytes
  runCellsBytes_parts runOptCellsBytes_parts)
open IxCC.Cfg.Rc.Proof.Array.Cells (NatLibEqns cellsEntriesCover_of_admission)
open IxCC.Exe.Cert (VerifiedCellsExeGroundedBytes CellsGroundedPayload
  CellsGroundedBytesProofs CellsGroundedCert cellsGroundedPolicy resolveCellsEnvBytes
  verifyCellsExeBytesGroundedBytes verifyCellsExeBytesGroundedBytes_parts)
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Cert

universe u

/-- Public `Claim` reconstructed by the Mode `0x03` grounded counted-cells stdin verifier,
including the kernel admission resource limits. -/
def cellsGroundedStdinClaim (vg : VerifiedCellsExeGroundedBytes) (roleTable : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits) : Claim := {
    env := vg.claim.env
    roleTable
    target := vg.claim.target
    exeCore := Ixon.Address.replicate 0
    platform := .x86_64Linux
    abi := vg.abi
    policy := vg.claim.policy
    resources := {
      stack := vg.layout.stack
      region := vg.layout.region
      stackBound := none
      heapBound := none
    }
    kernelLimits := limits
    checker := Ixon.Address.replicate 0
    tiers := { functional := true, safety := true, total := false }
  }

/-- Discharge `CellsReplayBytesEntriesCover` from semantic `NatLibEqns` in one step via
`cellsEntriesCover_of_admission`. -/
theorem cellsReplayBytesEntriesCover_of_natLibEqns {cfg : Recheck.Config}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} (heq : NatLibEqns a.fir a.slow) :
    CellsReplayBytesEntriesCover cfg ll a :=
  fun adm _ => cellsEntriesCover_of_admission adm heq _ _

private theorem cellsGroundedBytes_witness_rootsEq {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedBytes}
    {coreSz : Nat} {payloadBytes : ByteArray} {payload : CellsGroundedPayload}
    {envBytes eqRaw : ByteArray} {hints : Src.Hints} {inp0 : Recheck.Input}
    {lib : Recheck.NatLib.Prepared} {cfg : Recheck.Config}
    {ce : X86.Exe.Bytes.Certified vg.input} {root0 : Recheck.Root}
    {k' : Src.KernelFront.Kernel}
    (p : CellsGroundedBytesProofs exe extEnv? limits ll vg
      coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k') :
    vg.art.roots = Recheck.rootsOf cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
      ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))) := by
  rcases p.replay with ⟨-, _, _, -, -, hrun⟩ | ⟨-, _, _, -, -, hrun⟩
  · obtain ⟨_, _, hp⟩ := runCellsBytes_parts hrun
    exact hp.rootsEq
  · obtain ⟨_, _, _, hp⟩ := runOptCellsBytes_parts hrun
    exact hp.rootsEq

private theorem cellsGroundedBytes_witness_frontOk {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedBytes}
    {coreSz : Nat} {payloadBytes : ByteArray} {payload : CellsGroundedPayload}
    {envBytes eqRaw : ByteArray} {hints : Src.Hints} {inp0 : Recheck.Input}
    {lib : Recheck.NatLib.Prepared} {cfg : Recheck.Config}
    {ce : X86.Exe.Bytes.Certified vg.input} {root0 : Recheck.Root}
    {k' : Src.KernelFront.Kernel}
    (p : CellsGroundedBytesProofs exe extEnv? limits ll vg
      coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k') :
    ∃ c : CellsCert,
      Recheck.RcReplay.runCellsFront cfg lib.input.program c
        lib.entries lib.nUser lib.diags ll = .ok vg.art.front := by
  rcases p.replay with ⟨-, c, _, -, -, hrun⟩ | ⟨-, c, _, -, -, hrun⟩
  · obtain ⟨_, _, hp⟩ := runCellsBytes_parts hrun
    exact ⟨c, hp.frontOk⟩
  · obtain ⟨_, _, _, hp⟩ := runOptCellsBytes_parts hrun
    exact ⟨c.cells, hp.frontOk⟩

private theorem cellsGroundedBytes_witness_entriesCover (V : Type u) [SetTheory V]
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedBytes}
    {coreSz : Nat} {payloadBytes : ByteArray} {payload : CellsGroundedPayload}
    {envBytes eqRaw : ByteArray} {hints : Src.Hints} {inp0 : Recheck.Input}
    {lib : Recheck.NatLib.Prepared} {cfg : Recheck.Config}
    {ce : X86.Exe.Bytes.Certified vg.input} {root0 : Recheck.Root}
    {k' : Src.KernelFront.Kernel}
    (p : CellsGroundedBytesProofs exe extEnv? limits ll vg
      coreSz payloadBytes payload envBytes eqRaw hints inp0 lib cfg ce root0 k') :
    CellsReplayBytesEntriesCover cfg ll vg.art := by
  obtain ⟨M⟩ := acceptedEnv_model V lib.input.kernel.acc
  have hnoTrapLib : ∀ ent ∈ lib.entries, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run vg.art.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap := by
    have hnt := (groundNatEntriesTB_sound p.groundNatTB V).2
    intro ent hmem _ ns hns fuel
    exact hnt ent.op ent.entry ent.thm (List.mem_map.mpr ⟨ent, hmem, rfl⟩) ns hns fuel
  have hOk : NatLibEntriesOk vg.art.src lib.entries :=
    natLibEntriesOk_of_shapeT p.gates.shapeOkT p.gates.boolEnumOk p.gates.entriesArityOk
      (cellsEntriesShapeOk_spec p.gates.entriesShapeOk) hnoTrapLib
  obtain ⟨cF, hfrontOk⟩ := cellsGroundedBytes_witness_frontOk p
  have heq : NatLibEqns vg.art.fir vg.art.slow :=
    cellsFront_natLibEqns_of_front_ground hfrontOk M
      (cellsEntriesRootsOk_spec p.gates.entriesRootsOk) p.groundNat hOk
  intro _ _ _ _ adm _
  exact cellsEntriesCover_of_admission adm heq _ _

/-- **Source trap-freedom for every accepted Mode `0x03` counted-cells `--stdin` executable**:
on every byte stream `bs : List UInt8`, the canonical `ByteArray` argument evaluates without
trapping under `Src.run`. -/
theorem verifyCellsExeBytesGroundedBytes_noTrap (V : Type u) [SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedBytes}
    (h : verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg) :
    ∃ root, vg.art.src.roots.head? = some (vg.claim.target, root) ∧
      ∀ (bs : List UInt8) (vBa : Src.Value),
        Recheck.srcByteArray? vg.art.src vg.ids
          (.val (.irr (some (.const vg.ids.u8Ind [])) [] []))
          (.val (.irr (some (.const vg.ids.u8Ind [])) [] [])) bs = some vBa →
        ∀ fuel, IxCC.Src.run vg.art.src fuel root [vBa] ≠ .trap := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p⟩ := verifyCellsExeBytesGroundedBytes_parts h
  exact (groundShapeCheckStdinATB_sound p.groundStdinATB V).2

/-- **End-to-end shipped kernel-meaning soundness of Mode `0x03` counted-cells `--stdin`
verification (`verifyCellsExeBytesGroundedBytes`) at any kernel `limits`** (across unoptimized
`runCellsBytes` and optimized + GC `runOptCellsBytes`, and both native-array and cons-list
`ByteArray` layouts, with zero `hnoTrap` hypothesis). Supplying an external closure forces those
exact bytes. -/
theorem correctCellsGroundedShippedStdin_reading (V : Type u) [SetTheory V] {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {vg : VerifiedCellsExeGroundedBytes}
    {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg)
    (hroleSome : vg.claim.roleTable = some roleTable) :
    ∃ (envBytes : ByteArray) (addrs : BytesAddrs) (r : EnvReading),
      (∀ b, extEnv? = some b → envBytes = b) ∧
      vg.abi.convention = .stdinBytes addrs ∧
      let claim := cellsGroundedStdinClaim vg roleTable limits
      ReadsClaim claim envBytes r ∧ LayoutIs claim exe ∧
      Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe := by
  obtain ⟨coreSz, payloadBytes, payload, envBytes, eqRaw, hints, inp0, lib, cfg, ce, root0, k', p⟩ :=
    verifyCellsExeBytesGroundedBytes_parts h
  have hgs : groundShapeCheckStdinA lib.input.kernel vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) vg.ids
      vg.shapeCert vg.claim.target = .ok vg.abi :=
    groundShapeCheckStdinATB_A p.groundStdinATB
  obtain ⟨addrs, dBa, root, res, hconv, hok, hcertOk, hroot, hres, hshape⟩ :=
    groundShapeCheckStdinA_sound hgs
  let claim := cellsGroundedStdinClaim vg roleTable limits
  obtain ⟨r1, ids1, sig, idx, ctors, hhead1, -, -, hrty1, -, -, hinpEq⟩ :=
    IxCC.Exe.Bytes.Cells.exeInputBytes_spec p.exeInputBytes
  have hrEq : r1 = root0 := Option.some.inj (hhead1.symm.trans p.rootHead)
  subst r1
  have hlay : vg.input.layout = claim.layout := by
    rw [hinpEq]; rfl
  have hlayShipped : LayoutIs claim exe := layoutIs_trailer_bytes hlay ce p.trailerOk
  have hag := execAgree_trailer p.trailerOk
  have haccEq : lib.input.kernel.acc = inp0.kernel.acc := natLib_prepare_acc p.prepare
  have hroleEq : inp0.env.bindingAddress = some claim.roleTable := by
    dsimp only [claim, cellsGroundedStdinClaim]
    rw [p.roleTable, hroleSome]
  have hkey0 : keyOf inp0.kernel.acc claim.target ≠ none := by
    rw [← haccEq]; exact hok.target_key
  have hadm : Admits.{u} claim envBytes lib.input.kernel.acc := by
    rw [haccEq]
    exact admits_of_ingressHints.{u} p.ingress p.envRoot hroleEq hkey0
  have hsysConv : claim.abi.sysAllowed = SysAllowedStdin := by
    unfold Abi.sysAllowed; dsimp only [claim, cellsGroundedStdinClaim]; rw [hconv]
  have hread : ReadsClaim claim envBytes lib.input.kernel.acc := by
    obtain ⟨env, hd, hr, hb, hrE, -⟩ := hadm
    exact ⟨env, hd, hr, hb, hrE⟩
  have hpin : ∀ b, extEnv? = some b → envBytes = b := by
    intro b hb
    have hresE := p.resolveEnv
    rw [hb] at hresE
    unfold resolveCellsEnvBytes at hresE
    dsimp only at hresE
    split at hresE <;> cases hresE
    rfl
  have hrootsEq := cellsGroundedBytes_witness_rootsEq p
  have hheadRows : (Recheck.rootsOf cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
      ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))))[0]? =
      some root0 := by
    rw [← hrootsEq, ← List.head?_eq_getElem?]
    exact p.rootHead
  obtain ⟨_, addr', _, _, _, hrow, hrtyDef⟩ := Recheck.rootsOf_get_const hheadRows
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  have hsrcHead0 : vg.art.src.roots.head? = some (addr', root0.const) := by
    rw [List.head?_eq_getElem?]; exact hsrc0
  have hconstEq : root0.const = root :=
    (Prod.mk.inj (Option.some.inj (hsrcHead0.symm.trans hroot))).2
  have hviewNat : Recheck.resultTy vg.art.src root = some .nat →
      ∀ n : Nat, treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0 (some (.nat n)) ≠ none := by
    intro hnat
    have htyNat : root0.ty = some ({}, Rt.FoTy.nat) := by
      rw [hrtyDef, hconstEq]
      unfold Recheck.rootTy
      rw [hnat]
    rw [htyNat] at hrty1
    cases hrty1
  refine ⟨envBytes, addrs, lib.input.kernel.acc, hpin, hconv, hread, hlayShipped, ?_⟩
  have hcov : CellsReplayBytesEntriesCover cfg ll vg.art :=
    cellsGroundedBytes_witness_entriesCover V p
  rcases p.replay with ⟨-, c, _, -, -, hrun⟩ | ⟨-, c, _, -, -, hrun⟩
  · exact finishStdinShippedPath.{u} p.trailerOk hadm hsysConv hok hcertOk hroot hres hshape
      (viewNat_treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) hviewNat
      (fun pArr pList {_ _ _} hload habNH heq =>
        IxCC.Exe.Bytes.Cells.byte_exe_trailer_allT hrun hcov p.exeInputBytes p.writeChecked
          p.rootHead p.idsEq pArr pList hag hload habNH heq)
  · exact finishStdinShippedPath.{u} p.trailerOk hadm hsysConv hok hcertOk hroot hres hshape
      (viewNat_treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) hviewNat
      (fun pArr pList {_ _ _} hload habNH heq =>
        IxCC.Exe.Bytes.Cells.byte_exe_opt_trailer_allT hrun hcov p.exeInputBytes p.writeChecked
          p.rootHead p.idsEq pArr pList hag hload habNH heq)

/-- **Unconditional Mode `0x03` counted-cells `--stdin` shipped soundness**: discharges even
`roleTable` directly from the Mode `0x03` verifier gate (zero extra hypotheses). -/
theorem correctCellsGroundedShippedStdin_unconditional (V : Type u) [SetTheory V] {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {vg : VerifiedCellsExeGroundedBytes}
    (h : verifyCellsExeBytesGroundedBytes exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (addrs : BytesAddrs) (r : EnvReading),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      vg.abi.convention = .stdinBytes addrs ∧
      let claim := cellsGroundedStdinClaim vg roleTable limits
      ReadsClaim claim envBytes r ∧ LayoutIs claim exe ∧
      Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p⟩ := verifyCellsExeBytesGroundedBytes_parts h
  cases hrt : vg.claim.roleTable with
  | none => have hne := p.gates.claimRoleSome; rw [hrt] at hne; cases hne
  | some roleTable =>
    obtain ⟨envBytes, addrs, r, hpin, hconv, hread, hlay, h1, h2⟩ :=
      correctCellsGroundedShippedStdin_reading V h hrt
    exact ⟨roleTable, envBytes, addrs, r, rfl, hpin, hconv, hread, hlay, h1, h2⟩

/-- info: 'IxCC.Correct.verifyCellsExeBytesGroundedBytes_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsExeBytesGroundedBytes_noTrap

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdin_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdin_reading

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdin_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdin_unconditional

end IxCC.Correct
