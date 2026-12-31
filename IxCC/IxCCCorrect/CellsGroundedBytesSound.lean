import IxCC.Exe.Cells.BytesExe
import IxCC.Exe.Cert.CellsGrounded
import IxCCCorrect.VerifySoundStdinA
import IxCCCorrect.GroundArrayL
import IxCCCorrect.GroundExt
import IxCCCorrect.CellsGroundedSound

/-!
# End-to-End Shipped Soundness for Mode `0x03` & Mode `0x04` Counted-Cells `--stdin` Executables
(`IxCCCorrect.CellsGroundedBytesSound`)

Proves unconditional end-to-end kernel-meaning soundness (`ReadsClaim ∧ LayoutIs ∧ Tier1Stdin ∧
Tier2`) and source trap-freedom directly from an accepted Mode `0x03` or Mode `0x04`
(`isStdin := true`) counted-cells standard-input verification
(`verifyCellsExeBytesGroundedBytes{,WithExterns}` and
`verifyCellsExeBytesGroundedBytesV4{,WithExterns}`), across BOTH unoptimized (`runCellsBytes`)
and `--opt` + GC (`runOptCellsBytes`) replay paths and BOTH native-array
(`cellsUsesNativeBytes = true`) and cons-list (`cellsUsesNativeBytes = false`) `ByteArray`
layouts, with ZERO `hnoTrap` or `hroleSome` hypotheses.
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
  verifyCellsExeBytesGroundedBytes verifyCellsExeBytesGroundedBytes_parts
  verifyCellsExeBytesGroundedBytesWithExterns verifyCellsExeBytesGroundedBytesWithExterns_refines
  VerifiedCellsExeGroundedBytesV4 CellsGroundedPayloadV4 CellsGroundedBytesProofsV4
  verifyCellsExeBytesGroundedBytesV4 verifyCellsExeBytesGroundedBytesV4_parts
  verifyCellsExeBytesGroundedBytesV4WithExterns
  verifyCellsExeBytesGroundedBytesV4WithExterns_refines requiredIsaOf)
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

private theorem layoutIs_trailer_bytes {claim : Claim} {inp : X86.Exe.Input}
    (hlay : inp.layout = claim.layout) (ce : X86.Exe.Bytes.Certified inp)
    {payload shipped : ByteArray} (hchk : checkTrailer ce.checked.bytes payload shipped = true) :
    LayoutIs claim shipped := by
  obtain ⟨parts, -, -, hf⟩ := ce.checked.valid
  obtain ⟨view, hparse, hhdr, hprog⟩ := hf.header
  have hpoff : 64 ≤ view.header.programOffset := by
    rw [congrArg X86.ELFRead.Header.programOffset hhdr]; exact Nat.le_refl 64
  obtain ⟨view', hparse', -, hprog', -, -, -, -⟩ := read_parse_trailer hchk hparse hpoff
  have hpos : 0 < ce.checked.plan.placement.fileSize := by
    have h64 := (checked_offsets_ge64 ce.checked).2.2
    have hfs : ce.checked.plan.placement.fileSize =
        ce.checked.plan.placement.shellOffset + ce.checked.plan.placement.shellSize := rfl
    omega
  refine ⟨by rw [← hlay]; exact ce.layoutOk, view', hparse', ?_⟩
  rw [hprog', hprog, X86.Exe.programHeadersFor_zeroFilled_filter hpos]
  show inp.layout.segments = claim.layout.segments
  rw [hlay]

private theorem sysAllowedStdin_prefix {p q : List Sys} (hp : p <+: q)
    (hq : ∀ e ∈ q, SysAllowedStdin e) : ∀ e ∈ p, SysAllowedStdin e := by
  obtain ⟨t, rfl⟩ := hp
  intro e hm
  exact hq e (List.mem_append_left t hm)

private theorem sysAllowedStdin_writeSeq {fd : X86.Word} (hfd : fd = 1 ∨ fd = 2)
    {status : Nat} {bs : List UInt8} {ok : Bool} {σ : List Sys}
    (h : Plain.WriteSeq fd status bs ok σ) : ∀ e ∈ σ, SysAllowedStdin e := by
  induction h with
  | done =>
    intro e hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact .inl trivial
  | step _ _ _ _ ih =>
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact .inl hfd
    · exact ih e hrest
  | refused _ _ =>
    intro e hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .inl hfd
    · exact .inl trivial

private theorem sysAllowedStdin_reportsMsg {m : X86.Exe.Bytes.Message} {ρ : List Sys}
    (h : X86.Exe.Bytes.ReportsMsg m ρ) : ∀ e ∈ ρ, SysAllowedStdin e := by
  obtain ⟨ok, full, hw, hp⟩ := h
  exact sysAllowedStdin_prefix hp (sysAllowedStdin_writeSeq (.inr rfl) hw)

private theorem sysAllowedStdin_startedB {D : Nat} : ∀ e ∈ X86.Exe.Bytes.startedB D, SysAllowedStdin e := by
  intro e hm
  simp only [X86.Exe.Bytes.startedB, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inl ⟨rfl, rfl⟩

private theorem sysAllowedStdin_readsTo {cap : Nat} {acc : List UInt8} {out : X86.Exe.Bytes.ReadEnd}
    {ρ : List Sys} (h : X86.Exe.Bytes.ReadsTo cap acc out ρ) : ∀ e ∈ ρ, SysAllowedStdin e := by
  induction h with
  | eof _ =>
    intro e hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact .inr ⟨[], 0, rfl⟩
  | more _ _ _ _ _ ih =>
    intro e hm
    rcases List.mem_cons.mp hm with rfl | hrest
    · exact .inr ⟨_, _, rfl⟩
    · exact ih e hrest
  | full _ =>
    intro e hm; cases hm
  | error _ _ =>
    intro e hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact .inr ⟨[], _, rfl⟩

private theorem sysAllowedStdin_of_byteExeOutcomeT {srcEval : List UInt8 → Option Obs → Prop}
    {traps : List UInt8 → Prop} {result : ResultKind} {D cap : Nat}
    {args : List (List Nat)} {σ : List Sys}
    (h : IxCC.Exe.Bytes.ByteExeOutcomeT srcEval traps (fun _ => False) result D cap args σ) :
    ∀ e ∈ σ, SysAllowedStdin e := by
  rcases h with ho | htrap
  · rcases ho with href | hpre | ⟨ρ, rfl, hbody⟩
    · rcases href with ⟨r, ρ, -, hrep, hp⟩ | ⟨r, ρ, -, hrep, hp⟩
      · refine sysAllowedStdin_prefix hp fun e hm => ?_
        rcases List.mem_cons.mp hm with rfl | h2
        · exact .inl ⟨rfl, rfl⟩
        · exact sysAllowedStdin_reportsMsg hrep e h2
      · refine sysAllowedStdin_prefix hp fun e hm => ?_
        rcases List.mem_cons.mp hm with rfl | h2
        · exact .inl ⟨rfl, rfl⟩
        · rcases List.mem_cons.mp h2 with rfl | h3
          · exact .inl ⟨rfl, rfl⟩
          · exact sysAllowedStdin_reportsMsg hrep e h3
    · exact sysAllowedStdin_prefix hpre sysAllowedStdin_startedB
    · intro e hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact sysAllowedStdin_startedB e h1
      · rcases hbody with hcnt | ⟨-, hread⟩
        · exact sysAllowedStdin_reportsMsg hcnt e h2
        · rcases hread with ⟨out, ρr, hrd, hp⟩ | ⟨out, ρr, ρ', hrd, rfl, hrest⟩
          · exact sysAllowedStdin_prefix hp (sysAllowedStdin_readsTo hrd) e h2
          · rcases List.mem_append.mp h2 with hr1 | hr2
            · exact sysAllowedStdin_readsTo hrd e hr1
            · cases out with
              | full => exact sysAllowedStdin_reportsMsg hrest e hr2
              | error => exact sysAllowedStdin_reportsMsg hrest e hr2
              | eof bs =>
                rcases hrest with ⟨v, _, _, ok, full, hw, hp⟩ | ⟨o, _, _, hrep⟩ | ⟨m, _, hrep⟩ | rfl | hfalse
                · exact sysAllowedStdin_prefix hp (sysAllowedStdin_writeSeq (.inl rfl) hw) e hr2
                · exact sysAllowedStdin_reportsMsg hrep e hr2
                · exact sysAllowedStdin_reportsMsg hrep e hr2
                · cases hr2
                · exact hfalse.elim
  · obtain ⟨ρ, ρr, ρ', bs, rfl, -, hrd, rfl, -, hrep⟩ := htrap
    intro e hm
    rcases List.mem_append.mp hm with h1 | h2
    · exact sysAllowedStdin_startedB e h1
    · rcases List.mem_append.mp h2 with hr1 | hr2
      · exact sysAllowedStdin_readsTo hrd e hr1
      · exact sysAllowedStdin_reportsMsg hrep e hr2

private theorem finishStdinShippedPath {claim : Claim} {envBytes exe payloadBytes : ByteArray}
    {addrs : BytesAddrs} {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert}
    {dBa : Nat} {root : Src.CId} {res : FoTy}
    {acc : EnvReading} {inpExe : X86.Exe.Input}
    {ce : X86.Exe.Bytes.Certified inpExe}
    {src : Src.Program} {checked : Src.Relevance.Checked}
    {view : Nat → Option Obs → Option (Option Obs)}
    (hchk : checkTrailer ce.checked.bytes payloadBytes exe = true)
    (hadm : Admits.{u} claim envBytes acc)
    (hsysConv : claim.abi.sysAllowed = SysAllowedStdin)
    (hokV : GroundOkStdinRA acc src (Lam.Erase.Input.ofProgram src checked) (view 0)
      ids claim.target addrs claim.abi)
    (hcertV : SrcShape.certOkT src sc = true)
    (hrootV : src.roots.head? = some (claim.target, root))
    (hresV : resTy src root = some res)
    (hshapeV : shapeByteRootBT src sc ids root dBa res = true)
    (hnatV : ViewNat (view 0))
    (hviewNat : Recheck.resultTy src root = some .nat → ∀ n : Nat, view 0 (some (.nat n)) ≠ none)
    (hAll : ∀ (pArr pList : Src.Slot) {args : List (List Nat)} {s_core s_img : X86.ByteEval.State},
      Loaded ce.checked args s_core →
      ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
        (fun addr => OutsideSegments inpExe.layout.segments addr ∧ CanonicalUser addr ∧ ¬ HeaderAddr addr) →
      HeaderEquiv s_core s_img →
      (∀ {σ : List Sys}, Trace (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ →
        IxCC.Exe.Bytes.ByteExeOutcomeT (IxCC.Exe.Bytes.srcByteEvalF src checked view ids pArr pList)
          (IxCC.Exe.Bytes.ByteSourceTraps src checked view ids pArr pList)
          (IxCC.Exe.Bytes.ByteSourceStuck src checked view ids pArr pList)
          inpExe.result (fileBase + ce.checked.plan.placement.dataOffset)
          (X86.Exe.Bytes.inputCap inpExe.layout) args σ) ∧
      (∀ {σ : List Sys} {t_img : X86.ByteEval.State},
        Run (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ t_img →
        (∀ addr, OutsideSegments inpExe.layout.segments addr →
          t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∨
        (args = [] ∧ ∃ bs ρr, X86.Exe.Bytes.ReadsTo (X86.Exe.Bytes.inputCap inpExe.layout) [] (.eof bs) ρr ∧
          IxCC.Exe.Bytes.ByteSourceStuck src checked view ids pArr pList bs ∧
          X86.Exe.Bytes.startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) ∧
      (∀ {σ : List Sys} {t_img : X86.ByteEval.State},
        Run (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s_img σ t_img →
        Unspecified (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) t_img →
        args = [] ∧ ∃ bs ρr, X86.Exe.Bytes.ReadsTo (X86.Exe.Bytes.inputCap inpExe.layout) [] (.eof bs) ρr ∧
          IxCC.Exe.Bytes.ByteSourceStuck src checked view ids pArr pList bs ∧
          X86.Exe.Bytes.startedB (fileBase + ce.checked.plan.placement.dataOffset) ++ ρr <+: σ)) :
    Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe := by
  have himg := execImage_trailer ce.checked hchk
  have hok0 := hokV
  obtain ⟨sch', κ', lpsOf', ann', Sl', Inst', aux', root', res',
    hroot', hres', hkey', hAddrs', hIds', hG', hRes'⟩ := hokV
  have hrr : root' = root :=
    (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hrootV))).2
  subst hrr
  rw [hresV] at hres'
  have hresEq : res = res' := Option.some.inj hres'
  subst hresEq
  have hcanon : ∀ bs : List UInt8,
      ReturnsCanonByte src ids (u8TypeSlot sch') (u8TypeSlot sch') bs :=
    fun bs => returnsCanonByte_of_shapeT hcertV hrootV hresV hshapeV
      (u8TypeSlot sch') (u8TypeSlot sch') bs
  have hnoStuck : ∀ bs : List UInt8,
      ¬ IxCC.Exe.Bytes.ByteSourceStuck src checked view ids
        (u8TypeSlot sch') (u8TypeSlot sch') bs := fun bs =>
    byteNotStuck_of_groundShapeRA hok0 hcertV hrootV hresV hshapeV hviewNat
      (u8TypeSlot sch') (u8TypeSlot sch') bs
  refine ⟨⟨acc, hadm, fun args _ s₀ hload σ hσ => ?_⟩, fun args _ s₀ hload => ?_⟩
  · obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
    have hσ' : Trace (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s₀ σ := by
      unfold FileTrace at hσ; rwa [himg] at hσ
    have hout := byteExeOutcomeT_noStuck
      ((hAll (u8TypeSlot sch') (u8TypeSlot sch') hcoreLoad hargCore heq).1 hσ') hnoStuck
    exact tier1StdinClauses_of_outcomeTA.{u} hroot' hresV hkey' hAddrs' hIds' hG' hRes'
      hnatV hcanon hout
  · obtain ⟨hcoreLoad, hargCore, heq⟩ := loadedFile_trailer_to_core ce.checked hchk hload
    obtain ⟨hOut, hKept, hUnspec⟩ := hAll (u8TypeSlot sch') (u8TypeSlot sch') hcoreLoad hargCore heq
    constructor
    · intro σ hσ
      have hσ' : Trace (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s₀ σ := by
        unfold FileTrace at hσ; rwa [himg] at hσ
      have hout := byteExeOutcomeT_noStuck (hOut hσ') hnoStuck
      rw [hsysConv]
      exact sysAllowedStdin_of_byteExeOutcomeT hout
    · intro σ s hr
      have hr' : Run (exe.extract 0 (alignUp ce.checked.bytes.size certPageSize)) s₀ σ s := by
        unfold FileRun at hr; rwa [himg] at hr
      constructor
      · intro hu
        rw [himg] at hu
        obtain ⟨-, bs, -, -, hst, -⟩ := hUnspec hr' hu
        exact hnoStuck bs hst
      · intro addr hnw
        have hout := (writable_trailer_iff ce.checked hchk addr).mp hnw
        rcases hKept hr' with hk | ⟨-, bs, -, -, hst, -⟩
        · exact hk addr hout
        · exact (hnoStuck bs hst).elim

private theorem byteArrayCtorsPB_eq (p : Src.Program) (env : KEnv) (sch : ExtSchemaP)
    (κ : Src.CId → KKey) (lpsOf : Src.CId → List Nat) (ann : Src.Relevance.Ann) (Sl : List Src.CId)
    (Inst : List (Src.CId × Src.Levels)) :
    byteArrayCtorsPB p env sch κ lpsOf ann Sl Inst =
      byteArrayCtorsCtorB p env sch.toGrounding κ lpsOf ann Sl Inst := rfl

private theorem bytesAddrsMatchPB_eq (addrs : BytesAddrs) (key : Ixon.Address → Option KKey)
    (sch : ExtSchemaP) (κ : Src.CId → KKey) :
    bytesAddrsMatchPB addrs key sch κ = bytesAddrsMatchB addrs key sch.toGrounding κ := rfl

private theorem idsMatchSchema_of_byteSchemaOf? {src : Src.Program} {ids : Exe.ByteArrayIds}
    {sch : ExtSchemaP} (h : byteSchemaOf? src ids = some sch) :
    IdsMatchSchema ids sch.toGrounding := by
  unfold byteSchemaOf? at h
  cases hw : wordOpId src .w8 .ofNat with
  | none => simp [hw] at h
  | some u8OfNat =>
    simp only [hw, bind, Option.bind, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Soundness of production `groundShapeCheckStdinA`**: connects the `Denotes`-free
production Route M + F6a `Array` stdin checker directly to `GroundOkStdinRA`, `SrcShape.certOkT`,
and `shapeByteRootBT` on `k.acc`. -/
theorem groundShapeCheckStdinA_sound {k : Src.KernelFront.Kernel} {src : Src.Program}
    {checked : Src.Relevance.Checked} {ann : Src.Relevance.Ann} {view : View}
    {ids : Exe.ByteArrayIds} {sc : SrcShape.Cert} {target : Ixon.Address} {abi : Abi}
    (h : groundShapeCheckStdinA k src checked ann view ids sc target = .ok abi) :
    ∃ (addrs : BytesAddrs) (dBa : Nat) (root : Src.CId) (res : FoTy),
      abi.convention = .stdinBytes addrs ∧
      GroundOkStdinRA k.acc src (Lam.Erase.Input.ofProgram src checked) view ids target addrs abi ∧
      SrcShape.certOkT src sc = true ∧
      src.roots.head? = some (target, root) ∧
      resTy src root = some res ∧
      shapeByteRootBT src sc ids root dBa res = true := by
  unfold groundShapeCheckStdinA at h
  cases hr : src.roots.head? with
  | none => rw [hr] at h; cases h
  | some ar =>
    obtain ⟨addr, root⟩ := ar
    rw [hr] at h; dsimp only at h
    cases hres : resTy src root with
    | none => rw [hres] at h; cases h
    | some res =>
      rw [hres] at h; dsimp only at h
      cases hc : SrcShape.certOkT src sc with
      | false => simp [hc] at h
      | true =>
        simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hite : ∀ {b : Bool} {e : String} {x : Except String Abi},
            (if (!b) = true then Except.error e else x) = .ok abi → b = true ∧ x = .ok abi := by
          intro b e x h'
          cases b
          · simp at h'
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h'
            exact ⟨rfl, h'⟩
        obtain ⟨hsb, h⟩ := hite h
        obtain ⟨dBa, hshape⟩ : ∃ dBa, shapeByteRootBT src sc ids root dBa res = true := by
          cases res with
          | nat =>
            simp only [Bool.and_eq_true] at hsb
            obtain ⟨dBa, hdBa⟩ := Option.isSome_iff_exists.1 hsb.1
            exact ⟨dBa, by simp [shapeByteRootBT, SrcShape.findByteRootShapeT?_some hdBa, hsb.2]⟩
          | enum D =>
            simp only [Bool.and_eq_true] at hsb
            obtain ⟨dBa, hdBa⟩ := Option.isSome_iff_exists.1 hsb.1
            exact ⟨dBa, by simp [shapeByteRootBT, SrcShape.findByteRootShapeT?_some hdBa, hsb.2]⟩
        unfold groundCheckStdinA at h
        rw [hr] at h; dsimp only at h
        rw [hres] at h; dsimp only at h
        cases hsch : byteSchemaOf? src ids with
        | none => rw [hsch] at h; cases h
        | some sch =>
          rw [hsch] at h; dsimp only at h
          split at h
          · split at h
            · rename_i hbud hok
              simp only [Except.ok.injEq] at h
              subst h
              unfold groundOkStdinProdBA at hok
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRext, hCtors⟩, hArrL⟩, hNC⟩, hLD⟩, hInst⟩, hHR⟩, hArrOk⟩,
                haddr⟩, hkey⟩, hAddrs⟩, hResOk⟩ := hok
              subst haddr
              rw [rootCheckExtPB_eq] at hRext
              have hResToExt : (FoTy.toExtP res).toGrounding = res.toExt := by
                cases res <;> rfl
              rw [hResToExt] at hRext
              rw [byteArrayCtorsPB_eq] at hCtors
              rw [bytesAddrsMatchPB_eq] at hAddrs
              refine ⟨bytesAddrsOfSchema src sch, dBa, root, res, rfl, ?_, rfl, rfl, hres, hshape⟩
              unfold GroundOkStdinRA
              dsimp only [EnvReading.ofAccepted]
              rw [keyOf_eq]
              refine ⟨sch.toGrounding, keyMap k.rd, lpsMap k.acc.env (keyMap k.rd), ann,
                closureOfStdin src root ids,
                instOfStdin src ids ((instWalk src [root] instFuel).getD []),
                (arrayAuxOfEnv? k.acc.env (fun a => (k.acc.ctx.keyAt (Src.KernelFront.kaddr a)).toOption)).getD arrayAuxDummy,
                root, res, hr, hres, hkey,
                bytesAddrsMatch_of_check hAddrs,
                idsMatchSchema_of_byteSchemaOf? hsch,
                ⟨hArrL, hNC, hLD, hInst, hHR, hArrOk,
                  rootFactsExt_of_check hRext, byteArrayCtorsCtor_of_check hCtors⟩, ?_⟩
              exact resultOk_sound hResOk
            · cases h
          · cases h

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

/-- **Unconditional Mode `0x03` counted-cells `--stdin` shipped soundness with open extern
table**: direct refinement corollary on `verifyCellsExeBytesGroundedBytesWithExterns`. -/
theorem correctCellsGroundedShippedStdinWithExterns_unconditional (V : Type u) [SetTheory V]
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedBytes}
    (h : verifyCellsExeBytesGroundedBytesWithExterns externTable extractAddrNames
      exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (addrs : BytesAddrs) (r : EnvReading),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      vg.abi.convention = .stdinBytes addrs ∧
      let claim := cellsGroundedStdinClaim vg roleTable limits
      ReadsClaim claim envBytes r ∧ LayoutIs claim exe ∧
      Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe :=
  correctCellsGroundedShippedStdin_unconditional V
    (verifyCellsExeBytesGroundedBytesWithExterns_refines h)

/-- info: 'IxCC.Correct.verifyCellsExeBytesGroundedBytes_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsExeBytesGroundedBytes_noTrap

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdin_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdin_reading

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdin_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdin_unconditional

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdinWithExterns_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdinWithExterns_unconditional

/-! ## Mode `0x04` (`IsaTarget` + `requiredFeatures`) End-to-End Shipped Soundness -/

/-- Public `Claim` reconstructed by the Mode `0x04` grounded counted-cells stdin verifier. -/
def cellsGroundedStdinClaimV4 (vg : VerifiedCellsExeGroundedBytesV4) (roleTable : Ixon.Address)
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

/-- **Source trap-freedom for every accepted Mode `0x04` counted-cells `--stdin` executable**. -/
theorem verifyCellsExeBytesGroundedBytesV4_noTrap (V : Type u) [SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedBytesV4}
    (h : verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = .ok vg) :
    ∃ root, vg.art.src.roots.head? = some (vg.claim.target, root) ∧
      ∀ (bs : List UInt8) (vBa : Src.Value),
        Recheck.srcByteArray? vg.art.src vg.ids
          (.val (.irr (some (.const vg.ids.u8Ind [])) [] []))
          (.val (.irr (some (.const vg.ids.u8Ind [])) [] [])) bs = some vBa →
        ∀ fuel, IxCC.Src.run vg.art.src fuel root [vBa] ≠ .trap := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p⟩ := verifyCellsExeBytesGroundedBytesV4_parts h
  exact (groundShapeCheckStdinATB_sound p.groundStdinATB V).2

/-- **End-to-end shipped kernel-meaning soundness of Mode `0x04` counted-cells `--stdin`
verification (`verifyCellsExeBytesGroundedBytesV4`)**, additionally guaranteeing that the
replayed program's exact feature bitmask and required ISA match the trailer's `isaTarget` and
`requiredFeatures`. -/
theorem correctCellsGroundedShippedStdinV4_reading (V : Type u) [SetTheory V] {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {vg : VerifiedCellsExeGroundedBytesV4}
    {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = .ok vg)
    (hroleSome : vg.claim.roleTable = some roleTable) :
    ∃ (envBytes : ByteArray) (addrs : BytesAddrs) (r : EnvReading),
      (∀ b, extEnv? = some b → envBytes = b) ∧
      vg.abi.convention = .stdinBytes addrs ∧
      vg.isaTarget.allowsFeatures vg.requiredFeatures = true ∧
      Xv.Select.IsaTarget.programFeatures vg.art.backend.program = vg.requiredFeatures ∧
      (requiredIsaOf vg.art.backend.program).within vg.isaTarget = true ∧
      let claim := cellsGroundedStdinClaimV4 vg roleTable limits
      ReadsClaim claim envBytes r ∧ LayoutIs claim exe ∧
      Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe := by
  obtain ⟨coreSz, payloadBytes, payload, envBytes, eqRaw, hints, inp0, lib, cfg, ce, root0, k', p⟩ :=
    verifyCellsExeBytesGroundedBytesV4_parts h
  have hgs : groundShapeCheckStdinA lib.input.kernel vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) vg.ids
      vg.shapeCert vg.claim.target = .ok vg.abi :=
    groundShapeCheckStdinATB_A p.groundStdinATB
  obtain ⟨addrs, dBa, root, res, hconv, hok, hcertOk, hroot, hres, hshape⟩ :=
    groundShapeCheckStdinA_sound hgs
  let claim := cellsGroundedStdinClaimV4 vg roleTable limits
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
    dsimp only [claim, cellsGroundedStdinClaimV4]
    rw [p.roleTable, hroleSome]
  have hkey0 : keyOf inp0.kernel.acc claim.target ≠ none := by
    rw [← haccEq]; exact hok.target_key
  have hadm : Admits.{u} claim envBytes lib.input.kernel.acc := by
    rw [haccEq]
    exact admits_of_ingressHints.{u} p.ingress p.envRoot hroleEq hkey0
  have hsysConv : claim.abi.sysAllowed = SysAllowedStdin := by
    unfold Abi.sysAllowed; dsimp only [claim, cellsGroundedStdinClaimV4]; rw [hconv]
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
  have hrootsEq :
      vg.art.roots = Recheck.rootsOf cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
        ((List.range vg.art.src.roots.length).zip
          (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))) := by
    rcases p.replay with ⟨-, _, _, -, -, hrun⟩ | ⟨-, _, _, -, -, hrun⟩
    · obtain ⟨_, _, hp⟩ := runCellsBytes_parts hrun
      exact hp.rootsEq
    · obtain ⟨_, _, _, hp⟩ := runOptCellsBytes_parts hrun
      exact hp.rootsEq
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
  have hcov : CellsReplayBytesEntriesCover cfg ll vg.art := by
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
    obtain ⟨cF, hfrontOk⟩ : ∃ c : CellsCert,
        Recheck.RcReplay.runCellsFront cfg lib.input.program c
          lib.entries lib.nUser lib.diags ll = .ok vg.art.front := by
      rcases p.replay with ⟨-, c, _, -, -, hrun⟩ | ⟨-, c, _, -, -, hrun⟩
      · obtain ⟨_, _, hp⟩ := runCellsBytes_parts hrun
        exact ⟨c, hp.frontOk⟩
      · obtain ⟨_, _, _, hp⟩ := runOptCellsBytes_parts hrun
        exact ⟨c.cells, hp.frontOk⟩
    have heq : NatLibEqns vg.art.fir vg.art.slow :=
      cellsFront_natLibEqns_of_front_ground hfrontOk M
        (cellsEntriesRootsOk_spec p.gates.entriesRootsOk) p.groundNat hOk
    intro _ _ _ _ adm _
    exact cellsEntriesCover_of_admission adm heq _ _
  refine ⟨envBytes, addrs, lib.input.kernel.acc, hpin, hconv,
    p.gates.isaAllowsFeats, p.gates.actualFeatsEq, p.gates.requiredIsaWithin,
    hread, hlayShipped, ?_⟩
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

/-- **Unconditional Mode `0x04` counted-cells `--stdin` shipped soundness**. -/
theorem correctCellsGroundedShippedStdinV4_unconditional (V : Type u) [SetTheory V] {exe : ByteArray}
    {extEnv? extEq? : Option ByteArray} {limits : Ix.Kernel.Admission.Limits}
    {ll : Rt.Rc.Array.ListLayout} {vg : VerifiedCellsExeGroundedBytesV4}
    (h : verifyCellsExeBytesGroundedBytesV4 exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (addrs : BytesAddrs) (r : EnvReading),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      vg.abi.convention = .stdinBytes addrs ∧
      vg.isaTarget.allowsFeatures vg.requiredFeatures = true ∧
      Xv.Select.IsaTarget.programFeatures vg.art.backend.program = vg.requiredFeatures ∧
      (requiredIsaOf vg.art.backend.program).within vg.isaTarget = true ∧
      let claim := cellsGroundedStdinClaimV4 vg roleTable limits
      ReadsClaim claim envBytes r ∧ LayoutIs claim exe ∧
      Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, p⟩ := verifyCellsExeBytesGroundedBytesV4_parts h
  cases hrt : vg.claim.roleTable with
  | none => have hne := p.gates.claimRoleSome; rw [hrt] at hne; cases hne
  | some roleTable =>
    obtain ⟨envBytes, addrs, r, hpin, hconv, hall, hfe, hwi, hread, hlay, h1, h2⟩ :=
      correctCellsGroundedShippedStdinV4_reading V h hrt
    exact ⟨roleTable, envBytes, addrs, r, rfl, hpin, hconv, hall, hfe, hwi, hread, hlay, h1, h2⟩

/-- **Unconditional Mode `0x04` counted-cells `--stdin` shipped soundness with open extern
table**: direct refinement corollary on `verifyCellsExeBytesGroundedBytesV4WithExterns`. -/
theorem correctCellsGroundedShippedStdinV4WithExterns_unconditional (V : Type u) [SetTheory V]
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedBytesV4}
    (h : verifyCellsExeBytesGroundedBytesV4WithExterns externTable extractAddrNames
      exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (addrs : BytesAddrs) (r : EnvReading),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      vg.abi.convention = .stdinBytes addrs ∧
      vg.isaTarget.allowsFeatures vg.requiredFeatures = true ∧
      Xv.Select.IsaTarget.programFeatures vg.art.backend.program = vg.requiredFeatures ∧
      (requiredIsaOf vg.art.backend.program).within vg.isaTarget = true ∧
      let claim := cellsGroundedStdinClaimV4 vg roleTable limits
      ReadsClaim claim envBytes r ∧ LayoutIs claim exe ∧
      Tier1Stdin.{u} claim addrs envBytes exe ∧ Tier2 claim exe :=
  correctCellsGroundedShippedStdinV4_unconditional V
    (verifyCellsExeBytesGroundedBytesV4WithExterns_refines h)

/-- info: 'IxCC.Correct.verifyCellsExeBytesGroundedBytesV4_noTrap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.verifyCellsExeBytesGroundedBytesV4_noTrap

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdinV4_reading' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdinV4_reading

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdinV4_unconditional

/-- info: 'IxCC.Correct.correctCellsGroundedShippedStdinV4WithExterns_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.correctCellsGroundedShippedStdinV4WithExterns_unconditional

end IxCC.Correct
