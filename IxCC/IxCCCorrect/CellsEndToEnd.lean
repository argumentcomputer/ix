import IxCCCorrect.CellsNatLibEqns
import IxCCCorrect.ComposeExit
import IxCCCorrect.GroundArray
import IxCC.Cfg.Rc.Proof.Array.CellsLibrarySim
import IxCC.Recheck.Rc.Proof.CellsReplaySound

/-!
# Unconditional End-to-End Counted-Cells ELF-Bytes Soundness (`IxCCCorrect.CellsEndToEnd`)

Closes the full counted-cells (`natCells := true`) soundness chain from a kernel model
`M : Model V k.acc.env` and `groundNatEntries` down to finite Linux syscall traces of the standalone
ELF executable `ce.checked.bytes`, with **no** residual `EntriesCover` or `NatLibEqns` hypothesis:

1. **Replay `NatLibEqns` & `EntriesCover` discharge**:
   * `cellsFront_natLibEqns_of_front_ground`, `cellsFront_natLibEqns_of_shape`,
     `cellsFront_natLibEqns_of_shapeT`: prove `Cells.NatLibEqns f.fir f.slow` directly from
     `runCellsFront`, `groundNatEntries`, `M : Model V k.acc.env`, and `NatLibEntriesOk` (or
     `SrcShape.certOk` / `SrcShape.certOkT`).
   * `cellsReplayEntriesCover_of_natLibEqns`: discharges `CellsReplayEntriesCover` via
     `Cells.cellsEntriesCover_of_admission`.
2. **Unconditional ELF-bytes soundness (`PlainShowsBig ∧ PlainExeOutcomeBig`)**:
   * `cells_endToEnd_showsBig_of_front_ground`, `cells_opt_endToEnd_showsBig_of_front_ground`
   * `cells_endToEnd_showsBig_of_shape`, `cells_opt_endToEnd_showsBig_of_shape`
   * `cells_endToEnd_showsBig_of_shapeT`, `cells_opt_endToEnd_showsBig_of_shapeT`
3. **Arbitrary-size `Nat` kernel-denotation agreement on ELF traces**:
   * `CellsTier1StdoutAt`, `CellsTier1ExitAt`, `cellsTier1Stdout_of_outcomeBig`,
     `cellsTier1Exit_of_outcomeBig`: lift `PlainExeOutcomeBig` (no `< 2^63` argument or result cap)
     through `GroundOk` + `ReturnsCanon` to `Agrees.{u} claim acc xs answer` on every trace writing
     to stdout or exiting with status `0`.
   * `cells_endToEnd_agrees_of_shape`, `cells_opt_endToEnd_agrees_of_shape`,
     `cells_endToEnd_agrees_of_shapeT`, `cells_opt_endToEnd_agrees_of_shapeT`. -/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Grounding
open IxCC.Sem (Obs Result Lang Sim Behaviour)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Cfg.Rc.Proof.Array.Cells (NatLibEqns cellsEntriesCover_of_admission)
open IxCC.Recheck.RcReplay (CellsCert CellsOptCert CellsFront CellsArtifact
  CellsReplayEntriesCover PlainExeOutcomeBig resultObsBig SrcCellsEval SrcCellsGoesWrong
  treeViewOf runCellsFront runCells runOptCells runCellsFront_parts runCells_parts
  runOptCells_parts runCells_exeInput_showsBig runOptCells_exeInput_showsBig)
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain

universe u

/-! ## Section 1: Replay `NatLibEqns` & `CellsReplayEntriesCover` Bridges -/

/-- Derive `Cells.NatLibEqns f.fir f.slow` directly from an accepted `runCellsFront`,
`groundNatEntries`, a kernel model `M : Model V k.acc.env`, and `NatLibEntriesOk`. -/
theorem cellsFront_natLibEqns_of_front_ground {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {f : CellsFront} {ann : Src.Relevance.Ann}
    (h : runCellsFront cfg P c E nUser diags ll = .ok f)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, f.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k f.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk f.src E) :
    NatLibEqns f.fir f.slow := by
  have fp := runCellsFront_parts h
  obtain ⟨st, her⟩ := fp.erase
  have hF : f.fir = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir)) := by
    rw [fp.firEq, fp.boxedFirEq, fp.optFirEq]
  exact natLibEqns_of_front_ground M her fp.anf fp.fir hF hroots fp.slowChecked hground hOk

/-- Derive `Cells.NatLibEqns f.fir f.slow` directly from an accepted `runCellsFront` and
`SrcShape.certOkT` + per-entry `noTrap`. -/
theorem cellsFront_natLibEqns_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {f : CellsFront} {ann : Src.Relevance.Ann} {sc : SrcShape.Cert}
    (h : runCellsFront cfg P c E nUser diags ll = .ok f)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, f.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k f.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT f.src sc = true) (hbool : boolEnumOkB f.src sc = true)
    (harity : entriesDeclaredArityB f.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy f.src ent.op = some res ∧
        shapeRootB f.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run f.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap) :
    NatLibEqns f.fir f.slow :=
  cellsFront_natLibEqns_of_front_ground h M hroots hground
    (natLibEntriesOk_of_shapeT hc hbool harity hshape hnoTrap)

/-- Derive `Cells.NatLibEqns f.fir f.slow` directly from an accepted `runCellsFront` and scalar
`SrcShape.certOk` (no `noTrap` hypothesis needed). -/
theorem cellsFront_natLibEqns_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {f : CellsFront} {ann : Src.Relevance.Ann} {sc : SrcShape.Cert}
    (h : runCellsFront cfg P c E nUser diags ll = .ok f)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, f.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k f.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk f.src sc = true) (hbool : boolEnumOkB f.src sc = true)
    (harity : entriesDeclaredArityB f.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy f.src ent.op = some res ∧
        shapeRootB f.src sc ent.entry ent.op.arity res = true) :
    NatLibEqns f.fir f.slow :=
  cellsFront_natLibEqns_of_front_ground h M hroots hground
    (natLibEntriesOk_of_shape hc hbool harity hshape)

/-- Discharge `CellsReplayEntriesCover` unconditionally from `Cells.NatLibEqns a.fir a.slow` via
`cellsEntriesCover_of_admission`. -/
theorem cellsReplayEntriesCover_of_natLibEqns {cfg : Recheck.Config} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact} {i : Nat} (heq : NatLibEqns a.fir a.slow) :
    CellsReplayEntriesCover cfg ll a i :=
  fun adm => cellsEntriesCover_of_admission adm heq _ _

/-! ## Section 2: Unconditional End-to-End ELF-Bytes Soundness -/

/-- **Unconditional end-to-end counted-cells ELF-bytes soundness (unoptimized replay)**: from
`runCells`, `a.exeInput layout`, `X86.Exe.Cells.Certified`, `groundNatEntries`, `M : Model V
k.acc.env`, and `NatLibEntriesOk`, every finite Linux syscall trace of `ce.checked.bytes` satisfies
`PlainShowsBig ∧ PlainExeOutcomeBig` directly against `CheckedProgram`. -/
theorem cells_endToEnd_showsBig_of_front_ground {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk a.src E)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Recheck.Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have heq : NatLibEqns a.fir a.slow :=
    cellsFront_natLibEqns_of_front_ground (runCells_parts h).frontOk M hroots hground hOk
  exact runCells_exeInput_showsBig h hinput ce
    (cellsReplayEntriesCover_of_natLibEqns heq) hnotLib0 hcov hargs hload hσ

/-- **Unconditional end-to-end counted-cells ELF-bytes soundness (optimized + GC replay)**. -/
theorem cells_opt_endToEnd_showsBig_of_front_ground {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hOk : NatLibEntriesOk a.src E)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Recheck.Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  have heq : NatLibEqns a.fir a.slow :=
    cellsFront_natLibEqns_of_front_ground (runOptCells_parts h).frontOk M hroots hground hOk
  exact runOptCells_exeInput_showsBig h hinput ce
    (cellsReplayEntriesCover_of_natLibEqns heq) hnotLib0 hcov hargs hload hσ

/-- **Unconditional end-to-end counted-cells ELF-bytes soundness (unoptimized replay, scalar
`SrcShape.certOk`, zero `noTrap` hypothesis)**. -/
theorem cells_endToEnd_showsBig_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {sc : SrcShape.Cert}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk a.src sc = true) (hbool : boolEnumOkB a.src sc = true)
    (harity : entriesDeclaredArityB a.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy a.src ent.op = some res ∧
        shapeRootB a.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Recheck.Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  cells_endToEnd_showsBig_of_front_ground h hinput ce M hroots hground
    (natLibEntriesOk_of_shape hc hbool harity hshape) hnotLib0 hcov hargs hload hσ

/-- **Unconditional end-to-end counted-cells ELF-bytes soundness (optimized + GC replay, scalar
`SrcShape.certOk`, zero `noTrap` hypothesis)**. -/
theorem cells_opt_endToEnd_showsBig_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {sc : SrcShape.Cert}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk a.src sc = true) (hbool : boolEnumOkB a.src sc = true)
    (harity : entriesDeclaredArityB a.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy a.src ent.op = some res ∧
        shapeRootB a.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Recheck.Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  cells_opt_endToEnd_showsBig_of_front_ground h hinput ce M hroots hground
    (natLibEntriesOk_of_shape hc hbool harity hshape) hnotLib0 hcov hargs hload hσ

/-- **Unconditional end-to-end counted-cells ELF-bytes soundness (unoptimized replay,
`SrcShape.certOkT` + per-entry `noTrap`)**. -/
theorem cells_endToEnd_showsBig_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {sc : SrcShape.Cert}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT a.src sc = true) (hbool : boolEnumOkB a.src sc = true)
    (harity : entriesDeclaredArityB a.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy a.src ent.op = some res ∧
        shapeRootB a.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run a.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Recheck.Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  cells_endToEnd_showsBig_of_front_ground h hinput ce M hroots hground
    (natLibEntriesOk_of_shapeT hc hbool harity hshape hnoTrap) hnotLib0 hcov hargs hload hσ

/-- **Unconditional end-to-end counted-cells ELF-bytes soundness (optimized + GC replay,
`SrcShape.certOkT` + per-entry `noTrap`)**. -/
theorem cells_opt_endToEnd_showsBig_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {sc : SrcShape.Cert}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT a.src sc = true) (hbool : boolEnumOkB a.src sc = true)
    (harity : entriesDeclaredArityB a.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy a.src ent.op = some res ∧
        shapeRootB a.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run a.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    ∃ r : Recheck.Root,
      a.roots.head? = some r ∧
      PlainShowsBig
        (linkedOf input.object [{ symbol := input.root, params := input.arity, ty := r.ty }])
        ce.checked.plan.placement.textSize input.arity
        input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
      PlainExeOutcomeBig (SrcCellsEval a.src a.checked a.anf.ctors r.ty)
        (SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty)
        input.arity input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  cells_opt_endToEnd_showsBig_of_front_ground h hinput ce M hroots hground
    (natLibEntriesOk_of_shapeT hc hbool harity hshape hnoTrap) hnotLib0 hcov hargs hload hσ

/-! ## Section 3: Arbitrary-Size `Nat` Kernel-Denotation Agreement on ELF Traces -/

/-- A big-`Nat` decimal numeral parsed by `parseArgBytesBig` is parsed identically by
`Abi.parseArg` (with no `< 2^63` cap). -/
theorem parseArg_of_parseArgBytesBig {a : List Nat} {n : Nat} (h : parseArgBytesBig a = .ok n) :
    Abi.parseArg a = some n := by
  cases a with
  | nil => simp [parseArgBytesBig] at h
  | cons b rest =>
    simp only [parseArgBytesBig] at h
    cases hd : parseDigitsAux 0 (b :: rest) with
    | none => rw [hd] at h; cases h
    | some m =>
      rw [hd] at h
      cases h
      simp [Abi.parseArg, hd]

/-- Arguments parsed by `parseArgsListBig` parse identically under `Abi.parseArg`. -/
theorem mapM_parseArg_of_parseArgsListBig : ∀ {args : List (List Nat)} {ns : List Nat},
    parseArgsListBig args = .ok ns → args.mapM Abi.parseArg = some ns
  | [], ns, h => by
    simp only [parseArgsListBig, ParseArgsBig.ok.injEq] at h
    subst h
    simp
  | a :: rest, ns, h => by
    simp only [parseArgsListBig] at h
    cases ha : parseArgBytesBig a with
    | bad => rw [ha] at h; cases h
    | ok n =>
      rw [ha] at h
      simp only at h
      cases hr : parseArgsListBig rest with
      | bad => rw [hr] at h; cases h
      | ok ms =>
        rw [hr] at h
        simp only [ParseArgsBig.ok.injEq] at h
        subst h
        simp [List.mapM_cons, parseArg_of_parseArgBytesBig ha, mapM_parseArg_of_parseArgsListBig hr]

/-- Arbitrary-size decimal arguments parsed by the cells shell denote the exact `Abi.parse` list. -/
theorem abi_parse_of_parseArgsListBig {abi : Abi} {args : List (List Nat)} {ns : List Nat}
    (hlen : args.length = abi.arity) (h : parseArgsListBig args = .ok ns) :
    abi.parse args = some ns := by
  simp [Abi.parse, hlen, mapM_parseArg_of_parseArgsListBig h]

/-- Arbitrary-size rendering agreement: any answer observed as `resultObsBig result v` renders
identically to `renderPlain result v` under a grounded calling convention `GroundOk`. -/
theorem render_eq_of_obsBig {claim : Claim} {acc : Src.KernelFront.Accepted} {src : Src.Program}
    {I : Lam.Erase.Input} {view : View}
    (hok : GroundOk acc src I view claim.target claim.abi) {xs : List Nat} {answer : Answer}
    (hag : Agrees.{u} claim acc xs answer) {result : ResultKind} {v : Nat}
    (hobs : resultObsBig result v = abiObs claim.abi answer) :
    claim.abi.render answer = renderPlain result v := by
  obtain ⟨target, out, -, hterm, -⟩ := hag
  cases hr : claim.abi.result with
  | word bits a => exact absurd hr (hok.result_not_word bits a)
  | data ty => exact absurd hr (hok.result_not_data ty)
  | nat =>
    cases answer with
    | node t fs => simp [answerTerm, hr] at hterm
    | nat n =>
      cases result with
      | nat =>
        simp only [resultObsBig, abiObs, Obs.nat.injEq] at hobs
        subst hobs
        simp [Abi.render, Abi.resultKind, hr]
      | enum k => simp [resultObsBig, abiObs] at hobs
  | enum cs =>
    cases answer with
    | nat n => simp [answerTerm, hr] at hterm
    | node t fs =>
      cases result with
      | nat => simp [resultObsBig, abiObs] at hobs
      | enum k =>
        simp only [resultObsBig, abiObs, Obs.ctor.injEq, and_true] at hobs
        subst hobs
        simp [Abi.render, Abi.resultKind, hr, renderPlain]

/-- Eliminate the `goesWrong` escape arm of `PlainExeOutcomeBig` when the source never goes wrong
at `arity`. -/
theorem plainExeOutcomeBig_noWrong {srcEval : List Nat → Option Obs → Prop}
    {goesWrong : List Nat → Prop} {arity : Nat} {result : ResultKind} {D : Nat}
    {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeBig srcEval goesWrong arity result D args σ)
    (hsafe : ∀ ns : List Nat, ns.length = arity → ¬ goesWrong ns) :
    PlainExeOutcomeBig srcEval (fun _ => False) arity result D args σ := by
  rcases h with href | hpre | ⟨ρ, heq, hbody⟩
  · exact .inl href
  · exact .inr (.inl hpre)
  · refine .inr (.inr ⟨ρ, heq, ?_⟩)
    rcases hbody with hcnt | ⟨hlen, hparse⟩
    · exact .inl hcnt
    · refine .inr ⟨hlen, ?_⟩
      cases hp : parseArgsListBig args with
      | bad => rw [hp] at hparse; exact hparse
      | ok ns =>
        rw [hp] at hparse
        have hns : ns.length = arity := (parseArgsListBig_ok_length hp).trans hlen
        rcases hparse with h1 | h2 | h3 | h4 | hgw
        · exact .inl h1
        · exact .inr (.inl h2)
        · exact .inr (.inr (.inl h3))
        · exact .inr (.inr (.inr (.inl h4)))
        · exact (hsafe ns hns hgw).elim

/-- Any trace of a safe big-`Nat` outcome either wrote nothing to stdout or is the confinement
followed by a prefix of printing a value the source evaluates to. -/
theorem stdout_of_outcomeBig {srcEval : List Nat → Option Obs → Prop} {arity : Nat}
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeBig srcEval (fun _ => False) arity result D args σ) :
    stdout σ = [] ∨ ∃ ns v ρ, args.length = arity ∧ parseArgsListBig args = .ok ns ∧
      PlainCallMatchesBig result (.ok (some (resultObsBig result v))) (.value v) ∧
      srcEval ns (some (resultObsBig result v)) ∧
      σ = started D ++ ρ ∧ PrintsResult result v ρ := by
  have hrep : ∀ {m : Message} {ρ : List Sys}, σ = started D ++ ρ → ReportsMsg arity m ρ →
      stdout σ = [] := by
    intro m ρ heq hr
    have h1 : stdout (started D ++ ρ) = stdout ρ := (written_append 1 (started D) ρ).trans rfl
    rw [heq, h1]
    exact stdout_reportsMsg hr
  rcases h with href | hpre | ⟨ρ, heq, hbody⟩
  · exact .inl (stdout_plainRefused href)
  · exact .inl (List.prefix_nil.mp (written_prefix hpre))
  · rcases hbody with ⟨-, hr⟩ | ⟨hlen, hparse⟩
    · exact .inl (hrep heq hr)
    · cases hp : parseArgsListBig args with
      | bad => rw [hp] at hparse; exact .inl (hrep heq hparse)
      | ok ns =>
        rw [hp] at hparse
        rcases hparse with ⟨v, hm, hs, hpr | ⟨-, hr⟩⟩ | ⟨o, -, -, hr⟩ | ⟨m, -, hr⟩ | hnil | hfalse
        · exact .inr ⟨ns, v, ρ, hlen, rfl, hm, hs, heq, hpr⟩
        · exact .inl (hrep heq hr)
        · exact .inl (hrep heq hr)
        · exact .inl (hrep heq hr)
        · rw [heq, hnil, List.append_nil]; exact .inl (stdout_started D)
        · exact hfalse.elim

/-- Any trace of a safe big-`Nat` outcome that ends in `exit 0` is the confinement followed by the
complete accepted write loop of `renderPlain result v` for a `v` the source evaluates to. -/
theorem exit_of_outcomeBig {srcEval : List Nat → Option Obs → Prop} {arity : Nat}
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeBig srcEval (fun _ => False) arity result D args σ)
    (hexit : exitStatus σ = some 0) :
    ∃ ns v full, args.length = arity ∧ parseArgsListBig args = .ok ns ∧
      PlainCallMatchesBig result (.ok (some (resultObsBig result v))) (.value v) ∧
      srcEval ns (some (resultObsBig result v)) ∧
      σ = started D ++ full ∧ WriteSeq 1 0 (renderPlain result v) true full := by
  have hS : ∀ τ, τ <+: started D → exitStatus τ ≠ some 0 := fun τ hτ =>
    cons_prefix_exit (by simp [exitStatus])
      (fun τ' hτ' => cons_prefix_exit (by simp [exitStatus]) nil_prefix_exit hτ') hτ
  rcases h with href | hpre | ⟨ρ, heq, hbody⟩
  · rcases href with ⟨r, ρ, -, hrep, hp⟩ | ⟨r, ρ, -, hrep, hp⟩
    · exact absurd hexit (cons_prefix_exit (by simp [exitStatus])
        (fun τ hτ => reportsMsg_prefix_exit hrep hτ) hp)
    · exact absurd hexit (cons_prefix_exit (by simp [exitStatus])
        (fun τ hτ => cons_prefix_exit (by simp [exitStatus])
          (fun τ' hτ' => reportsMsg_prefix_exit hrep hτ') hτ) hp)
  · exact absurd hexit (hS σ hpre)
  · by_cases hρn : ρ = []
    · subst hρn
      rw [List.append_nil] at heq
      exact absurd hexit (hS σ (by rw [heq]; exact List.prefix_refl _))
    have hρ : exitStatus ρ = some 0 := by
      rw [← exitStatus_append (a := started D) hρn, ← heq]; exact hexit
    have hrep : ∀ {m : Message}, ReportsMsg arity m ρ → False := fun hr =>
      reportsMsg_prefix_exit hr (List.prefix_refl ρ) hρ
    rcases hbody with ⟨-, hr⟩ | ⟨hlen, hparse⟩
    · exact (hrep hr).elim
    · cases hp : parseArgsListBig args with
      | bad => rw [hp] at hparse; exact (hrep hparse).elim
      | ok ns =>
        rw [hp] at hparse
        rcases hparse with ⟨v, hm, hs, hpr | ⟨-, hr⟩⟩ | ⟨o, -, -, hr⟩ | ⟨m, -, hr⟩ | hnil | hfalse
        · obtain ⟨ok, full, hw, hpf⟩ := hpr
          obtain ⟨h1, h2⟩ := writeSeq_prefix_exit hw hpf hρ
          cases ok with
          | false => exact absurd (by simpa using h2.symm) writeFailed_ne_zero
          | true => exact ⟨ns, v, full, hlen, rfl, hm, hs, by rw [heq, h1], hw⟩
        · exact (hrep hr).elim
        · exact (hrep hr).elim
        · exact (hrep hr).elim
        · exact absurd hnil hρn
        · exact hfalse.elim

/-- Arbitrary-size stdout agreement clause: either standard output is empty, or the trace is the
confinement followed by a prefix of writing `claim.abi.render answer` for an answer agreeing with
the kernel meaning of `claim.target` in every set-theoretic model of `acc.env`. -/
def CellsTier1StdoutAt.{w} (claim : Claim) (acc : Src.KernelFront.Accepted) (D : Nat)
    (args : List (List Nat)) (σ : List Sys) : Prop :=
  stdout σ = [] ∨
    ∃ xs answer ρ ok full,
      claim.abi.parse args = some xs ∧
      Agrees.{w} claim acc xs answer ∧
      σ = started D ++ ρ ∧
      WriteSeq 1 0 (claim.abi.render answer) ok full ∧
      ρ <+: full

/-- Arbitrary-size `exit 0` agreement clause: any trace ending in `exit 0` is the confinement
followed by the complete accepted write loop of `claim.abi.render answer` for an answer agreeing
with the kernel meaning of `claim.target` in every set-theoretic model of `acc.env`. -/
def CellsTier1ExitAt.{w} (claim : Claim) (acc : Src.KernelFront.Accepted) (D : Nat)
    (args : List (List Nat)) (σ : List Sys) : Prop :=
  exitStatus σ = some 0 →
    ∃ xs answer full,
      claim.abi.parse args = some xs ∧
      Agrees.{w} claim acc xs answer ∧
      σ = started D ++ full ∧
      WriteSeq 1 0 (claim.abi.render answer) true full

/-- Lift a safe `PlainExeOutcomeBig` to `CellsTier1StdoutAt` under `GroundOk` + `ReturnsCanon`. -/
theorem cellsTier1Stdout_of_outcomeBig {claim : Claim} {acc : Src.KernelFront.Accepted}
    {src : Src.Program} {checked : Src.Relevance.Checked} {ctors : List Lam.CtorInfo}
    {ty : Option (Rt.Sig × Rt.FoTy)}
    (hok : GroundOk acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf ctors (fun _ => ty) 0) claim.target claim.abi)
    {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeBig (SrcCellsEval src checked ctors ty)
      (fun _ => False) arity result D args σ) :
    CellsTier1StdoutAt.{u} claim acc D args σ := by
  rcases stdout_of_outcomeBig h with hnil | ⟨ns, v, ρ, hlen, hparse, _, hsrc, rfl, hpr⟩
  · exact .inl hnil
  · have hns : ns.length = arity := (parseArgsListBig_ok_length hparse).trans hlen
    obtain ⟨answer, hobs, hag⟩ :=
      agrees_of_srcPlainEval.{u} (view := treeViewOf ctors (fun _ => ty)) hok
        (viewNat_treeViewOf ctors (fun _ => ty) 0) (hns.trans harity.symm) (hcanon ns hns) hsrc
    have hre := render_eq_of_obsBig.{u} hok hag hobs
    obtain ⟨ok, full, hw, hpf⟩ := hpr
    exact .inr ⟨ns, answer, ρ, ok, full,
      abi_parse_of_parseArgsListBig (hlen.trans harity.symm) hparse, hag, rfl,
      hre.symm ▸ hw, hpf⟩

/-- Lift a safe `PlainExeOutcomeBig` to `CellsTier1ExitAt` under `GroundOk` + `ReturnsCanon`. -/
theorem cellsTier1Exit_of_outcomeBig {claim : Claim} {acc : Src.KernelFront.Accepted}
    {src : Src.Program} {checked : Src.Relevance.Checked} {ctors : List Lam.CtorInfo}
    {ty : Option (Rt.Sig × Rt.FoTy)}
    (hok : GroundOk acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf ctors (fun _ => ty) 0) claim.target claim.abi)
    {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeBig (SrcCellsEval src checked ctors ty)
      (fun _ => False) arity result D args σ) :
    CellsTier1ExitAt.{u} claim acc D args σ := by
  intro hexit
  obtain ⟨ns, v, full, hlen, hparse, _, hsrc, rfl, hw⟩ := exit_of_outcomeBig h hexit
  have hns : ns.length = arity := (parseArgsListBig_ok_length hparse).trans hlen
  obtain ⟨answer, hobs, hag⟩ :=
    agrees_of_srcPlainEval.{u} (view := treeViewOf ctors (fun _ => ty)) hok
      (viewNat_treeViewOf ctors (fun _ => ty) 0) (hns.trans harity.symm) (hcanon ns hns) hsrc
  have hre := render_eq_of_obsBig.{u} hok hag hobs
  exact ⟨ns, answer, full, abi_parse_of_parseArgsListBig (hlen.trans harity.symm) hparse, hag,
    rfl, hre.symm ▸ hw⟩

/-- Arbitrary-size rendering agreement over the `GroundOkS` interface (covers both scalar
`GroundOk` and array `GroundOkRAL`). -/
theorem render_eq_of_obsBigS {claim : Claim} {acc : Src.KernelFront.Accepted} {src : Src.Program}
    {I : Lam.Erase.Input} {view : View}
    (hok : GroundOkS.{u} acc src I view claim.target claim.abi) {xs : List Nat} {answer : Answer}
    (hag : Agrees.{u} claim acc xs answer) {result : ResultKind} {v : Nat}
    (hobs : resultObsBig result v = abiObs claim.abi answer) :
    claim.abi.render answer = renderPlain result v := by
  obtain ⟨target, out, -, hterm, -⟩ := hag
  cases hr : claim.abi.result with
  | word bits a => exact absurd hr (hok.result_not_word bits a)
  | data ty => exact absurd hr (hok.result_not_data ty)
  | nat =>
    cases answer with
    | node t fs => simp [answerTerm, hr] at hterm
    | nat n =>
      cases result with
      | nat =>
        simp only [resultObsBig, abiObs, Obs.nat.injEq] at hobs
        subst hobs
        simp [Abi.render, Abi.resultKind, hr]
      | enum k => simp [resultObsBig, abiObs] at hobs
  | enum cs =>
    cases answer with
    | nat n => simp [answerTerm, hr] at hterm
    | node t fs =>
      cases result with
      | nat => simp [resultObsBig, abiObs] at hobs
      | enum k =>
        simp only [resultObsBig, abiObs, Obs.ctor.injEq, and_true] at hobs
        subst hobs
        simp [Abi.render, Abi.resultKind, hr, renderPlain]

/-- Lift a safe `PlainExeOutcomeBig` to `CellsTier1StdoutAt` under `GroundOkS` + `ReturnsCanon`. -/
theorem cellsTier1Stdout_of_outcomeBigS {claim : Claim} {acc : Src.KernelFront.Accepted}
    {src : Src.Program} {checked : Src.Relevance.Checked} {ctors : List Lam.CtorInfo}
    {ty : Option (Rt.Sig × Rt.FoTy)}
    (hok : GroundOkS.{u} acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf ctors (fun _ => ty) 0) claim.target claim.abi)
    {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeBig (SrcCellsEval src checked ctors ty)
      (fun _ => False) arity result D args σ) :
    CellsTier1StdoutAt.{u} claim acc D args σ := by
  rcases stdout_of_outcomeBig h with hnil | ⟨ns, v, ρ, hlen, hparse, _, hsrc, rfl, hpr⟩
  · exact .inl hnil
  · have hns : ns.length = arity := (parseArgsListBig_ok_length hparse).trans hlen
    obtain ⟨answer, hobs, hag⟩ :=
      agrees_of_srcPlainEvalS.{u} (view := treeViewOf ctors (fun _ => ty)) hok
        (viewNat_treeViewOf ctors (fun _ => ty) 0) (hns.trans harity.symm) (hcanon ns hns) hsrc
    have hre := render_eq_of_obsBigS.{u} hok hag hobs
    obtain ⟨ok, full, hw, hpf⟩ := hpr
    exact .inr ⟨ns, answer, ρ, ok, full,
      abi_parse_of_parseArgsListBig (hlen.trans harity.symm) hparse, hag, rfl,
      hre.symm ▸ hw, hpf⟩

/-- Lift a safe `PlainExeOutcomeBig` to `CellsTier1ExitAt` under `GroundOkS` + `ReturnsCanon`. -/
theorem cellsTier1Exit_of_outcomeBigS {claim : Claim} {acc : Src.KernelFront.Accepted}
    {src : Src.Program} {checked : Src.Relevance.Checked} {ctors : List Lam.CtorInfo}
    {ty : Option (Rt.Sig × Rt.FoTy)}
    (hok : GroundOkS.{u} acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf ctors (fun _ => ty) 0) claim.target claim.abi)
    {arity : Nat} (harity : claim.abi.arity = arity)
    (hcanon : ∀ ns : List Nat, ns.length = arity → ReturnsCanon src ns)
    {result : ResultKind} {D : Nat} {args : List (List Nat)} {σ : List Sys}
    (h : PlainExeOutcomeBig (SrcCellsEval src checked ctors ty)
      (fun _ => False) arity result D args σ) :
    CellsTier1ExitAt.{u} claim acc D args σ := by
  intro hexit
  obtain ⟨ns, v, full, hlen, hparse, _, hsrc, rfl, hw⟩ := exit_of_outcomeBig h hexit
  have hns : ns.length = arity := (parseArgsListBig_ok_length hparse).trans hlen
  obtain ⟨answer, hobs, hag⟩ :=
    agrees_of_srcPlainEvalS.{u} (view := treeViewOf ctors (fun _ => ty)) hok
      (viewNat_treeViewOf ctors (fun _ => ty) 0) (hns.trans harity.symm) (hcanon ns hns) hsrc
  have hre := render_eq_of_obsBigS.{u} hok hag hobs
  exact ⟨ns, answer, full, abi_parse_of_parseArgsListBig (hlen.trans harity.symm) hparse, hag,
    rfl, hre.symm ▸ hw⟩

/-- **Crowning unconditional kernel-agreement theorem for counted-cells executables (unoptimized
replay, scalar `SrcShape.certOk`)**: every finite trace of `ce.checked.bytes` on arbitrary-size
decimal `Nat` arguments satisfies both `CellsTier1StdoutAt` and `CellsTier1ExitAt` against the
Lean kernel denotation of `claim.target`. -/
theorem cells_endToEnd_agrees_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {sc : SrcShape.Cert} {claim : Claim}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk a.src sc = true) (hbool : boolEnumOkB a.src sc = true)
    (harityE : entriesDeclaredArityB a.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy a.src ent.op = some res ∧
        shapeRootB a.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    (harity : claim.abi.arity = input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = input.arity → ReturnsCanon a.src ns)
    (hrootOk : ∀ r : Recheck.Root, a.roots.head? = some r →
      GroundOk k.acc a.src (Lam.Erase.Input.ofProgram a.src a.checked)
        (treeViewOf a.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = input.arity →
        ¬ SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty ns)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    CellsTier1StdoutAt.{u} claim k.acc
      (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    CellsTier1ExitAt.{u} claim k.acc
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hhead, -, hout⟩ :=
    cells_endToEnd_showsBig_of_shape h hinput ce M hroots hground hc hbool harityE hshape
      hnotLib0 hcov hargs hload hσ
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have hout0 := plainExeOutcomeBig_noWrong hout hsafe
  exact ⟨cellsTier1Stdout_of_outcomeBig.{u} hok harity hcanon hout0,
    cellsTier1Exit_of_outcomeBig.{u} hok harity hcanon hout0⟩

/-- **Crowning unconditional kernel-agreement theorem for counted-cells executables (optimized + GC
replay, scalar `SrcShape.certOk`)**. -/
theorem cells_opt_endToEnd_agrees_of_shape {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {sc : SrcShape.Cert} {claim : Claim}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOk a.src sc = true) (hbool : boolEnumOkB a.src sc = true)
    (harityE : entriesDeclaredArityB a.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy a.src ent.op = some res ∧
        shapeRootB a.src sc ent.entry ent.op.arity res = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    (harity : claim.abi.arity = input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = input.arity → ReturnsCanon a.src ns)
    (hrootOk : ∀ r : Recheck.Root, a.roots.head? = some r →
      GroundOk k.acc a.src (Lam.Erase.Input.ofProgram a.src a.checked)
        (treeViewOf a.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = input.arity →
        ¬ SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty ns)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    CellsTier1StdoutAt.{u} claim k.acc
      (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    CellsTier1ExitAt.{u} claim k.acc
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hhead, -, hout⟩ :=
    cells_opt_endToEnd_showsBig_of_shape h hinput ce M hroots hground hc hbool harityE hshape
      hnotLib0 hcov hargs hload hσ
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have hout0 := plainExeOutcomeBig_noWrong hout hsafe
  exact ⟨cellsTier1Stdout_of_outcomeBig.{u} hok harity hcanon hout0,
    cellsTier1Exit_of_outcomeBig.{u} hok harity hcanon hout0⟩

/-- **Crowning unconditional kernel-agreement theorem for counted-cells executables (unoptimized
replay, `SrcShape.certOkT` + per-entry `noTrap`)**. -/
theorem cells_endToEnd_agrees_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {sc : SrcShape.Cert} {claim : Claim}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT a.src sc = true) (hbool : boolEnumOkB a.src sc = true)
    (harityE : entriesDeclaredArityB a.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy a.src ent.op = some res ∧
        shapeRootB a.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run a.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c (0, ns))
    (harity : claim.abi.arity = input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = input.arity → ReturnsCanon a.src ns)
    (hrootOk : ∀ r : Recheck.Root, a.roots.head? = some r →
      GroundOk k.acc a.src (Lam.Erase.Input.ofProgram a.src a.checked)
        (treeViewOf a.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = input.arity →
        ¬ SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty ns)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    CellsTier1StdoutAt.{u} claim k.acc
      (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    CellsTier1ExitAt.{u} claim k.acc
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hhead, -, hout⟩ :=
    cells_endToEnd_showsBig_of_shapeT h hinput ce M hroots hground hc hbool harityE hshape
      hnoTrap hnotLib0 hcov hargs hload hσ
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have hout0 := plainExeOutcomeBig_noWrong hout hsafe
  exact ⟨cellsTier1Stdout_of_outcomeBig.{u} hok harity hcanon hout0,
    cellsTier1Exit_of_outcomeBig.{u} hok harity hcanon hout0⟩

/-- **Crowning unconditional kernel-agreement theorem for counted-cells executables (optimized + GC
replay, `SrcShape.certOkT` + per-entry `noTrap`)**. -/
theorem cells_opt_endToEnd_agrees_of_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {k : Src.KernelFront.Kernel} {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {sc : SrcShape.Cert} {claim : Claim}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {layout : X86.Exe.Layout} {input : X86.Exe.Input}
    (hinput : a.exeInput layout = .ok input)
    (ce : X86.Exe.Cells.Certified input)
    (M : Model V k.acc.env)
    (hroots : ∀ j ent, E[j]? = some ent → ∃ addr, a.src.roots[nUser + j]? = some (addr, ent.entry))
    (hground : groundNatEntries k a.src ann (E.map fun e => (e.op, e.entry, e.thm)) = .ok ())
    (hc : SrcShape.certOkT a.src sc = true) (hbool : boolEnumOkB a.src sc = true)
    (harityE : entriesDeclaredArityB a.src E = true)
    (hshape : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy a.src ent.op = some res ∧
        shapeRootB a.src sc ent.entry ent.op.arity res = true)
    (hnoTrap : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run a.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = input.arity → a.front.Covered c.cells (0, ns))
    (harity : claim.abi.arity = input.arity)
    (hcanon : ∀ ns : List Nat, ns.length = input.arity → ReturnsCanon a.src ns)
    (hrootOk : ∀ r : Recheck.Root, a.roots.head? = some r →
      GroundOk k.acc a.src (Lam.Erase.Input.ofProgram a.src a.checked)
        (treeViewOf a.anf.ctors (fun _ => r.ty) 0) claim.target claim.abi ∧
      ∀ ns : List Nat, ns.length = input.arity →
        ¬ SrcCellsGoesWrong a.src a.checked a.anf.ctors r.ty ns)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : X86.ByteEval.State} (hload : Loaded ce.checked args s₀)
    {σ : List Sys} (hσ : Trace ce.checked.bytes s₀ σ) :
    CellsTier1StdoutAt.{u} claim k.acc
      (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
    CellsTier1ExitAt.{u} claim k.acc
      (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨r, hhead, -, hout⟩ :=
    cells_opt_endToEnd_showsBig_of_shapeT h hinput ce M hroots hground hc hbool harityE hshape
      hnoTrap hnotLib0 hcov hargs hload hσ
  obtain ⟨hok, hsafe⟩ := hrootOk r hhead
  have hout0 := plainExeOutcomeBig_noWrong hout hsafe
  exact ⟨cellsTier1Stdout_of_outcomeBig.{u} hok harity hcanon hout0,
    cellsTier1Exit_of_outcomeBig.{u} hok harity hcanon hout0⟩

end IxCC.Correct
