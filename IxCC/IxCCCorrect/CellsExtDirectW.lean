import IxCC.Compile.CellsDirect
import IxCC.Recheck.Rc.Proof.CellsObjectDirect
import IxCCCorrect.CellsExtDirect
import IxCCCorrect.GroundExtDirectW

/-!
# Direct Data-Result Object Soundness at Mixed `Nat` + Word Parameters on Counted Cells (`IxCCCorrect.CellsExtDirectW`)

End-to-end direct object soundness theorems for counted-cells (`natCells := true`) artifacts
(`runCells` and `runOptCells`) called through `X86.LinkedAt.callBig` at mixed arbitrary-precision
`Nat` (`none`) and fixed-width word (`some w`, `UInt8`..`USize`) parameters:

* `cells_neverWrong_of_dataRootW`: unconditional functional progress at root 0 on `CheckedProgramW`
  from `SrcShape.certOk` and `Compile.cellsDataRootOkW`.
* `checkGroundReplayCellsExtW_direct`: unoptimized `runCells` soundness.
* `checkGroundReplayCellsExtW_opt_direct`: optimized + GC `runOptCells` soundness.

On every covered input `ns` satisfying `ArgsFitW ts ns` (no size cap on `Nat` parameters; `< 2^w`
on word parameters of width `w`), every value `L.callBig r ns` returns is `some o`, `kreadExt`
reads a kernel term `eo` off `o` denoting the kernel application of root 0 to `argKE sch κ ts ns`
in every kernel model, and `¬ (L.callBig r ns k).GoesWrong` at every clock `k`. -/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels Width)
open IxCC.Grounding
open IxCC.Sem (Lang Obs Result)
open IxCC.Lam.Erase.Proof (CheckedProgram CheckedProgramW argValsW ArgsFitW)
open IxCC.Recheck.RcReplay
  (CellsCert CellsOptCert CellsArtifact treeViewOf
   runCells runOptCells runCells_parts runOptCells_parts runCells_roots_eq runOptCells_roots_eq
   cellsArtifact_root0_facts cells_linkedAt_callBig_refinesW
   cells_opt_linkedAt_callBig_refinesW cells_callBig_backward_of)

universe w

namespace CellsExtDirectW

/-! ## Section 1: Word-Parameter Progress & Shared Core Composition -/

/-- Unconditional functional progress (`NeverWrong`) at root 0 of a `CellsArtifact` on
`CheckedProgramW` from `SrcShape.certOk` and `Compile.cellsDataRootOkW`. -/
theorem cells_neverWrong_of_dataRootW {a : CellsArtifact} {sc : SrcShape.Cert}
    (hc : SrcShape.certOk a.src sc = true) {ts : List (Option Width)} (ns : List Nat)
    (hlen : ns.length = ts.length) (hfit : ArgsFitW ts ns)
    (hd : Compile.cellsDataRootOkW a sc 0 ts = true) :
    ∀ k, ¬ (Lang.run
      (⟨(⟨a.src, a.checked, fun _ => ts⟩ : CheckedProgramW),
        treeViewOf a.anf.ctors (fun _ => a.tys 0)⟩ : Sem.Viewed CheckedProgramW) (0, ns) k).GoesWrong := by
  unfold Compile.cellsDataRootOkW Compile.cellsDataRootOkOf at hd
  rw [Bool.and_eq_true] at hd
  obtain ⟨hw, hn⟩ := hd
  have hwd := SrcShape.wordsOkB_spec hw
  simp only [Bool.or_eq_true] at hn
  rcases hn with (hn | hn) | hn
  · cases hroot : a.src.roots[0]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      simp only [hroot, Bool.and_eq_true, decide_eq_true_eq] at hn
      exact SrcShape.neverWrongW_of_shape_view (params := fun _ => ts)
        (view := treeViewOf a.anf.ctors (fun _ => a.tys 0)) (SrcShape.sigOk_of_cert hc) hroot ns
        hlen hwd hfit hn.1 (fun v hv => CellsExtDirect.cells_view_nat_ok hroot hn.2 v hv.nat_inv)
  · unfold Compile.cellsEnumRootOkOf at hn
    cases hroot : a.src.roots[0]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      simp only [hroot] at hn
      obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨hB, hinst⟩, hall⟩ := he
      refine SrcShape.neverWrongW_of_shape_view (params := fun _ => ts)
        (view := treeViewOf a.anf.ctors (fun _ => a.tys 0)) (SrcShape.sigOk_of_cert hc) hroot ns
        hlen hwd hfit hinst (SrcShape.view_enum_ok_any (sig := sc.sig) hB fun c' hc' => ?_)
      have hc2 := List.all_eq_true.1 hall c' hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      refine ⟨hc2.1, fun hnone => ?_⟩
      have h2 := hc2.2
      change (treeViewOf a.anf.ctors (fun _ => a.tys 0) 0 _).isSome = true at h2
      rw [hnone] at h2
      exact Bool.noConfusion h2
  · have hlenP : (SrcShape.paramShapes ts).length = ts.length := List.length_map ..
    rw [hlenP] at hn
    cases hroot : a.src.roots[0]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      cases hty : Compile.cellsTys a 0 with
      | none => simp [hroot, hty] at hn
      | some gt =>
        obtain ⟨G, ty⟩ := gt
        simp only [hroot, hty] at hn
        obtain ⟨⟨c', ls', σ⟩, hmem, he⟩ := List.any_eq_true.1 hn
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        obtain ⟨⟨⟨⟨hceq, hls⟩, hσ⟩, hread⟩, hmap⟩ := he
        subst hceq hls
        have hinst : sc.sig.inst c' []
            (IxCC.Shape.arrows (SrcShape.paramShapes ts) (SrcShape.resAfter ts.length σ)) := by
          show (c', ([] : Levels), _) ∈ sc.insts
          rw [← hσ]
          exact hmem
        exact SrcShape.neverWrongW_of_shape_view (params := fun _ => ts)
          (view := treeViewOf a.anf.ctors (fun _ => a.tys 0)) (SrcShape.sigOk_of_cert hc) hroot ns
          hlen hwd hfit hinst (fun v hv => CellsExtDirect.cells_view_tree_okT hty hmap hread v hv.toT)

/-- Direct word-parameter `ExtRes` object conclusion from `groundCheckExtResRW`, `SrcShape.certOk`,
`cellsDataRootOkW`, `dataResShapeBW`, and `LinkedAt.callBig` behavioural refinement. -/
theorem cellsExtW_direct_of_refines {V : Type w} [Ix.Kernel.SetTheory V]
    {kern : Src.KernelFront.Kernel} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {ts : List (Option Width)} {target : Ixon.Address} {sig : List FoTyExtP × FoTyExtP}
    {sc : SrcShape.Cert}
    (hg : groundCheckExtResRW kern a.src ann ts target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (Compile.cellsTys a 0) = .ok sig)
    (hc : SrcShape.certOk a.src sc = true)
    (hd : Compile.cellsDataRootOkW a sc 0 ts = true)
    (hw : dataResShapeBW a.src sc sig.2 ts = true)
    {L : X86.LinkedAt} {r : X86.Linked.Root} (hrTy : r.ty = a.tys 0)
    {Cov : Nat × List Nat → Prop}
    (href : (∀ w, some w ∈ ts → (Lam.Erase.Input.ofProgram a.src a.checked).wordUnboxAtB w = true) →
      ∀ ns, ns.length = ts.length → Cov (0, ns) →
        Sem.Behaviour.Refines Eq
          (Lang.behaviour
            (⟨(⟨a.src, a.checked, fun _ => ts⟩ : CheckedProgramW),
              treeViewOf a.anf.ctors (fun _ => r.ty)⟩ : Sem.Viewed CheckedProgramW) (0, ns))
          (Sem.behaviour (L.callBig r ns))) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.src.roots.head? = some (target, root) ∧
      keyOf kern.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = ts.length → ArgsFitW ts ns → Cov (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V kern.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval kern.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X ∧
              Denotes M.cval kern.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hg', hR, hu⟩ := groundCheckExtResRW_ok hg
  obtain ⟨hargs, sch, κ, root, hroot, hsch, hkey, happ, hden⟩ :=
    groundCheckExtResW_sound (V := V) hg'
  rw [hargs] at hden
  have hwd : ∀ w, some w ∈ ts → (sc.sig.words w).isSome := by
    unfold Compile.cellsDataRootOkW at hd
    rw [Bool.and_eq_true] at hd
    exact SrcShape.wordsOkB_spec hd.1
  have hr0 : a.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hfit hi => ?_⟩
  have hsafe := cells_neverWrong_of_dataRootW hc ns hns hfit hd
  have href' := href hu ns hns hi
  rw [hrTy] at href'
  obtain ⟨hback, hnw⟩ := cells_callBig_backward_of href' (L.callBig_mono r ns) hsafe
  refine ⟨fun k w hw' => ?_, hnw⟩
  obtain ⟨k', v, hv, hview⟩ := hback k w hw'
  change Lam.Erase.Proof.srcRunW ⟨a.src, a.checked, fun _ => ts⟩ (0, ns) k' = .ok v at hv
  unfold Lam.Erase.Proof.srcRunW at hv
  rw [hr0] at hv
  dsimp only at hv
  cases hsv : IxCC.Src.run a.src k' root (argValsW a.src ts ns) with
  | ok sv =>
    rw [hsv] at hv
    cases hv
    exact ExtDirectW.read_of_partsW (tys := fun _ => a.tys 0) hc hw hwd hroot hsch hR hns hfit hu
      hsv hview (fun M φ ρ => happ M ns hfit φ ρ) (fun M {_} {_} hA hO => hden M hA hsv hO)
  | stuck => rw [hsv] at hv; cases hv
  | trap => rw [hsv] at hv; cases hv
  | timeout => rw [hsv] at hv; cases hv
  | resource _ => rw [hsv] at hv; cases hv

end CellsExtDirectW

/-! ## Section 2: Headline End-to-End Word-Parameter Direct Object Theorems -/

/-- **Counted-cells direct data-result object soundness at mixed arbitrary-size `Nat` and
fixed-width word parameters `ts` (unoptimized `runCells`)**: for every covered input `ns`
satisfying `ArgsFitW ts ns` (no size bound on `none` / `Nat` slots; `< 2^w` on `some w` word
slots), every value `L.callBig r ns` returns is `some o`, `kreadExt` reads a kernel term `eo` off
`o` denoting the kernel application of root 0 to `argKE sch κ ts ns` in every kernel model, and
`L.callBig r ns` goes wrong at no clock. -/
theorem checkGroundReplayCellsExtW_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact}
    (hrun : runCells cfg P c E nUser diags ll = .ok a)
    {ts : List (Option Width)} {sc : SrcShape.Cert}
    (hs : Compile.checkShapeCellsExtW a E nUser ts = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {sig : List FoTyExtP × FoTyExtP}
    (hg : Compile.checkGroundReplayCellsExtW inp cfg (.unopt c) a E ts target limits ll = .ok sig)
    (hw : dataResShapeBW a.src sc sig.2 ts = true)
    {r0 : Recheck.Root} (hhead : a.roots.head? = some r0)
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hrTy : r.ty = r0.ty)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = ts.length → ArgsFitW ts ns → a.front.Covered c (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hc, hd, ⟨r0', hhead', hpar', hle5'⟩, hbool, harity, hshape, hroots, hnot0⟩ :=
    Compile.checkShapeCellsExtW_checks hs
  have hr0Eq : r0' = r0 := Option.some.inj (hhead'.symm.trans hhead)
  subst hr0Eq
  obtain ⟨hgRW, hgn⟩ := Compile.checkGroundReplayCellsExtW_ok hg
  obtain ⟨M⟩ := acceptedEnv_model V inp.kernel.acc
  have heqLib := cellsFront_natLibEqns_of_shape (runCells_parts hrun).frontOk M
    (CellsExtDirect.cellsEntriesRootsOk_spec hroots) hgn hc hbool harity
    (CellsExtDirect.cellsEntriesShapeOk_spec hshape)
  have hnotLib0 := CellsExtDirect.cellsNotLib0_spec hnot0
  obtain ⟨_, _, _, -, hr0Ty, -, -, -, -⟩ :=
    cellsArtifact_root0_facts (runCells_parts hrun).frontOk (runCells_roots_eq hrun) hhead hnotLib0
  exact CellsExtDirectW.cellsExtW_direct_of_refines (V := V) hgRW hc hd hw (hrTy.trans hr0Ty)
    (fun hu ns hns hcov =>
      cells_linkedAt_callBig_refinesW hrun hu (cellsReplayEntriesCover_of_natLibEqns heqLib)
        hhead hnotLib0 (hpar' ▸ hle5') hobj hinitSym hrSym hD hsite (hns.trans hpar'.symm) hcov)

/-- **Counted-cells direct data-result object soundness at mixed arbitrary-size `Nat` and
fixed-width word parameters `ts` (optimized + GC `runOptCells`)**: the conclusion of
`checkGroundReplayCellsExtW_direct` through `OptReplay.optStage` + `Lir.Gc.compactExports`. -/
theorem checkGroundReplayCellsExtW_opt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact}
    (hrun : runOptCells cfg P c E nUser diags ll = .ok a)
    {ts : List (Option Width)} {sc : SrcShape.Cert}
    (hs : Compile.checkShapeCellsExtW a E nUser ts = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {sig : List FoTyExtP × FoTyExtP}
    (hg : Compile.checkGroundReplayCellsExtW inp cfg (.opt c) a E ts target limits ll = .ok sig)
    (hw : dataResShapeBW a.src sc sig.2 ts = true)
    {r0 : Recheck.Root} (hhead : a.roots.head? = some r0)
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hrTy : r.ty = r0.ty)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.src.roots.head? = some (target, root) ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = ts.length → ArgsFitW ts ns → a.front.Covered c.cells (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (argKE sch κ ts ns)) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hc, hd, ⟨r0', hhead', hpar', hle5'⟩, hbool, harity, hshape, hroots, hnot0⟩ :=
    Compile.checkShapeCellsExtW_checks hs
  have hr0Eq : r0' = r0 := Option.some.inj (hhead'.symm.trans hhead)
  subst hr0Eq
  obtain ⟨hgRW, hgn⟩ := Compile.checkGroundReplayCellsExtW_ok hg
  obtain ⟨M⟩ := acceptedEnv_model V inp.kernel.acc
  have heqLib := cellsFront_natLibEqns_of_shape (runOptCells_parts hrun).frontOk M
    (CellsExtDirect.cellsEntriesRootsOk_spec hroots) hgn hc hbool harity
    (CellsExtDirect.cellsEntriesShapeOk_spec hshape)
  have hnotLib0 := CellsExtDirect.cellsNotLib0_spec hnot0
  obtain ⟨_, _, _, -, hr0Ty, -, -, -, -⟩ :=
    cellsArtifact_root0_facts (runOptCells_parts hrun).frontOk (runOptCells_roots_eq hrun)
      hhead hnotLib0
  exact CellsExtDirectW.cellsExtW_direct_of_refines (V := V) hgRW hc hd hw (hrTy.trans hr0Ty)
    (fun hu ns hns hcov =>
      cells_opt_linkedAt_callBig_refinesW hrun hu (cellsReplayEntriesCover_of_natLibEqns heqLib)
        hhead hnotLib0 (hpar' ▸ hle5') hobj hinitSym hrSym hD hsite (hns.trans hpar'.symm) hcov)

/-! ## Section 3: Axiom Pins -/

/-- info: 'IxCC.Correct.checkGroundReplayCellsExtW_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsExtW_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsExtW_opt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsExtW_opt_direct

end IxCC.Correct
