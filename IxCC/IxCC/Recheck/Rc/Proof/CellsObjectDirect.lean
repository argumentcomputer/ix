import IxCC.Recheck.Rc.Proof.CellsReplaySound
import IxCC.Lam.Erase.Proof.WordArgs

/-! # Direct Object-Level `LinkedAt.callBig` Soundness for Counted Cells (`CellsObjectDirect`)

Composes `runCells_linkedAt_callBig_refines` / `runOptCells_linkedAt_callBig_refines` with
`cells_src_callBig_refines_of` and `Lam.Erase.Proof.{erase_refines,erase_refinesW}` to give
direct object-level `X86.LinkedAt.callBig` refinement and backward observation extraction on
`CellsArtifact`:

* `CellsArtifact.tys`: root readback type lookup matching `Recheck.rootsOf`.
* `CellsArtifact.linkedBig` / `CellsArtifact.linkedAtBig`: canonical `X86.Linked` / `X86.LinkedAt`
  view of a counted-cells artifact targeting each root's `placedExport` symbol.
* `cells_linkedAt_callBig_refines_src`, `cells_opt_linkedAt_callBig_refines_src`: parametric over
  any source language `S` refining `a.lam` (covering both `CheckedProgram` and `CheckedProgramW`).
* `cells_linkedAt_callBig_refines_checked`, `cells_opt_linkedAt_callBig_refines_checked`:
  arbitrary-size `Nat` inputs (`CheckedProgram`).
* `cells_linkedAt_callBig_refinesW`, `cells_opt_linkedAt_callBig_refinesW`: mixed arbitrary-size
  `Nat` and fixed-width word inputs (`CheckedProgramW`).
* `cells_callBig_backward_of`: unpacks `Behaviour.Refines Eq` into backward observation extraction
  and unconditional `¬ GoesWrong` safety. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Lang Obs Result)
open IxCC.Lam.Erase.Proof (CheckedProgram CheckedProgramW)
open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Proof.Array.Cells (cells_lowerPublic_exact)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.X86 (Driver Linked LinkedAt)

/-! ## Section 1: Readback Type & Canonical `LinkedAt` View -/

/-- Readback signature and first-order type of root `r` of a `CellsArtifact`. -/
def CellsArtifact.tys (a : CellsArtifact) (r : Nat) : Option (Rt.Sig × Rt.FoTy) :=
  (a.src.roots[r]?).bind fun entry => Recheck.rootTy a.src a.cfg.base entry.2

/-- Linked root descriptor targeting the `placedExport` symbol of a counted-cells `Recheck.Root`. -/
def CellsArtifact.linkedBigRoot (r : Recheck.Root) : Linked.Root :=
  { symbol := Cfg.Rc.NatCells.placedSymbol r.symbol
    params := r.params
    ty := r.ty }

/-- Canonical `X86.Linked` object view of a `CellsArtifact`, exporting every root's
`placedExport` symbol. -/
def CellsArtifact.linkedBig (a : CellsArtifact) (driver : Driver) : Linked :=
  { object := a.backend.object
    init := Rt.Procs.initSymbol
    roots := a.roots.map CellsArtifact.linkedBigRoot
    driver }

/-- Two-site `X86.LinkedAt` view of a `CellsArtifact`. -/
def CellsArtifact.linkedAtBig (a : CellsArtifact) (driver : Driver) (site : Driver.Site) :
    LinkedAt :=
  ⟨a.linkedBig driver, site⟩

/-! ## Section 2: Root-0 Structural Extraction -/

/-- Recover root 0's source entry, readback type equality `r0.ty = a.tys 0`, exported `Fir.FunId`,
`cellsUserRoots` entry, `Fir.Fun` lookup, and parameter-count equality directly from
`a.roots.head? = some r0` and `hnotLib0`. -/
theorem cellsArtifact_root0_facts {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {r0 : Root}
    (hfront : runCellsFront cfg P c E nUser diags ll = .ok a.front)
    (hrootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))))
    (hhead : a.roots.head? = some r0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root) :
    ∃ addr root sourceFunction,
      a.src.roots[0]? = some (addr, r0.const) ∧
      r0.ty = a.tys 0 ∧
      a.fir.exports[0]? = some root ∧
      (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
        (Spec.rootsOf { names := cfg.names } a.cfg))[0]? = some (root, r0.symbol) ∧
      a.fir.fun? root = some sourceFunction ∧
      r0.params = sourceFunction.params.length := by
  have fp := runCellsFront_parts hfront
  obtain ⟨main, pairs, functions, adm⟩ := runCellsFront_admission hfront
  obtain ⟨-, -, hlowRoots, -, -⟩ := cells_lowerPublic_exact adm fp.lowerPublic
  have hexpEq : a.cfg.base.exports = a.fir.exports := Cfg.Rc.generate_exports fp.generate
  rw [hrootsEq] at hhead
  cases hsr : a.src.roots with
  | nil => simp [hsr, Recheck.rootsOf] at hhead
  | cons sr0 srs =>
    cases hes : a.cfg.base.exports with
    | nil => simp [hsr, hes, Recheck.rootsOf] at hhead
    | cons root es' =>
      cases hlr : a.lowered.runtime.roots with
      | nil => simp [hsr, hes, hlr, Recheck.rootsOf] at hhead
      | cons lr0 lrs =>
        obtain ⟨addr0, cid0⟩ := sr0
        obtain ⟨fn0, sym0⟩ := lr0
        have hrange :
            List.range ((addr0, cid0) :: srs).length =
              0 :: (List.range srs.length).map (· + 1) := by
          rw [List.length_cons, List.range_succ_eq_map]
        simp only [hsr, hes, hlr, hrange, List.zip_cons_cons, Recheck.rootsOf, List.head?_cons,
          Option.some.injEq] at hhead
        have hconstEq : r0.const = cid0 := by rw [← hhead]
        have htyEq : r0.ty = Recheck.rootTy a.src a.cfg.base cid0 := by rw [← hhead]
        have hsymEq : r0.symbol = sym0 := by rw [← hhead]
        have hparEq : r0.params = Recheck.cfgParams a.cfg.base root := by rw [← hhead]
        have hexp0 : a.fir.exports[0]? = some root := by
          rw [← hexpEq, hes]; rfl
        have hnotLib := hnotLib0 root hexp0
        have hkeep :
            (!Rt.NatCells.natPrims.any fun op => a.slow.entry op == some root) = true := by
          have hany :
              (Rt.NatCells.natPrims.any fun op => a.slow.entry op == some root) = false := by
            rw [List.any_eq_false]
            intro op hop
            simp only [beq_iff_eq]
            exact hnotLib op hop
          rw [hany]; rfl
        have hspecCons : ∃ symSpec rest,
            Spec.rootsOf { names := cfg.names } a.cfg = (root, symSpec) :: rest := by
          unfold Spec.rootsOf
          rw [hes]
          simp only [List.zipIdx_cons, List.map_cons, List.lookup, beq_self_eq_true,
            Option.getD_some]
          exact ⟨_, _, rfl⟩
        obtain ⟨symSpec, rest, hspec⟩ := hspecCons
        have huserCons :
            Cfg.Rc.ArrayInline.cellsUserRoots a.slow (Spec.rootsOf { names := cfg.names } a.cfg) =
              (root, symSpec) ::
                rest.filter fun (f, _) =>
                  !Rt.NatCells.natPrims.any fun op => a.slow.entry op == some f := by
          unfold Cfg.Rc.ArrayInline.cellsUserRoots
          rw [hspec, List.filter_cons]
          simp only [hkeep, ↓reduceIte]
        have hsymSpecEq : symSpec = sym0 := by
          dsimp only [CellsArtifact.front] at hlowRoots
          rw [hlr, huserCons] at hlowRoots
          simp only [Cfg.Rc.NatCells.wrappedRoots, List.zipIdx_cons, List.map_cons,
            List.cons.injEq, Prod.mk.injEq] at hlowRoots
          exact hlowRoots.1.2.symm
        obtain ⟨sfd, hsfd⟩ := cellsFront_export_fun? hfront (List.mem_of_getElem? hexp0)
        have hlt : root < a.fir.size := Cfg.Rc.checkScopedProgramN_dense adm.scopedProgram hsfd
        obtain ⟨cfd, _, hcfd, _, source, body, hsrc, -, hlow, -, -⟩ :=
          Cfg.Rc.generate_entry fp.generate hlt
        dsimp only [CellsArtifact.front] at hcfd hsrc hlow
        have hlenEq : r0.params = source.params.length := by
          rw [hparEq]
          simp only [Recheck.cfgParams, hcfd, hlow, Cfg.Rc.lowerFunction_params,
            Option.map_some, Option.getD_some, List.length_map]
        have htys0 : a.tys 0 = Recheck.rootTy a.src a.cfg.base cid0 := by
          unfold CellsArtifact.tys
          rw [hsr]
          rfl
        refine ⟨addr0, root, source, ?_, htyEq.trans htys0.symm, hexp0, ?_, hsrc, hlenEq⟩
        · rw [hconstEq]; rfl
        · rw [huserCons, hsymEq, hsymSpecEq]; rfl

/-! ## Section 3: Parametric `Src` → `LinkedAt.callBig` Refinement -/

/-- **Unoptimized counted-cells object refinement from any source language `S` refining `a.lam`**:
directly from `runCells`, `L.callBig r ns` refines the viewed source `(⟨s, treeViewOf ...⟩)` on
arbitrary-size `ns : List Nat`. -/
theorem cells_linkedAt_callBig_refines_src {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {S : Type} [Lang (Nat × List Nat) S] (s : S)
    (hS : Sem.Refines s a.lam)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    {r0 : Root} (hhead : a.roots.head? = some r0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hle5 : r0.params ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = r0.params) (hcov : a.front.Covered c (0, ns)) :
    Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨s, treeViewOf a.anf.ctors (fun _ => r.ty)⟩ : Sem.Viewed S) (0, ns))
      (Sem.behaviour (L.callBig r ns)) := by
  have hp := runCells_parts h
  obtain ⟨_, root, sfd, -, -, hexp0, h0, hsfd, hparEq⟩ :=
    cellsArtifact_root0_facts hp.frontOk (runCells_roots_eq h) hhead hnotLib0
  have hF : a.fir = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir)) := by
    show a.front.fir = _
    rw [hp.frontParts.firEq, hp.frontParts.boxedFirEq, hp.frontParts.optFirEq]
    rfl
  have hback := runCells_linkedAt_callBig_refines h h0 entries hsfd (hparEq ▸ hle5)
    hobj hinitSym hrSym hD hsite (arity.trans hparEq)
  exact cells_src_callBig_refines_of s hS hp.frontParts.anf hp.frontParts.fir hF
    hexp0 hsfd (arity.trans hparEq) hcov hback

/-- **Optimized + GC counted-cells object refinement from any source language `S` refining
`a.lam`**: directly from `runOptCells`, `L.callBig r ns` refines the viewed source on
arbitrary-size `ns : List Nat`. -/
theorem cells_opt_linkedAt_callBig_refines_src {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {S : Type} [Lang (Nat × List Nat) S] (s : S)
    (hS : Sem.Refines s a.lam)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    {r0 : Root} (hhead : a.roots.head? = some r0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hle5 : r0.params ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = r0.params) (hcov : a.front.Covered c.cells (0, ns)) :
    Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨s, treeViewOf a.anf.ctors (fun _ => r.ty)⟩ : Sem.Viewed S) (0, ns))
      (Sem.behaviour (L.callBig r ns)) := by
  have hp := runOptCells_parts h
  obtain ⟨_, root, sfd, -, -, hexp0, h0, hsfd, hparEq⟩ :=
    cellsArtifact_root0_facts hp.frontOk (runOptCells_roots_eq h) hhead hnotLib0
  have hF : a.fir = Own.Plain.plainLowerFir
      (Cfg.Rc.NatCells.Box.run (Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir)) := by
    show a.front.fir = _
    rw [hp.frontParts.firEq, hp.frontParts.boxedFirEq, hp.frontParts.optFirEq]
    rfl
  have hback := runOptCells_linkedAt_callBig_refines h h0 entries hsfd (hparEq ▸ hle5)
    hobj hinitSym hrSym hD hsite (arity.trans hparEq)
  exact cells_src_callBig_refines_of s hS hp.frontParts.anf hp.frontParts.fir hF
    hexp0 hsfd (arity.trans hparEq) hcov hback

/-! ## Section 4: `CheckedProgram` and `CheckedProgramW` Specializations -/

/-- Unoptimized `CheckedProgram` → `L.callBig` refinement for arbitrary-size `Nat` inputs. -/
theorem cells_linkedAt_callBig_refines_checked {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    {r0 : Root} (hhead : a.roots.head? = some r0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hle5 : r0.params ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = r0.params) (hcov : a.front.Covered c (0, ns)) :
    Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => r.ty)⟩ :
          Sem.Viewed CheckedProgram) (0, ns))
      (Sem.behaviour (L.callBig r ns)) := by
  obtain ⟨_, herase⟩ := (runCells_parts h).frontParts.erase
  exact cells_linkedAt_callBig_refines_src h (⟨a.src, a.checked⟩ : CheckedProgram)
    (Lam.Erase.Proof.erase_refines herase) entries hhead hnotLib0 hle5
    hobj hinitSym hrSym hD hsite arity hcov

/-- Optimized + GC `CheckedProgram` → `L.callBig` refinement for arbitrary-size `Nat` inputs. -/
theorem cells_opt_linkedAt_callBig_refines_checked {cfg : Config} {P : Src.Program}
    {c : CellsOptCert} {E : List NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    {r0 : Root} (hhead : a.roots.head? = some r0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hle5 : r0.params ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = r0.params) (hcov : a.front.Covered c.cells (0, ns)) :
    Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => r.ty)⟩ :
          Sem.Viewed CheckedProgram) (0, ns))
      (Sem.behaviour (L.callBig r ns)) := by
  obtain ⟨_, herase⟩ := (runOptCells_parts h).frontParts.erase
  exact cells_opt_linkedAt_callBig_refines_src h (⟨a.src, a.checked⟩ : CheckedProgram)
    (Lam.Erase.Proof.erase_refines herase) entries hhead hnotLib0 hle5
    hobj hinitSym hrSym hD hsite arity hcov

/-- Unoptimized `CheckedProgramW` → `L.callBig` refinement for mixed arbitrary-size `Nat` and
fixed-width word parameters `ts`. -/
theorem cells_linkedAt_callBig_refinesW {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    {ts : List (Option Src.Width)}
    (hu : ∀ w, some w ∈ ts → (Lam.Erase.Input.ofProgram a.src a.checked).wordUnboxAtB w = true)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    {r0 : Root} (hhead : a.roots.head? = some r0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hle5 : r0.params ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = r0.params) (hcov : a.front.Covered c (0, ns)) :
    Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨(⟨a.src, a.checked, fun _ => ts⟩ : CheckedProgramW),
          treeViewOf a.anf.ctors (fun _ => r.ty)⟩ : Sem.Viewed CheckedProgramW) (0, ns))
      (Sem.behaviour (L.callBig r ns)) := by
  obtain ⟨_, herase⟩ := (runCells_parts h).frontParts.erase
  exact cells_linkedAt_callBig_refines_src h (⟨a.src, a.checked, fun _ => ts⟩ : CheckedProgramW)
    (Lam.Erase.Proof.erase_refinesW herase (fun _ => ts)
      (fun _ w hw => Lam.Erase.Proof.wordUnboxAt_of_B (hu w hw)))
    entries hhead hnotLib0 hle5 hobj hinitSym hrSym hD hsite arity hcov

/-- Optimized + GC `CheckedProgramW` → `L.callBig` refinement for mixed arbitrary-size `Nat` and
fixed-width word parameters `ts`. -/
theorem cells_opt_linkedAt_callBig_refinesW {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    {ts : List (Option Src.Width)}
    (hu : ∀ w, some w ∈ ts → (Lam.Erase.Input.ofProgram a.src a.checked).wordUnboxAtB w = true)
    (entries : CellsReplayEntriesCover cfg ll a 0)
    {r0 : Root} (hhead : a.roots.head? = some r0)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (hle5 : r0.params ≤ 5)
    {L : LinkedAt} {r : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    {ns : List Nat} (arity : ns.length = r0.params) (hcov : a.front.Covered c.cells (0, ns)) :
    Sem.Behaviour.Refines Eq
      (Lang.behaviour
        (⟨(⟨a.src, a.checked, fun _ => ts⟩ : CheckedProgramW),
          treeViewOf a.anf.ctors (fun _ => r.ty)⟩ : Sem.Viewed CheckedProgramW) (0, ns))
      (Sem.behaviour (L.callBig r ns)) := by
  obtain ⟨_, herase⟩ := (runOptCells_parts h).frontParts.erase
  exact cells_opt_linkedAt_callBig_refines_src h (⟨a.src, a.checked, fun _ => ts⟩ : CheckedProgramW)
    (Lam.Erase.Proof.erase_refinesW herase (fun _ => ts)
      (fun _ w hw => Lam.Erase.Proof.wordUnboxAt_of_B (hu w hw)))
    entries hhead hnotLib0 hle5 hobj hinitSym hrSym hD hsite arity hcov

/-! ## Section 5: Backward Observation Extraction & Safety -/

/-- Unpack `Behaviour.Refines Eq` from a viewed source language `⟨s, view⟩` into backward
observation extraction and unconditional `¬ GoesWrong` safety. -/
theorem cells_callBig_backward_of {S : Type} [Lang (Nat × List Nat) S] {s : S}
    {view : Nat → Option Obs → Option (Option Obs)} {ns : List Nat}
    {c : Nat → Result (Option Obs)}
    (href : Sem.Behaviour.Refines Eq
      (Lang.behaviour (⟨s, view⟩ : Sem.Viewed S) (0, ns))
      (Sem.behaviour c))
    (hmono : Sem.ClockMono c)
    (hsafe : ∀ k', ¬ (Lang.run (⟨s, view⟩ : Sem.Viewed S) (0, ns) k').GoesWrong) :
    (∀ k o, c k = .ok o →
      ∃ k' v, Lang.run s (0, ns) k' = .ok v ∧ view 0 (Lang.obs v) = some o) ∧
    (∀ k, ¬ (c k).GoesWrong) := by
  let V : Sem.Viewed S := ⟨s, view⟩
  have hmonoV := Lang.mono V (0, ns)
  refine ⟨fun k o hc => ?_, fun k hgw => ?_⟩
  · have hbt : Sem.behaviour c = .terminates o :=
      (Sem.behaviour_eq_terminates_iff hmono).mpr ⟨k, hc⟩
    rw [hbt] at href
    generalize hsrc : Lang.behaviour V (0, ns) = bs at href
    cases href with
    | terminates hEq =>
      subst hEq
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_terminates_iff hmonoV).mp hsrc
      obtain ⟨v, hv, hview⟩ := Sem.Viewed.run_ok hk'
      exact ⟨k', v, hv, hview⟩
    | stuck =>
      obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
      exact absurd (by rw [hk']; trivial) (hsafe k')
  · cases hc : c k with
    | ok _ | timeout | resource _ => rw [hc] at hgw; exact hgw
    | trap =>
      have hbt : Sem.behaviour c = .trap := (Sem.behaviour_eq_trap_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : Lang.behaviour V (0, ns) = bs at href
      cases href with
      | trap =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_trap_iff hmonoV).mp hsrc
        exact hsafe k' (by rw [hk']; trivial)
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
        exact hsafe k' (by rw [hk']; trivial)
    | stuck =>
      have hbt : Sem.behaviour c = .stuck := (Sem.behaviour_eq_stuck_iff hmono).mpr ⟨k, hc⟩
      rw [hbt] at href
      generalize hsrc : Lang.behaviour V (0, ns) = bs at href
      cases href with
      | stuck =>
        obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoV).mp hsrc
        exact hsafe k' (by rw [hk']; trivial)

end IxCC.Recheck.RcReplay
