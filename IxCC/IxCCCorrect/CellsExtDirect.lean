import IxCC.Compile.CellsDirect
import IxCC.Recheck.Rc.Proof.CellsObjectDirect
import IxCCCorrect.CellsEndToEnd
import IxCCCorrect.GroundArrayLT
import IxCCCorrect.GroundExtDirect
import IxCCCorrect.GroundStrRes
import IxCCCorrect.TrapFreeB

/-!
# Direct Data-Result and `String`-Result Object Soundness on Counted Cells (`IxCCCorrect.CellsExtDirect`)

End-to-end direct object soundness theorems for counted-cells (`natCells := true`) artifacts
(`runCells` and `runOptCells`) called through `X86.LinkedAt.callBig` on arbitrary-size `Nat`
arguments (no `< 2^63` cap on inputs or results):

* **Scalar/no-trap data results** (`checkGroundReplayCellsExt_direct`,
  `checkGroundReplayCellsExt_opt_direct`): under `checkShapeCellsExt` (`SrcShape.certOk`),
  `checkGroundReplayCellsExt`, and `dataResShapeB`, every returned value `w` from `L.callBig r ns`
  is `some o` with `kreadExt ... o = some eo`, `eo` and the kernel application of root 0 to
  `ns.map litE` denote the same set in every kernel model, and `¬ (L.callBig r ns k).GoesWrong`
  at every clock `k`.
* **Array-route data results** (`checkGroundReplayCellsAExt_direct`,
  `checkGroundReplayCellsAExt_opt_direct`): under `checkShapeCellsAExt` (`SrcShape.certOkT`),
  `checkGroundReplayCellsAExt` (which checks `groundCheckAExtResRTB` and `groundNatEntriesT` on
  the extended trap-free kernel), and `dataResShapeB`, delivers the same direct `kreadExt` +
  `Denotes` agreement and unconditional `¬ (L.callBig r ns k).GoesWrong` (covering `Array`,
  `ByteArray`, `Prod`, `List`, and `NatLib` entries using limb primitives).
* **`String` results** (`checkGroundReplayCellsAStr_direct`,
  `checkGroundReplayCellsAStr_opt_direct`): under `checkShapeCellsAExt`,
  `checkGroundReplayCellsAStr`, and `strResShapeB`, every returned value `w` satisfies both
  `StrObsRead` (`kreadExt ... .byteArray` + `StrCallIs`) and `StrResRead`, with unconditional
  `¬ (L.callBig r ns k).GoesWrong` and `∀ fuel, Src.run ... ≠ .trap`. -/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Src (Value Term CId Program Levels)
open IxCC.Grounding
open IxCC.Sem (Lang Obs Result)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Recheck.RcReplay
  (CellsCert CellsOptCert CellsArtifact CellsReplayEntriesCover treeViewOf
   runCells runOptCells runCells_parts runOptCells_parts runCells_roots_eq runOptCells_roots_eq
   cellsArtifact_root0_facts cells_linkedAt_callBig_refines_checked
   cells_opt_linkedAt_callBig_refines_checked cells_callBig_backward_of)

universe w

namespace CellsExtDirect

/-! ## Section 1: `NatLib` Gate Specs & Root-0 Progress on `CellsArtifact` -/

theorem cellsEntriesShapeOk_spec {src : Src.Program} {sc : SrcShape.Cert}
    {E : List Recheck.NatLib.Entry} (h : Exe.Cert.cellsEntriesShapeOkB src sc E = true) :
    ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∃ res, natEntryResTy src ent.op = some res ∧
        shapeRootB src sc ent.entry ent.op.arity res = true := by
  intro ent hmem hop
  have hall := List.all_eq_true.mp h ent hmem
  have hcont : Rt.NatCells.natPrims.contains ent.op = true := List.contains_iff_mem.mpr hop
  simp only [hcont, ↓reduceIte] at hall
  cases hres : natEntryResTy src ent.op with
  | none => rw [hres] at hall; cases hall
  | some res =>
    rw [hres] at hall
    exact ⟨res, rfl, hall⟩

theorem cellsEntriesRootsOk_spec {src : Src.Program} {nUser : Nat}
    {E : List Recheck.NatLib.Entry} (h : Exe.Cert.cellsEntriesRootsOkB src nUser E = true) :
    ∀ j ent, E[j]? = some ent → ∃ addr, src.roots[nUser + j]? = some (addr, ent.entry) := by
  intro j ent hE
  have hlt : j < E.length := (List.getElem?_eq_some_iff.mp hE).1
  have hall := List.all_eq_true.mp h j (List.mem_range.mpr hlt)
  rw [hE] at hall
  cases hsr : src.roots[nUser + j]? with
  | none => rw [hsr] at hall; cases hall
  | some ar =>
    obtain ⟨addr, c⟩ := ar
    rw [hsr] at hall
    exact ⟨addr, by rw [beq_iff_eq.mp hall]⟩

theorem cellsNotLib0_spec {F : Fir.Program} {slow : Rt.NatCells.NatSlow}
    (h : Exe.Cert.cellsNotLib0B F slow = true) :
    ∀ root, F.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, slow.entry op ≠ some root := by
  intro root h0 op hop
  unfold Exe.Cert.cellsNotLib0B at h
  rw [h0] at h
  exact bne_iff_ne.mp (List.all_eq_true.mp h op hop)

theorem cells_view_nat_ok {a : CellsArtifact} {addr : Ixon.Address} {c : CId}
    (hroot : a.src.roots[0]? = some (addr, c)) (hres : Recheck.resultTy a.src c = some .nat)
    (v : Value) (hv : ∃ n, v = .lit n) :
    treeViewOf a.anf.ctors (fun _ => a.tys 0) 0 (Lang.obs (S := CheckedProgram)
      ((Lam.Erase.Input.ofProgram a.src a.checked, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨n, rfl⟩ := hv
  have hty : a.tys 0 = some ({}, Rt.FoTy.nat) := by
    simp [CellsArtifact.tys, hroot, Recheck.rootTy, hres]
  have hobs : Lang.obs (S := CheckedProgram)
      ((Lam.Erase.Input.ofProgram a.src a.checked, Value.lit n) : Lang.Val CheckedProgram) =
      some (.nat n) := obsOf_lit _ n
  rw [hobs]
  simp [treeViewOf, hty, Rt.Rc.Procs.Readback.treeView]

theorem cells_view_tree_okT {a : CellsArtifact} {sc : SrcShape.Cert} {G : Rt.Sig}
    {ty : Rt.FoTy} {m : List (Nat × Nat)} {ρ : IxCC.Shape.Shape}
    (hty : a.tys 0 = some (G, ty))
    (hm : SrcShape.mapReads a.src (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors G
      sc.datas m = true)
    (hρ : SrcShape.readsOk a.src (Lam.Erase.Input.ofProgram a.src a.checked) sc.datas m ρ ty = true)
    (v : Value) (hv : SrcShape.ValOkT a.src sc.sig v ρ) :
    treeViewOf a.anf.ctors (fun _ => a.tys 0) 0 (Lang.obs (S := CheckedProgram)
      ((Lam.Erase.Input.ofProgram a.src a.checked, v) : Lang.Val CheckedProgram)) ≠ none := by
  obtain ⟨w, o, hw, ho, ht⟩ := SrcShape.reads_ltT hm (sizeOf v + 1) v ρ ty (Nat.lt_succ_self _) hv hρ
  have hobs : Lang.obs (S := CheckedProgram)
      ((Lam.Erase.Input.ofProgram a.src a.checked, v) : Lang.Val CheckedProgram) = some o := by
    show (Lam.Erase.eraseVal _ v).bind Lam.Erase.Proof.obsV = some o
    rw [hw]
    exact ho
  rw [hobs]
  obtain ⟨o', ho'⟩ := Option.isSome_iff_exists.1 ht
  simp [treeViewOf, hty, ho']

/-- Unconditional functional progress (`NeverWrong`) at root 0 of a `CellsArtifact` from
`SrcShape.certOk` and `Compile.cellsDataRootOk`. -/
theorem cells_neverWrong_of_dataRoot {a : CellsArtifact} {sc : SrcShape.Cert}
    (hc : SrcShape.certOk a.src sc = true) (ns : List Nat)
    (hd : Compile.cellsDataRootOk a sc 0 ns.length = true) :
    ∀ k, ¬ (Lang.run
      (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => a.tys 0)⟩ :
        Sem.Viewed CheckedProgram) (0, ns) k).GoesWrong := by
  unfold Compile.cellsDataRootOk at hd
  simp only [Bool.or_eq_true] at hd
  rcases hd with (hn | hn) | hn
  · unfold SrcShape.natRootOk at hn
    cases hroot : a.src.roots[0]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      simp only [hroot, Bool.and_eq_true, decide_eq_true_eq] at hn
      exact SrcShape.neverWrong_of_shape_view (sig := sc.sig)
        (view := treeViewOf a.anf.ctors (fun _ => a.tys 0)) (SrcShape.sigOk_of_cert hc) hroot ns
        hn.1 (fun v hv => cells_view_nat_ok hroot hn.2 v hv.nat_inv)
  · unfold Compile.cellsEnumRootOk at hn
    cases hroot : a.src.roots[0]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      simp only [hroot] at hn
      obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨hB, hinst⟩, hall⟩ := he
      refine SrcShape.neverWrong_of_shape_view (sig := sc.sig)
        (view := treeViewOf a.anf.ctors (fun _ => a.tys 0)) (SrcShape.sigOk_of_cert hc) hroot ns
        hinst (SrcShape.view_enum_ok_any (sig := sc.sig) hB fun c' hc' => ?_)
      have hc2 := List.all_eq_true.1 hall c' hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      refine ⟨hc2.1, fun hnone => ?_⟩
      have h2 := hc2.2
      change (treeViewOf a.anf.ctors (fun _ => a.tys 0) 0 _).isSome = true at h2
      rw [hnone] at h2
      exact Bool.noConfusion h2
  · unfold SrcShape.treeRootOkOn at hn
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
        have hinst : (c', ([] : Levels),
            IxCC.Shape.arrows (List.replicate ns.length .nat) (SrcShape.resAfter ns.length σ)) ∈
              sc.insts := by
          rw [← hσ]
          exact hmem
        exact SrcShape.neverWrong_of_shape_view (sig := sc.sig)
          (view := treeViewOf a.anf.ctors (fun _ => a.tys 0)) (SrcShape.sigOk_of_cert hc) hroot ns
          hinst (fun v hv => cells_view_tree_okT hty hmap hread v hv.toT)

/-- Trap-allowing progress (`NeverStuck`) at root 0 of a `CellsArtifact` from `SrcShape.certOkT`
and `Compile.cellsDataRootOk`. -/
theorem cells_neverStuck_of_dataRootT {a : CellsArtifact} {sc : SrcShape.Cert}
    (hc : SrcShape.certOkT a.src sc = true) (ns : List Nat)
    (hd : Compile.cellsDataRootOk a sc 0 ns.length = true) :
    ∀ k, Lang.run
      (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => a.tys 0)⟩ :
        Sem.Viewed CheckedProgram) (0, ns) k ≠ .stuck := by
  unfold Compile.cellsDataRootOk at hd
  simp only [Bool.or_eq_true] at hd
  rcases hd with (hn | hn) | hn
  · unfold SrcShape.natRootOk at hn
    cases hroot : a.src.roots[0]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      simp only [hroot, Bool.and_eq_true, decide_eq_true_eq] at hn
      exact SrcShape.neverStuck_of_checkT (view := treeViewOf a.anf.ctors (fun _ => a.tys 0))
        hc hroot ns hn.1 (fun v hv => cells_view_nat_ok hroot hn.2 v hv.nat_inv)
  · unfold Compile.cellsEnumRootOk at hn
    cases hroot : a.src.roots[0]? with
    | none => simp [hroot] at hn
    | some e =>
      obtain ⟨addr, c⟩ := e
      simp only [hroot] at hn
      obtain ⟨⟨B, cs⟩, -, he⟩ := List.any_eq_true.1 hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at he
      obtain ⟨⟨hB, hinst⟩, hall⟩ := he
      refine SrcShape.neverStuck_of_checkT (view := treeViewOf a.anf.ctors (fun _ => a.tys 0))
        hc hroot ns hinst (SrcShape.view_enum_okT (sig := sc.sig) hB fun c' hc' => ?_)
      have hc2 := List.all_eq_true.1 hall c' hc'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2
      refine ⟨hc2.1, fun hnone => ?_⟩
      have h2 := hc2.2
      change (treeViewOf a.anf.ctors (fun _ => a.tys 0) 0 _).isSome = true at h2
      rw [hnone] at h2
      exact Bool.noConfusion h2
  · unfold SrcShape.treeRootOkOn at hn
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
        have hinst : (c', ([] : Levels),
            IxCC.Shape.arrows (List.replicate ns.length .nat) (SrcShape.resAfter ns.length σ)) ∈
              sc.insts := by
          rw [← hσ]
          exact hmem
        exact SrcShape.neverStuck_of_checkT (view := treeViewOf a.anf.ctors (fun _ => a.tys 0))
          hc hroot ns hinst (cells_view_tree_okT hty hmap hread)

/-- Combine `NeverStuck` on the viewed source with `Src.run ≠ .trap` into unconditional
`¬ GoesWrong` on the viewed source. -/
theorem cells_neverWrong_of_neverStuck_noTrap {a : CellsArtifact} {target : Ixon.Address}
    {root : CId} {ns : List Nat}
    (hroot : a.src.roots.head? = some (target, root))
    (hnst : ∀ k, Lang.run
      (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => a.tys 0)⟩ :
        Sem.Viewed CheckedProgram) (0, ns) k ≠ .stuck)
    (hnt : ∀ fuel, IxCC.Src.run a.src fuel root (ns.map Value.lit) ≠ .trap) :
    ∀ k, ¬ (Lang.run
      (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => a.tys 0)⟩ :
        Sem.Viewed CheckedProgram) (0, ns) k).GoesWrong := by
  have hr0 : a.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  intro k hgw
  have hstuck := hnst k
  have hrun : Lang.run
      (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => a.tys 0)⟩ :
        Sem.Viewed CheckedProgram) (0, ns) k =
      ((IxCC.Src.run a.src k root (ns.map Value.lit)).map
        fun v => (Lam.Erase.Input.ofProgram a.src a.checked, v)).bind
          (fun v => Sem.viewResult (treeViewOf a.anf.ctors (fun _ => a.tys 0)) 0
            (Lang.obs (S := CheckedProgram) v)) := by
    change (Lam.Erase.Proof.srcRun ⟨a.src, a.checked⟩ (0, ns) k).bind _ = _
    unfold Lam.Erase.Proof.srcRun
    rw [hr0]
    rfl
  rw [hrun] at hgw hstuck
  cases hsrc : IxCC.Src.run a.src k root (ns.map Value.lit) with
  | ok v =>
    rw [hsrc] at hgw hstuck
    simp only [Result.map, Result.bind, Sem.viewResult] at hgw hstuck
    split at hgw <;> simp_all [Result.GoesWrong]
  | timeout => rw [hsrc] at hgw; simp [Result.map, Result.bind, Result.GoesWrong] at hgw
  | stuck => rw [hsrc] at hstuck; exact hstuck rfl
  | trap => exact hnt k hsrc
  | resource _ => rw [hsrc] at hgw; simp [Result.map, Result.bind, Result.GoesWrong] at hgw

/-! ## Section 2: Shared Core Composition Lemmas -/

/-- Direct `ExtRes` object conclusion from `groundCheckExtResR`, `SrcShape.certOk`,
`cellsDataRootOk`, `dataResShapeB`, and `LinkedAt.callBig` behavioural refinement. -/
theorem cellsExt_direct_of_refines {V : Type w} [Ix.Kernel.SetTheory V]
    {kern : Src.KernelFront.Kernel} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {n : Nat} {target : Ixon.Address} {sig : List FoTyExtP × FoTyExtP} {sc : SrcShape.Cert}
    (hg : groundCheckExtResR kern a.src ann n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (Compile.cellsTys a 0) = .ok sig)
    (hc : SrcShape.certOk a.src sc = true)
    (hd : Compile.cellsDataRootOk a sc 0 n = true)
    (hw : dataResShapeB a.src sc sig.2 n = true)
    {L : X86.LinkedAt} {r : X86.Linked.Root} (hrTy : r.ty = a.tys 0)
    {Cov : Nat × List Nat → Prop}
    (href : ∀ ns, ns.length = n → Cov (0, ns) →
      Sem.Behaviour.Refines Eq
        (Lang.behaviour
          (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => r.ty)⟩ :
            Sem.Viewed CheckedProgram) (0, ns))
        (Sem.behaviour (L.callBig r ns))) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.src.roots.head? = some (target, root) ∧
      keyOf kern.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → Cov (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V kern.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval kern.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval kern.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hg', hR⟩ := groundCheckExtResR_ok hg
  obtain ⟨hargs, sch, κ, root, hroot, hsch, hkey, happ, hden⟩ :=
    groundCheckExtRes_sound (V := V) hg'
  rw [hargs] at hden
  have hr0 : a.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  have hsafe := cells_neverWrong_of_dataRoot hc ns (hns.symm ▸ hd)
  have href' := href ns hns hi
  rw [hrTy] at href'
  obtain ⟨hback, hnw⟩ := cells_callBig_backward_of href' (L.callBig_mono r ns) hsafe
  refine ⟨fun k w hw' => ?_, hnw⟩
  obtain ⟨k', v, hv, hview⟩ := hback k w hw'
  change Lam.Erase.Proof.srcRun ⟨a.src, a.checked⟩ (0, ns) k' = .ok v at hv
  unfold Lam.Erase.Proof.srcRun at hv
  rw [hr0] at hv
  dsimp only at hv
  cases hsv : IxCC.Src.run a.src k' root (ns.map .lit) with
  | ok sv =>
    rw [hsv] at hv
    cases hv
    exact ExtDirect.read_of_parts (tys := fun _ => a.tys 0) hc hw hroot hsch hR hns hsv hview
      (fun M φ ρ => happ M ns hns φ ρ) (fun M {_} {_} hA hO => hden M hA hsv hO)
  | stuck => rw [hsv] at hv; cases hv
  | trap => rw [hsv] at hv; cases hv
  | timeout => rw [hsv] at hv; cases hv
  | resource _ => rw [hsv] at hv; cases hv

/-- Direct array-route `ExtRes` object conclusion from `groundCheckAExtResR`,
`groundCheckAExtResT`, `SrcShape.certOkT`, `cellsDataRootOk`, `dataResShapeB`, and
`LinkedAt.callBig` behavioural refinement — with unconditional `¬ GoesWrong`. -/
theorem cellsAExt_direct_of_refines {V : Type w} [Ix.Kernel.SetTheory V]
    {kern k' : Src.KernelFront.Kernel} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {n : Nat} {target : Ixon.Address} {res res' : FoTyExtP} {sc : SrcShape.Cert}
    {ltKeys : List (CId × Ixon.Address)}
    (hgR : groundCheckAExtResR kern a.src ann n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (Compile.cellsTys a 0) = .ok res)
    (hgT : groundCheckAExtResT k' a.src ann n target ltKeys = .ok res')
    (hc : SrcShape.certOkT a.src sc = true)
    (hd : Compile.cellsDataRootOk a sc 0 n = true)
    (hw : dataResShapeB a.src sc res n = true)
    {L : X86.LinkedAt} {r : X86.Linked.Root} (hrTy : r.ty = a.tys 0)
    {Cov : Nat × List Nat → Prop}
    (href : ∀ ns, ns.length = n → Cov (0, ns) →
      Sem.Behaviour.Refines Eq
        (Lang.behaviour
          (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => r.ty)⟩ :
            Sem.Viewed CheckedProgram) (0, ns))
        (Sem.behaviour (L.callBig r ns))) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root : CId),
      a.src.roots.head? = some (target, root) ∧
      keyOf kern.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → Cov (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ res o = some eo ∧
            ∀ (M : Model V kern.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval kern.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval kern.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hgA, hR⟩ := groundCheckAExtResR_ok hgR
  obtain ⟨sch, κ, lpsOf, Sl, Inst, aux, root, hroot, hsch, hkey, hG⟩ :=
    groundCheckAExtRes_sound hgA
  obtain ⟨-, rootT, hrootT, hNT⟩ := groundCheckAExtResT_noTrap hgT V
  have hrtEq : rootT = root :=
    (Prod.mk.inj (Option.some.inj (hrootT.symm.trans hroot))).2
  rw [hrtEq] at hNT
  have hr0 : a.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  refine ⟨sch, κ, root, hroot, hkey, fun ns hns hi => ?_⟩
  have hnst := cells_neverStuck_of_dataRootT hc ns (hns.symm ▸ hd)
  have hsafe := cells_neverWrong_of_neverStuck_noTrap hroot hnst (hNT ns hns)
  have href' := href ns hns hi
  rw [hrTy] at href'
  obtain ⟨hback, hnw⟩ := cells_callBig_backward_of href' (L.callBig_mono r ns) hsafe
  refine ⟨fun k w hw' => ?_, hnw⟩
  obtain ⟨k', v, hv, hview⟩ := hback k w hw'
  change Lam.Erase.Proof.srcRun ⟨a.src, a.checked⟩ (0, ns) k' = .ok v at hv
  unfold Lam.Erase.Proof.srcRun at hv
  rw [hr0] at hv
  dsimp only at hv
  cases hsv : IxCC.Src.run a.src k' root (ns.map .lit) with
  | ok sv =>
    rw [hsv] at hv
    cases hv
    subst hns
    exact ExtDirect.read_of_partsT (tys := fun _ => a.tys 0) hc hw hroot hsch hR rfl hsv hview
      (fun M {_} hO φ ρ => hG.same M hsv (foValExtR_of_RPB hO) φ ρ)
  | stuck => rw [hsv] at hv; cases hv
  | trap => rw [hsv] at hv; cases hv
  | timeout => rw [hsv] at hv; cases hv
  | resource _ => rw [hsv] at hv; cases hv

/-- Direct `String`-result object conclusion from `groundCheckAStrResR`, `groundCheckAStrResT`,
`SrcShape.certOkT`, `cellsDataRootOk`, `strResShapeB`, and `LinkedAt.callBig` behavioural
refinement — with unconditional `¬ GoesWrong`. -/
theorem cellsAStr_direct_of_refines {V : Type w} [Ix.Kernel.SetTheory V]
    {kern k' : Src.KernelFront.Kernel} {a : CellsArtifact} {ann : Src.Relevance.Ann}
    {n : Nat} {target : Ixon.Address} {sc : SrcShape.Cert}
    {ltKeys : List (CId × Ixon.Address)}
    (hgR : groundCheckAStrResR kern a.src ann n target
      (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors (Compile.cellsTys a 0) = .ok ())
    (hgT : groundCheckAStrResT k' a.src ann n target ltKeys = .ok ())
    (hc : SrcShape.certOkT a.src sc = true)
    (hd : Compile.cellsDataRootOk a sc 0 n = true)
    (hw : strResShapeB a.src sc n = true)
    {L : X86.LinkedAt} {r : X86.Linked.Root} (hrTy : r.ty = a.tys 0)
    {Cov : Nat × List Nat → Prop}
    (href : ∀ ns, ns.length = n → Cov (0, ns) →
      Sem.Behaviour.Refines Eq
        (Lang.behaviour
          (⟨(⟨a.src, a.checked⟩ : CheckedProgram), treeViewOf a.anf.ctors (fun _ => r.ty)⟩ :
            Sem.Viewed CheckedProgram) (0, ns))
        (Sem.behaviour (L.callBig r ns))) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root str ofBA : CId) (baTy : Term),
      a.src.roots.head? = some (target, root) ∧
      strResIds? a.src root = some (str, ofBA, baTy) ∧
      extSchemaOf? a.src baTy = some sch ∧
      keyOf kern.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → Cov (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          StrObsRead (V := V) kern.acc.env
            (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
            a.src sch κ root str ofBA ns w ∧
          ∃ k' sv, IxCC.Src.run a.src k' root (ns.map .lit) = .ok sv ∧
            treeViewOf a.anf.ctors (fun _ => a.tys 0) 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram a.src a.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            StrResRead (V := V) kern.acc.env a.src sch κ root str ofBA ns sv) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) ∧
        (∀ fuel, IxCC.Src.run a.src fuel root (ns.map .lit) ≠ .trap) := by
  obtain ⟨hgA, hO⟩ := groundCheckAStrResR_ok hgR
  obtain ⟨sch, κ, lpsOf, Sl, Inst, aux, root, str, ofBA, baTy, hroot, hids, hsch, hkey, hG⟩ :=
    groundCheckAStrRes_sound hgA
  obtain ⟨-, rootT, hrootT, hNT⟩ := groundCheckAStrResT_noTrap hgT V
  have hrtEq : rootT = root :=
    (Prod.mk.inj (Option.some.inj (hrootT.symm.trans hroot))).2
  rw [hrtEq] at hNT
  have hr0 : a.src.roots[0]? = some (target, root) := by
    rw [← List.head?_eq_getElem?]; exact hroot
  refine ⟨sch, κ, root, str, ofBA, baTy, hroot, hids, hsch, hkey, fun ns hns hi => ?_⟩
  have hnst := cells_neverStuck_of_dataRootT hc ns (hns.symm ▸ hd)
  have hsafe := cells_neverWrong_of_neverStuck_noTrap hroot hnst (hNT ns hns)
  have href' := href ns hns hi
  rw [hrTy] at href'
  obtain ⟨hback, hnw⟩ := cells_callBig_backward_of href' (L.callBig_mono r ns) hsafe
  refine ⟨fun k w hw' => ?_, hnw, hNT ns hns⟩
  obtain ⟨k', v, hv, hview⟩ := hback k w hw'
  change Lam.Erase.Proof.srcRun ⟨a.src, a.checked⟩ (0, ns) k' = .ok v at hv
  unfold Lam.Erase.Proof.srcRun at hv
  rw [hr0] at hv
  dsimp only at hv
  cases hsv : IxCC.Src.run a.src k' root (ns.map .lit) with
  | ok sv =>
    rw [hsv] at hv
    cases hv
    subst hns
    have hS := strResRead_of_reads (V := V) hc hw hroot hids hsch hsv (hG.reads hsv)
    exact ⟨strObsRead_of_parts (tys := fun _ => a.tys 0) hO hroot hids hsch hview hS,
      k', sv, hsv, hview, hS⟩
  | stuck => rw [hsv] at hv; cases hv
  | trap => rw [hsv] at hv; cases hv
  | timeout => rw [hsv] at hv; cases hv
  | resource _ => rw [hsv] at hv; cases hv

end CellsExtDirect

/-! ## Section 3: Headline End-to-End Direct Object Theorems (`runCells` and `runOptCells`) -/

/-- **Counted-cells direct data-result object soundness (unoptimized `runCells`, scalar/no-trap)**:
for arbitrary-size `Nat` inputs `ns` (no `< 2^63` cap), every value `L.callBig r ns` returns is
`some o`, `kreadExt` reads a kernel term `eo` off `o` denoting the kernel application of root 0 to
`ns.map litE` in every kernel model, and `L.callBig r ns` goes wrong at no clock. -/
theorem checkGroundReplayCellsExt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact}
    (hrun : runCells cfg P c E nUser diags ll = .ok a)
    {n : Nat} {sc : SrcShape.Cert}
    (hs : Compile.checkShapeCellsExt a E nUser n = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {sig : List FoTyExtP × FoTyExtP}
    (hg : Compile.checkGroundReplayCellsExt inp cfg (.unopt c) a E n target limits ll = .ok sig)
    (hw : dataResShapeB a.src sc sig.2 n = true)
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
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hc, hd, ⟨r0', hhead', hpar', hle5'⟩, hbool, harity, hshape, hroots, hnot0⟩ :=
    Compile.checkShapeCellsExt_checks hs
  have hr0Eq : r0' = r0 := Option.some.inj (hhead'.symm.trans hhead)
  subst hr0Eq
  obtain ⟨hgR, hgn⟩ := Compile.checkGroundReplayCellsExt_ok hg
  obtain ⟨M⟩ := acceptedEnv_model V inp.kernel.acc
  have heqLib := cellsFront_natLibEqns_of_shape (runCells_parts hrun).frontOk M
    (CellsExtDirect.cellsEntriesRootsOk_spec hroots) hgn hc hbool harity
    (CellsExtDirect.cellsEntriesShapeOk_spec hshape)
  have hnotLib0 := CellsExtDirect.cellsNotLib0_spec hnot0
  obtain ⟨_, _, _, -, hr0Ty, -, -, -, -⟩ :=
    cellsArtifact_root0_facts (runCells_parts hrun).frontOk (runCells_roots_eq hrun) hhead hnotLib0
  exact CellsExtDirect.cellsExt_direct_of_refines (V := V) hgR hc hd hw (hrTy.trans hr0Ty)
    (fun ns hns hcov =>
      cells_linkedAt_callBig_refines_checked hrun (cellsReplayEntriesCover_of_natLibEqns heqLib)
        hhead hnotLib0 (hpar' ▸ hle5') hobj hinitSym hrSym hD hsite (hns.trans hpar'.symm) hcov)

/-- **Counted-cells direct data-result object soundness (optimized + GC `runOptCells`,
scalar/no-trap)**: the conclusion of `checkGroundReplayCellsExt_direct` through
`OptReplay.optStage` + `Lir.Gc.compactExports`. -/
theorem checkGroundReplayCellsExt_opt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact}
    (hrun : runOptCells cfg P c E nUser diags ll = .ok a)
    {n : Nat} {sc : SrcShape.Cert}
    (hs : Compile.checkShapeCellsExt a E nUser n = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {sig : List FoTyExtP × FoTyExtP}
    (hg : Compile.checkGroundReplayCellsExt inp cfg (.opt c) a E n target limits ll = .ok sig)
    (hw : dataResShapeB a.src sc sig.2 n = true)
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
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c.cells (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ sig.2 o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hc, hd, ⟨r0', hhead', hpar', hle5'⟩, hbool, harity, hshape, hroots, hnot0⟩ :=
    Compile.checkShapeCellsExt_checks hs
  have hr0Eq : r0' = r0 := Option.some.inj (hhead'.symm.trans hhead)
  subst hr0Eq
  obtain ⟨hgR, hgn⟩ := Compile.checkGroundReplayCellsExt_ok hg
  obtain ⟨M⟩ := acceptedEnv_model V inp.kernel.acc
  have heqLib := cellsFront_natLibEqns_of_shape (runOptCells_parts hrun).frontOk M
    (CellsExtDirect.cellsEntriesRootsOk_spec hroots) hgn hc hbool harity
    (CellsExtDirect.cellsEntriesShapeOk_spec hshape)
  have hnotLib0 := CellsExtDirect.cellsNotLib0_spec hnot0
  obtain ⟨_, _, _, -, hr0Ty, -, -, -, -⟩ :=
    cellsArtifact_root0_facts (runOptCells_parts hrun).frontOk (runOptCells_roots_eq hrun)
      hhead hnotLib0
  exact CellsExtDirect.cellsExt_direct_of_refines (V := V) hgR hc hd hw (hrTy.trans hr0Ty)
    (fun ns hns hcov =>
      cells_opt_linkedAt_callBig_refines_checked hrun
        (cellsReplayEntriesCover_of_natLibEqns heqLib)
        hhead hnotLib0 (hpar' ▸ hle5') hobj hinitSym hrSym hD hsite (hns.trans hpar'.symm) hcov)

/-- **Counted-cells direct data-result object soundness (unoptimized `runCells`, array route,
unconditionally trap-free)**: covers `Array`, `ByteArray`, `Prod`, `List`, and limb-based `NatLib`
entries on arbitrary-size `Nat` inputs with unconditional `¬ (L.callBig r ns k).GoesWrong`. -/
theorem checkGroundReplayCellsAExt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact}
    (hrun : runCells cfg P c E nUser diags ll = .ok a)
    {n : Nat} {sc : SrcShape.Cert}
    (hs : Compile.checkShapeCellsAExt a E nUser n = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {res : FoTyExtP}
    (hg : Compile.checkGroundReplayCellsAExt inp cfg (.unopt c) a E n target limits ll = .ok res)
    (hw : dataResShapeB a.src sc res n = true)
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
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ res o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hc, hd, ⟨r0', hhead', hpar', hle5'⟩, hbool, harity, hshape, hroots, hnot0⟩ :=
    Compile.checkShapeCellsAExt_checks hs
  have hr0Eq : r0' = r0 := Option.some.inj (hhead'.symm.trans hhead)
  subst hr0Eq
  obtain ⟨k', hgR, ⟨res', hgT⟩, hgn, hgnT⟩ := Compile.checkGroundReplayCellsAExt_ok hg
  obtain ⟨M⟩ := acceptedEnv_model V inp.kernel.acc
  have hnoTrapLib : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run a.src fuel ent.entry (ns.map Value.lit) ≠ .trap :=
    fun ent hmem _ ns hns =>
      groundNatEntriesT_noTrap hgnT V ent.op ent.entry ent.thm (List.mem_map.mpr ⟨ent, hmem, rfl⟩) ns hns
  have heqLib := cellsFront_natLibEqns_of_shapeT (runCells_parts hrun).frontOk M
    (CellsExtDirect.cellsEntriesRootsOk_spec hroots) hgn hc hbool harity
    (CellsExtDirect.cellsEntriesShapeOk_spec hshape) hnoTrapLib
  have hnotLib0 := CellsExtDirect.cellsNotLib0_spec hnot0
  obtain ⟨_, _, _, -, hr0Ty, -, -, -, -⟩ :=
    cellsArtifact_root0_facts (runCells_parts hrun).frontOk (runCells_roots_eq hrun) hhead hnotLib0
  exact CellsExtDirect.cellsAExt_direct_of_refines (V := V) hgR hgT hc hd hw (hrTy.trans hr0Ty)
    (fun ns hns hcov =>
      cells_linkedAt_callBig_refines_checked hrun (cellsReplayEntriesCover_of_natLibEqns heqLib)
        hhead hnotLib0 (hpar' ▸ hle5') hobj hinitSym hrSym hD hsite (hns.trans hpar'.symm) hcov)

/-- **Counted-cells direct data-result object soundness (optimized + GC `runOptCells`, array
route, unconditionally trap-free)**. -/
theorem checkGroundReplayCellsAExt_opt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact}
    (hrun : runOptCells cfg P c E nUser diags ll = .ok a)
    {n : Nat} {sc : SrcShape.Cert}
    (hs : Compile.checkShapeCellsAExt a E nUser n = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits} {res : FoTyExtP}
    (hg : Compile.checkGroundReplayCellsAExt inp cfg (.opt c) a E n target limits ll = .ok res)
    (hw : dataResShapeB a.src sc res n = true)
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
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c.cells (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          ∃ o eo, w = some o ∧
            kreadExt (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
              a.src sch κ res o = some eo ∧
            ∀ (M : Model V inp.kernel.acc.env) (φ : LevelParam → Nat) (ρ : BVarIdx → V), ∃ X,
              Denotes M.cval inp.kernel.acc.env φ ρ
                (Expr.mkAppN (.const (κ root) []) (ns.map fun m => (litE m : KExpr))) X ∧
              Denotes M.cval inp.kernel.acc.env φ ρ eo X) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) := by
  obtain ⟨hc, hd, ⟨r0', hhead', hpar', hle5'⟩, hbool, harity, hshape, hroots, hnot0⟩ :=
    Compile.checkShapeCellsAExt_checks hs
  have hr0Eq : r0' = r0 := Option.some.inj (hhead'.symm.trans hhead)
  subst hr0Eq
  obtain ⟨k', hgR, ⟨res', hgT⟩, hgn, hgnT⟩ := Compile.checkGroundReplayCellsAExt_ok hg
  obtain ⟨M⟩ := acceptedEnv_model V inp.kernel.acc
  have hnoTrapLib : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run a.src fuel ent.entry (ns.map Value.lit) ≠ .trap :=
    fun ent hmem _ ns hns =>
      groundNatEntriesT_noTrap hgnT V ent.op ent.entry ent.thm (List.mem_map.mpr ⟨ent, hmem, rfl⟩) ns hns
  have heqLib := cellsFront_natLibEqns_of_shapeT (runOptCells_parts hrun).frontOk M
    (CellsExtDirect.cellsEntriesRootsOk_spec hroots) hgn hc hbool harity
    (CellsExtDirect.cellsEntriesShapeOk_spec hshape) hnoTrapLib
  have hnotLib0 := CellsExtDirect.cellsNotLib0_spec hnot0
  obtain ⟨_, _, _, -, hr0Ty, -, -, -, -⟩ :=
    cellsArtifact_root0_facts (runOptCells_parts hrun).frontOk (runOptCells_roots_eq hrun)
      hhead hnotLib0
  exact CellsExtDirect.cellsAExt_direct_of_refines (V := V) hgR hgT hc hd hw (hrTy.trans hr0Ty)
    (fun ns hns hcov =>
      cells_opt_linkedAt_callBig_refines_checked hrun
        (cellsReplayEntriesCover_of_natLibEqns heqLib)
        hhead hnotLib0 (hpar' ▸ hle5') hobj hinitSym hrSym hD hsite (hns.trans hpar'.symm) hcov)

/-- **Counted-cells direct `String`-result object soundness (unoptimized `runCells`,
unconditionally trap-free)**: on arbitrary-size `Nat` inputs `ns`, every value returned by
`L.callBig r ns` reads back at `ByteArray` via `kreadExt` (`StrObsRead`, `StrCallIs`, and
`StrResRead`), and `L.callBig r ns` goes wrong at no clock. -/
theorem checkGroundReplayCellsAStr_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact}
    (hrun : runCells cfg P c E nUser diags ll = .ok a)
    {n : Nat} {sc : SrcShape.Cert}
    (hs : Compile.checkShapeCellsAExt a E nUser n = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits}
    (hg : Compile.checkGroundReplayCellsAStr inp cfg (.unopt c) a E n target limits ll = .ok ())
    (hw : strResShapeB a.src sc n = true)
    {r0 : Recheck.Root} (hhead : a.roots.head? = some r0)
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hrTy : r.ty = r0.ty)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root str ofBA : CId) (baTy : Term),
      a.src.roots.head? = some (target, root) ∧
      strResIds? a.src root = some (str, ofBA, baTy) ∧
      extSchemaOf? a.src baTy = some sch ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          StrObsRead (V := V) inp.kernel.acc.env
            (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
            a.src sch κ root str ofBA ns w ∧
          ∃ k' sv, IxCC.Src.run a.src k' root (ns.map .lit) = .ok sv ∧
            treeViewOf a.anf.ctors (fun _ => a.tys 0) 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram a.src a.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            StrResRead (V := V) inp.kernel.acc.env a.src sch κ root str ofBA ns sv) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) ∧
        (∀ fuel, IxCC.Src.run a.src fuel root (ns.map .lit) ≠ .trap) := by
  obtain ⟨hc, hd, ⟨r0', hhead', hpar', hle5'⟩, hbool, harity, hshape, hroots, hnot0⟩ :=
    Compile.checkShapeCellsAExt_checks hs
  have hr0Eq : r0' = r0 := Option.some.inj (hhead'.symm.trans hhead)
  subst hr0Eq
  obtain ⟨k', hgR, hgT, hgn, hgnT⟩ := Compile.checkGroundReplayCellsAStr_ok hg
  obtain ⟨M⟩ := acceptedEnv_model V inp.kernel.acc
  have hnoTrapLib : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run a.src fuel ent.entry (ns.map Value.lit) ≠ .trap :=
    fun ent hmem _ ns hns =>
      groundNatEntriesT_noTrap hgnT V ent.op ent.entry ent.thm (List.mem_map.mpr ⟨ent, hmem, rfl⟩) ns hns
  have heqLib := cellsFront_natLibEqns_of_shapeT (runCells_parts hrun).frontOk M
    (CellsExtDirect.cellsEntriesRootsOk_spec hroots) hgn hc hbool harity
    (CellsExtDirect.cellsEntriesShapeOk_spec hshape) hnoTrapLib
  have hnotLib0 := CellsExtDirect.cellsNotLib0_spec hnot0
  obtain ⟨_, _, _, -, hr0Ty, -, -, -, -⟩ :=
    cellsArtifact_root0_facts (runCells_parts hrun).frontOk (runCells_roots_eq hrun) hhead hnotLib0
  exact CellsExtDirect.cellsAStr_direct_of_refines (V := V) hgR hgT hc hd hw (hrTy.trans hr0Ty)
    (fun ns hns hcov =>
      cells_linkedAt_callBig_refines_checked hrun (cellsReplayEntriesCover_of_natLibEqns heqLib)
        hhead hnotLib0 (hpar' ▸ hle5') hobj hinitSym hrSym hD hsite (hns.trans hpar'.symm) hcov)

/-- **Counted-cells direct `String`-result object soundness (optimized + GC `runOptCells`,
unconditionally trap-free)**. -/
theorem checkGroundReplayCellsAStr_opt_direct {V : Type w} [Ix.Kernel.SetTheory V]
    {cfg : Recheck.Config} {P : Src.Program} {c : CellsOptCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {ll : Rt.Rc.Array.ListLayout}
    {a : CellsArtifact}
    (hrun : runOptCells cfg P c E nUser diags ll = .ok a)
    {n : Nat} {sc : SrcShape.Cert}
    (hs : Compile.checkShapeCellsAExt a E nUser n = .ok sc)
    {inp : Recheck.Input} {target : Ixon.Address}
    {limits : Ix.Kernel.Admission.Limits}
    (hg : Compile.checkGroundReplayCellsAStr inp cfg (.opt c) a E n target limits ll = .ok ())
    (hw : strResShapeB a.src sc n = true)
    {r0 : Recheck.Root} (hhead : a.roots.head? = some r0)
    {L : X86.LinkedAt} {r : X86.Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r.symbol = Cfg.Rc.NatCells.placedSymbol r0.symbol)
    (hrTy : r.ty = r0.ty)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size) :
    ∃ (sch : ExtSchemaP) (κ : CId → KKey) (root str ofBA : CId) (baTy : Term),
      a.src.roots.head? = some (target, root) ∧
      strResIds? a.src root = some (str, ofBA, baTy) ∧
      extSchemaOf? a.src baTy = some sch ∧
      keyOf inp.kernel.acc target = some (κ root) ∧
      ∀ (ns : List Nat), ns.length = n → a.front.Covered c.cells (0, ns) →
        (∀ k w, L.callBig r ns k = .ok w →
          StrObsRead (V := V) inp.kernel.acc.env
            (Lam.Erase.Input.ofProgram a.src a.checked) a.anf.ctors
            a.src sch κ root str ofBA ns w ∧
          ∃ k' sv, IxCC.Src.run a.src k' root (ns.map .lit) = .ok sv ∧
            treeViewOf a.anf.ctors (fun _ => a.tys 0) 0 ((Lam.Erase.eraseVal
              (Lam.Erase.Input.ofProgram a.src a.checked) sv).bind
                Lam.Erase.Proof.obsV) = some w ∧
            StrResRead (V := V) inp.kernel.acc.env a.src sch κ root str ofBA ns sv) ∧
        (∀ k, ¬ (L.callBig r ns k).GoesWrong) ∧
        (∀ fuel, IxCC.Src.run a.src fuel root (ns.map .lit) ≠ .trap) := by
  obtain ⟨hc, hd, ⟨r0', hhead', hpar', hle5'⟩, hbool, harity, hshape, hroots, hnot0⟩ :=
    Compile.checkShapeCellsAExt_checks hs
  have hr0Eq : r0' = r0 := Option.some.inj (hhead'.symm.trans hhead)
  subst hr0Eq
  obtain ⟨k', hgR, hgT, hgn, hgnT⟩ := Compile.checkGroundReplayCellsAStr_ok hg
  obtain ⟨M⟩ := acceptedEnv_model V inp.kernel.acc
  have hnoTrapLib : ∀ ent ∈ E, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run a.src fuel ent.entry (ns.map Value.lit) ≠ .trap :=
    fun ent hmem _ ns hns =>
      groundNatEntriesT_noTrap hgnT V ent.op ent.entry ent.thm (List.mem_map.mpr ⟨ent, hmem, rfl⟩) ns hns
  have heqLib := cellsFront_natLibEqns_of_shapeT (runOptCells_parts hrun).frontOk M
    (CellsExtDirect.cellsEntriesRootsOk_spec hroots) hgn hc hbool harity
    (CellsExtDirect.cellsEntriesShapeOk_spec hshape) hnoTrapLib
  have hnotLib0 := CellsExtDirect.cellsNotLib0_spec hnot0
  obtain ⟨_, _, _, -, hr0Ty, -, -, -, -⟩ :=
    cellsArtifact_root0_facts (runOptCells_parts hrun).frontOk (runOptCells_roots_eq hrun)
      hhead hnotLib0
  exact CellsExtDirect.cellsAStr_direct_of_refines (V := V) hgR hgT hc hd hw (hrTy.trans hr0Ty)
    (fun ns hns hcov =>
      cells_opt_linkedAt_callBig_refines_checked hrun
        (cellsReplayEntriesCover_of_natLibEqns heqLib)
        hhead hnotLib0 (hpar' ▸ hle5') hobj hinitSym hrSym hD hsite (hns.trans hpar'.symm) hcov)

/-! ## Section 4: Axiom Pins -/

/-- info: 'IxCC.Correct.checkGroundReplayCellsExt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsExt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsExt_opt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsExt_opt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsAExt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsAExt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsAExt_opt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsAExt_opt_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsAStr_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsAStr_direct

/-- info: 'IxCC.Correct.checkGroundReplayCellsAStr_opt_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms IxCC.Correct.checkGroundReplayCellsAStr_opt_direct

end IxCC.Correct
