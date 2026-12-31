import IxCC.Exe.Cert.CellsGrounded
import IxCC.CompileClaim.Proof
import IxCC.Recheck.Proof.DefAssertsNoRc
import IxCCCorrect.CellsShipped
import IxCCCorrect.GroundShapeT
import IxCCCorrect.TrapFreeB

/-!
# End-to-End Soundness of `verifyCellsExeBytesGrounded` (`IxCCCorrect.CellsGroundedSound`)

Composes the self-contained Mode `0x03` `.ix.cert` counted-cells verifier
(`IxCC.Exe.Cert.verifyCellsExeBytesGrounded`) with `IxCCCorrect.CellsShipped`,
`IxCCCorrect.CellsEndToEnd`, `IxCCCorrect.GroundCheck`, `IxCCCorrect.GroundShape`, and
`IxCCCorrect.AdmitsKernel`:

1. **Ingress & `NatLib.prepare` kernel preservation**:
   * `natLib_reread_acc`, `natLib_prepare_acc`: `Recheck.NatLib.prepare` preserves the kernel
     acceptance `inp.kernel.acc` verbatim.
2. **Root-0 grounding, coverage, canonicality, and safety bridges**:
   * Discharges `claim.abi.arity = vg.input.arity`, `a.front.Covered`, `ReturnsCanon`, `GroundOk`,
     and `¬ SrcCellsGoesWrong` directly from the verifier's `groundCheck` + `SrcShape.certOk`
     (scalar, zero `noTrap` hypothesis) or `SrcShape.certOkT` (array-aware `NatLib` / roots, with
     per-root `noTrap`) + `shapeRootB` + `exeInput` checks.
3. **Core + trailer soundness (`cellsGrounded_core_sound`, `cellsGrounded_core_sound_shapeT`)**:
   * Directly from `verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg` and
     `vg.claim.roleTable = some roleTable` (plus `vg.isScalarShape = true` for the scalar path, or
     root-level `noTrap` for `certOkT`), delivers:
     `Admits ∧ CellsTrailedFacts ∧ LayoutIs ∧ CellsCoreSafety ∧ CellsFileTier1` on the core.
4. **Parametric shipped-file upgrades (`cellsGrounded_shipped_sound_of_trailer_kept`,
   `cellsGrounded_shipped_sound_shapeT_of_trailer_kept`)**:
   * Lifts any cells-shell trailer trace simulation and `OutsideSegments` preservation proof
     directly to `Admits ∧ LayoutIs exe ∧ CellsTrailedFacts ∧ CellsCoreSafety exe ∧
     CellsFileTier1 exe ∧ Tier2 claim exe` on the shipped `.ix.cert` file `exe`.
5. **Unconditional Mode `0x03` shipped-ELF capstones (`cellsGrounded_shipped_sound`,
   `cellsGrounded_shipped_sound_shapeT`)**:
   * Discharges trailer trace transfer and `OutsideSegments` preservation unconditionally via
     `IxCC.Exe.Cells.Kept`, delivering `Admits ∧ LayoutIs claim exe ∧ CellsTrailedFacts ∧
     CellsCoreSafety claim exe ∧ CellsFileTier1 ... exe ∧ Tier2 claim exe` directly from
     `verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg` and
     `vg.claim.roleTable = some roleTable` (with zero `hnoTrap`/`hTrace`/`hKept` on the scalar
     path, and only per-root `hnoTrap` on the array-aware `certOkT` path). -/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetModel
open IxCC.Grounding
open IxCC.Sem (Obs Result Lang Sim Behaviour)
open IxCC.Lam.Erase.Proof (CheckedProgram)
open IxCC.Recheck.RcReplay (CellsCert CellsOptCert CellsFront CellsArtifact
  PlainExeOutcomeBig resultObsBig SrcCellsEval SrcCellsGoesWrong treeViewOf
  runCells runOptCells runCells_roots_eq runOptCells_roots_eq
  cellsArtifact_exeInput_parts)
open IxCC.Exe.Cert (VerifiedCellsExeGrounded CellsGroundedWitness
  VerifiedCellsExeGroundedV4 CellsGroundedWitnessV4
  CellsGroundedPayload CellsGroundedPayloadV4
  CellsGroundedCert cellsGroundedPolicy checkCellsGroundedAsserts
  resolveCellsEnvBytes requiredIsaOf
  verifyCellsExeBytesGrounded verifyCellsExeBytesGrounded_parts
  verifyCellsExeBytesGroundedWithExterns verifyCellsExeBytesGroundedWithExterns_refines
  verifyCellsExeBytesGroundedV4 verifyCellsExeBytesGroundedV4_parts
  verifyCellsExeBytesGroundedV4WithExterns verifyCellsExeBytesGroundedV4WithExterns_refines
  cellsBoolEnumOkB cellsEntriesDeclaredArityB cellsEntriesShapeOkB
  cellsEntriesRootsOkB cellsExtraUserRootsOkB cellsNotLib0B)
open IxCC.X86
open IxCC.X86.Exe
open IxCC.X86.Exe.Process
open IxCC.X86.Exe.Plain
open IxCC.X86.Exe.Cert

universe u

/-! ## Section 1: Pure Helper Lemmas (`NatLib.prepare`, Boolean Gates, and Root-0 Bridge) -/

private theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- `Recheck.NatLib.reread` preserves the admitted kernel state `inp.kernel.acc`. -/
theorem natLib_reread_acc {inp inp' : Recheck.Input}
    {cands : Array (Ixon.Address × Ixon.Address)}
    (h : Recheck.NatLib.reread inp cands = .ok inp') :
    inp'.kernel.acc = inp.kernel.acc := by
  unfold Recheck.NatLib.reread at h
  obtain ⟨records, -, h⟩ := except_bind_ok h
  obtain ⟨p, -, h⟩ := except_bind_ok h
  obtain ⟨rd, -, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  rfl

/-- `Recheck.NatLib.prepare` preserves the admitted kernel state `inp.kernel.acc`. -/
theorem natLib_prepare_acc {inp : Recheck.Input} {lib : Recheck.NatLib.Prepared}
    (h : Recheck.NatLib.prepare inp = .ok lib) :
    lib.input.kernel.acc = inp.kernel.acc := by
  unfold Recheck.NatLib.prepare at h
  obtain ⟨inp', hr, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  dsimp only
  exact natLib_reread_acc hr

theorem cellsEntriesShapeOk_spec {src : Src.Program} {sc : SrcShape.Cert}
    {E : List Recheck.NatLib.Entry} (h : cellsEntriesShapeOkB src sc E = true) :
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
    {E : List Recheck.NatLib.Entry} (h : cellsEntriesRootsOkB src nUser E = true) :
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
    (h : cellsNotLib0B F slow = true) :
    ∀ root, F.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, slow.entry op ≠ some root := by
  intro root h0 op hop
  unfold cellsNotLib0B at h
  rw [h0] at h
  exact bne_iff_ne.mp (List.all_eq_true.mp h op hop)

private theorem cellsArtifact_exeInput_rootParamsAllNat {a : CellsArtifact}
    {layout : X86.Exe.Layout} {input : X86.Exe.Input} {r : Recheck.Root}
    (h : a.exeInput layout = .ok input) (hhead : a.roots.head? = some r) :
    CompileClaim.rootParamsAllNat a.src r = true := by
  unfold CellsArtifact.exeInput Recheck.NatCells.exeInput CellsArtifact.toProduced at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  simp only [hhead] at h
  cases hpar : (r.params ≤ Recheck.maxParams && CompileClaim.rootParamsAllNat a.src r) with
  | false => simp [hpar] at h
  | true =>
    simp only [Bool.and_eq_true] at hpar
    exact hpar.2

private theorem arityOf_eq_rootParams {src : Src.Program} {r : Recheck.Root}
    (hnat : CompileClaim.rootParamsAllNat src r = true) :
    arityOf src r.const = r.params := by
  unfold CompileClaim.rootParamsAllNat at hnat
  unfold arityOf
  cases hd : src.decl? r.const with
  | none => rw [hd] at hnat; cases hnat
  | some d =>
    rw [hd] at hnat
    simp only [Bool.and_eq_true, beq_iff_eq] at hnat
    exact hnat.1.2

private theorem arityOf_eq_of_declaredParams {src : Src.Program} {c : Src.CId} {n : Nat}
    (h : Recheck.declaredParams src c = some n) :
    arityOf src c = n := by
  unfold Recheck.declaredParams at h
  unfold arityOf
  cases hd : src.decl? c with
  | none => rw [hd] at h; cases h
  | some d =>
    rw [hd] at h
    exact Option.some.inj h

private theorem cells_neverWrong_of_groundShape {acc : Src.KernelFront.Accepted}
    {src : Src.Program} {checked : Src.Relevance.Checked} {anf : Anf.Program}
    {cfg : Cfg.Program} {rootCId : Src.CId} {target : Ixon.Address} {abi : Abi}
    {ty : Option (Rt.Sig × Rt.FoTy)} {sc : SrcShape.Cert} {res : FoTy}
    (htyEq : ty = Recheck.rootTy src cfg rootCId)
    (hok : GroundOk acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf anf.ctors (fun _ => ty) 0) target abi)
    (hc : SrcShape.certOk src sc = true)
    (hroot : src.roots.head? = some (target, rootCId))
    (hres : resTy src rootCId = some res)
    {ns : List Nat} (hs : shapeRootB src sc rootCId ns.length res = true) :
    ¬ SrcCellsGoesWrong src checked anf.ctors ty ns := by
  have hroot0 : src.roots[0]? = some (target, rootCId) := by
    rw [← List.head?_eq_getElem?]
    exact hroot
  have hsig := SrcShape.sigOk_of_cert hc
  have hnw : NeverWrong
      (⟨⟨src, checked⟩, treeViewOf anf.ctors (fun _ => ty)⟩ : Source) (0, ns) := by
    cases res with
    | nat =>
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      have htyNat : ty = some ({}, Rt.FoTy.nat) := by
        rw [htyEq, Recheck.rootTy, hs.2]
      refine SrcShape.neverWrong_of_shape_view (sig := sc.sig)
        (view := treeViewOf anf.ctors (fun _ => ty)) hsig hroot0 ns hs.1 ?_
      intro v hv
      obtain ⟨n, rfl⟩ := hv.nat_inv
      have ho : Lang.obs (S := CheckedProgram)
          ((Lam.Erase.Input.ofProgram src checked, Src.Value.lit n) : Lang.Val CheckedProgram) =
          some (.nat n) := obsOf_lit _ n
      rw [ho]
      simp [treeViewOf, htyNat, IxCC.Rt.Rc.Procs.Readback.treeView]
    | enum D =>
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hinst, hB⟩ := hs
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
      obtain ⟨κ, lpsOf, ann, Sl, Inst, root', res', hroot', hres', -, -, -, hRes⟩ := hok
      have hrr : root' = rootCId :=
        (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
      rw [hrr, hres] at hres'
      have hD : FoTy.enum D = res' := Option.some.inj hres'
      subst hD
      obtain ⟨addrs, -, -, hall⟩ := hRes
      refine SrcShape.neverWrong_of_shape_view (sig := sc.sig)
        (view := treeViewOf anf.ctors (fun _ => ty)) hsig hroot0 ns hinst ?_
      intro v hv
      obtain ⟨c', ls, cs', rfl, hI, hcm⟩ := hv.enum_inv
      have hcsEq : cs' = cs := Option.some.inj (hI.symm.trans hcs)
      subst hcsEq
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
      obtain ⟨s, lv, cty, hd, -, -⟩ := hsig.enums D cs' hI i c' hi
      obtain ⟨hl, t, hvt, -, -⟩ := hall c' s lv i cty hd
      show treeViewOf anf.ctors (fun _ => ty) 0
        (obsOf (Lam.Erase.Input.ofProgram src checked) (.con c' ls [] [])) ≠ none
      rw [obsOf_con hl, hvt]
      exact Option.some_ne_none _
  intro ⟨k, hk⟩
  exact hnw k hk

private theorem cells_neverWrong_of_groundShapeTS {acc : Src.KernelFront.Accepted}
    {src : Src.Program} {checked : Src.Relevance.Checked} {anf : Anf.Program}
    {cfg : Cfg.Program} {rootCId : Src.CId} {target : Ixon.Address} {abi : Abi}
    {ty : Option (Rt.Sig × Rt.FoTy)} {sc : SrcShape.Cert} {res : FoTy}
    (htyEq : ty = Recheck.rootTy src cfg rootCId)
    (hok : GroundOkS.{u} acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf anf.ctors (fun _ => ty) 0) target abi)
    (hc : SrcShape.certOkT src sc = true)
    (hroot : src.roots.head? = some (target, rootCId))
    (hres : resTy src rootCId = some res)
    {ns : List Nat} (hs : shapeRootB src sc rootCId ns.length res = true)
    (hnoTrap : ∀ fuel, IxCC.Src.run src fuel rootCId (ns.map Src.Value.lit) ≠ .trap) :
    ¬ SrcCellsGoesWrong src checked anf.ctors ty ns := by
  have hroot0 : src.roots[0]? = some (target, rootCId) := by
    rw [← List.head?_eq_getElem?]
    exact hroot
  have hsig := SrcShape.sigOkT_of_certT hc
  have hns : Progress.NeverStuck
      (⟨⟨src, checked⟩, treeViewOf anf.ctors (fun _ => ty)⟩ : Progress.Source) (0, ns) := by
    cases res with
    | nat =>
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      have htyNat : ty = some ({}, Rt.FoTy.nat) := by
        rw [htyEq, Recheck.rootTy, hs.2]
      refine SrcShape.neverStuck_of_shape_viewT (sig := sc.sig)
        (view := treeViewOf anf.ctors (fun _ => ty)) hsig hroot0 ns hs.1 ?_
      intro v hv
      obtain ⟨n, rfl⟩ := hv.nat_inv
      have ho : Lang.obs (S := CheckedProgram)
          ((Lam.Erase.Input.ofProgram src checked, Src.Value.lit n) : Lang.Val CheckedProgram) =
          some (.nat n) := obsOf_lit _ n
      rw [ho]
      simp [treeViewOf, htyNat, IxCC.Rt.Rc.Procs.Readback.treeView]
    | enum D =>
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hinst, hB⟩ := hs
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
      obtain ⟨κ, root', res', hroot', hres', -, -, -, hRes⟩ := hok
      have hrr : root' = rootCId :=
        (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
      rw [hrr, hres] at hres'
      have hD : FoTy.enum D = res' := Option.some.inj hres'
      subst hD
      obtain ⟨addrs, -, -, hall⟩ := hRes
      refine SrcShape.neverStuck_of_shape_viewT (sig := sc.sig)
        (view := treeViewOf anf.ctors (fun _ => ty)) hsig hroot0 ns hinst ?_
      intro v hv
      obtain ⟨c', ls, cs', rfl, hI, hcm⟩ := hv.enum_inv
      have hcsEq : cs' = cs := Option.some.inj (hI.symm.trans hcs)
      subst hcsEq
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
      obtain ⟨s, lv, cty, hd, -, -⟩ := hsig.enums D cs' hI i c' hi
      obtain ⟨hl, t, hvt, -, -⟩ := hall c' s lv i cty hd
      show treeViewOf anf.ctors (fun _ => ty) 0
        (obsOf (Lam.Erase.Input.ofProgram src checked) (.con c' ls [] [])) ≠ none
      rw [obsOf_con hl, hvt]
      exact Option.some_ne_none _
  intro ⟨k, hk⟩
  have hstuck := hns k
  have hrun : Lang.run
      (⟨⟨src, checked⟩, treeViewOf anf.ctors (fun _ => ty)⟩ : Progress.Source) (0, ns) k =
      ((IxCC.Src.run src k rootCId (ns.map Src.Value.lit)).map
        fun v => (Lam.Erase.Input.ofProgram src checked, v)).bind
          (fun v => Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0
            (Lang.obs (S := CheckedProgram) v)) := by
    change (IxCC.Lam.Erase.Proof.srcRun ⟨src, checked⟩ (0, ns) k).bind _ = _
    unfold IxCC.Lam.Erase.Proof.srcRun
    rw [hroot0]
    rfl
  rw [hrun] at hk hstuck
  cases hsrc : IxCC.Src.run src k rootCId (ns.map Src.Value.lit) with
  | ok v =>
    rw [hsrc] at hk hstuck
    simp only [Result.map, Result.bind, Sem.viewResult] at hk hstuck
    split at hk <;> simp_all [Result.GoesWrong]
  | timeout => rw [hsrc] at hk; simp [Result.map, Result.bind, Result.GoesWrong] at hk
  | stuck => rw [hsrc] at hstuck; exact hstuck rfl
  | trap => exact hnoTrap k hsrc
  | resource _ => rw [hsrc] at hk; simp [Result.map, Result.bind, Result.GoesWrong] at hk

private theorem cells_neverWrong_of_groundShapeT {acc : Src.KernelFront.Accepted}
    {src : Src.Program} {checked : Src.Relevance.Checked} {anf : Anf.Program}
    {cfg : Cfg.Program} {rootCId : Src.CId} {target : Ixon.Address} {abi : Abi}
    {ty : Option (Rt.Sig × Rt.FoTy)} {sc : SrcShape.Cert} {res : FoTy}
    (htyEq : ty = Recheck.rootTy src cfg rootCId)
    (hok : GroundOk acc src (Lam.Erase.Input.ofProgram src checked)
      (treeViewOf anf.ctors (fun _ => ty) 0) target abi)
    (hc : SrcShape.certOkT src sc = true)
    (hroot : src.roots.head? = some (target, rootCId))
    (hres : resTy src rootCId = some res)
    {ns : List Nat} (hs : shapeRootB src sc rootCId ns.length res = true)
    (hnoTrap : ∀ fuel, IxCC.Src.run src fuel rootCId (ns.map Src.Value.lit) ≠ .trap) :
    ¬ SrcCellsGoesWrong src checked anf.ctors ty ns := by
  have hroot0 : src.roots[0]? = some (target, rootCId) := by
    rw [← List.head?_eq_getElem?]
    exact hroot
  have hsig := SrcShape.sigOkT_of_certT hc
  have hns : Progress.NeverStuck
      (⟨⟨src, checked⟩, treeViewOf anf.ctors (fun _ => ty)⟩ : Progress.Source) (0, ns) := by
    cases res with
    | nat =>
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      have htyNat : ty = some ({}, Rt.FoTy.nat) := by
        rw [htyEq, Recheck.rootTy, hs.2]
      refine SrcShape.neverStuck_of_shape_viewT (sig := sc.sig)
        (view := treeViewOf anf.ctors (fun _ => ty)) hsig hroot0 ns hs.1 ?_
      intro v hv
      obtain ⟨n, rfl⟩ := hv.nat_inv
      have ho : Lang.obs (S := CheckedProgram)
          ((Lam.Erase.Input.ofProgram src checked, Src.Value.lit n) : Lang.Val CheckedProgram) =
          some (.nat n) := obsOf_lit _ n
      rw [ho]
      simp [treeViewOf, htyNat, IxCC.Rt.Rc.Procs.Readback.treeView]
    | enum D =>
      simp only [shapeRootB, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hinst, hB⟩ := hs
      obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 hB
      obtain ⟨κ, lpsOf, ann, Sl, Inst, root', res', hroot', hres', -, -, -, hRes⟩ := hok
      have hrr : root' = rootCId :=
        (Prod.mk.inj (Option.some.inj (hroot'.symm.trans hroot))).2
      rw [hrr, hres] at hres'
      have hD : FoTy.enum D = res' := Option.some.inj hres'
      subst hD
      obtain ⟨addrs, -, -, hall⟩ := hRes
      refine SrcShape.neverStuck_of_shape_viewT (sig := sc.sig)
        (view := treeViewOf anf.ctors (fun _ => ty)) hsig hroot0 ns hinst ?_
      intro v hv
      obtain ⟨c', ls, cs', rfl, hI, hcm⟩ := hv.enum_inv
      have hcsEq : cs' = cs := Option.some.inj (hI.symm.trans hcs)
      subst hcsEq
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hcm
      obtain ⟨s, lv, cty, hd, -, -⟩ := hsig.enums D cs' hI i c' hi
      obtain ⟨hl, t, hvt, -, -⟩ := hall c' s lv i cty hd
      show treeViewOf anf.ctors (fun _ => ty) 0
        (obsOf (Lam.Erase.Input.ofProgram src checked) (.con c' ls [] [])) ≠ none
      rw [obsOf_con hl, hvt]
      exact Option.some_ne_none _
  intro ⟨k, hk⟩
  have hstuck := hns k
  have hrun : Lang.run
      (⟨⟨src, checked⟩, treeViewOf anf.ctors (fun _ => ty)⟩ : Progress.Source) (0, ns) k =
      ((IxCC.Src.run src k rootCId (ns.map Src.Value.lit)).map
        fun v => (Lam.Erase.Input.ofProgram src checked, v)).bind
          (fun v => Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0
            (Lang.obs (S := CheckedProgram) v)) := by
    change (IxCC.Lam.Erase.Proof.srcRun ⟨src, checked⟩ (0, ns) k).bind _ = _
    unfold IxCC.Lam.Erase.Proof.srcRun
    rw [hroot0]
    rfl
  rw [hrun] at hk hstuck
  cases hsrc : IxCC.Src.run src k rootCId (ns.map Src.Value.lit) with
  | ok v =>
    rw [hsrc] at hk hstuck
    simp only [Result.map, Result.bind, Sem.viewResult] at hk hstuck
    split at hk <;> simp_all [Result.GoesWrong]
  | timeout => rw [hsrc] at hk; simp [Result.map, Result.bind, Result.GoesWrong] at hk
  | stuck => rw [hsrc] at hstuck; exact hstuck rfl
  | trap => exact hnoTrap k hsrc
  | resource _ => rw [hsrc] at hk; simp [Result.map, Result.bind, Result.GoesWrong] at hk

/-- Canonical public `Claim` assembled from an accepted `VerifiedCellsExeGrounded`, role table,
and kernel limits. -/
def cellsGroundedClaim (vg : VerifiedCellsExeGrounded) (roleTable : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits) : Claim :=
  { env := vg.claim.env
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
    tiers := { functional := true, safety := true, total := false } }

private theorem cellsTrailedFacts_of_witness {claim : Claim} {inp : X86.Exe.Input}
    {coreSz : Nat} {payloadBytes shipped : ByteArray} (ce : X86.Exe.Cells.Certified inp)
    (hlay : inp.layout = claim.layout)
    (hext : X86.Exe.Cert.extractTrailer shipped = .ok (coreSz, payloadBytes))
    (hce : X86.Exe.Cells.writeChecked inp = .ok ce)
    (hchk : checkTrailer ce.checked.bytes payloadBytes shipped = true) :
    CellsTrailedFacts claim inp shipped := by
  have hcoreOk : CoreElfHeaderOk ce.checked.bytes := coreElfHeaderOk_of_checked ce.checked
  have himg := execImage_trailer ce.checked hchk
  have hag : ExecAgree ce.checked.bytes (execImage shipped) := by
    rw [himg]; exact execAgree_trailer hchk
  exact ⟨layoutIs_cells_trailer hlay ce hchk, coreSz, payloadBytes, ce, hext, hce, hchk, hcoreOk,
    coreOf_of_checkTrailer ce.checked hchk,
    coreHashOf_of_checkTrailer hcoreOk hchk,
    himg, hag, fun hhash => binds_of_checkTrailer ce.checked hchk hhash⟩

/-- **Mode `0x03` verifier parity, policy, seed-closure, canonical-relevance, and `DefAsserts`
facts** discharged directly by `verifyCellsExeBytesGrounded`:
* `claim.policy = cellsGroundedPolicy` (`.plainRc`),
* `Own.Plain.writtenHonoured` (written `@borrowed`/`@unique` contracts honoured on the
  contract-enriched FIR of `vg.art.front`),
* an admitted prepared input `lib` (`lib.input.kernel.acc = acc`) and replay config `cfg` with:
  - `CompileClaim.checkSeedClosure lib.input vg.claim.target vg.cert.base.table limits = .ok cl`
    carrying `tableRestrictsDefault acc.table cl.defTable = true`, `HasModel.{u} cl.env` under
    the committed default binding and prelude, and `N5` `checkClosureModes = .ok ()`,
  - `Recheck.checkCanonicalRelevance cfg lib.input vg.cert.base.table vg.cert.base.relevance = true`,
  - `checkCellsGroundedAsserts lib.input.kernel.rd vg.cert vg.art ll = .ok ()`. -/
def CellsGroundedParityFacts (claim : Claim) (acc : Src.KernelFront.Accepted)
    (vg : VerifiedCellsExeGrounded) (limits : Ix.Kernel.Admission.Limits)
    (ll : Rt.Rc.Array.ListLayout) : Prop :=
  claim.policy = cellsGroundedPolicy ∧
  Own.Plain.writtenHonoured
    (Own.Plain.enrichWrittenContractsFrom vg.art.front.src vg.art.front.anf vg.art.front.fir)
    vg.art.front.admittedOwn.borrows vg.art.front.admittedOwn.uniqs = true ∧
  ∃ (lib : Recheck.NatLib.Prepared) (cfg : Recheck.Config)
    (cl : CompileClaim.ClosureAccepted lib.input vg.claim.target vg.cert.base.table limits),
    lib.input.kernel.acc = acc ∧
    CompileClaim.checkSeedClosure lib.input vg.claim.target vg.cert.base.table limits = .ok cl ∧
    CompileClaim.tableRestrictsDefault acc.table cl.defTable = true ∧
    HasModel.{u} cl.env ∧
    Recheck.checkCanonicalRelevance cfg lib.input vg.cert.base.table vg.cert.base.relevance = true ∧
    checkCellsGroundedAsserts lib.input.kernel.rd vg.cert vg.art ll = .ok ()

/-- Whenever `checkCellsGroundedAsserts` succeeds on either an unoptimized (`CellsCert`) or
optimized (`CellsOptCert`) counted-cells artifact, every written `@borrowed`/`@unique` contract
on the contract-enriched FIR of `art.front` is honoured by `art.front.admittedOwn`. -/
theorem checkCellsGroundedAsserts_writtenHonoured {rd : Src.KernelFront.Reading}
    {cert : CellsGroundedCert} {art : CellsArtifact} {ll : Rt.Rc.Array.ListLayout}
    (h : checkCellsGroundedAsserts rd cert art ll = .ok ()) :
    Own.Plain.writtenHonoured
      (Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir)
      art.front.admittedOwn.borrows art.front.admittedOwn.uniqs = true := by
  cases cert with
  | unopt c =>
    unfold checkCellsGroundedAsserts Recheck.DefAsserts.checkCellsWithReading
      Recheck.DefAsserts.checkCellsArtifact at h
    obtain ⟨_, -, hchk⟩ := except_bind_ok h
    exact Recheck.DefAsserts.check_writtenHonoured hchk rfl
  | opt c =>
    unfold checkCellsGroundedAsserts Recheck.DefAsserts.checkOptCellsWithReading at h
    obtain ⟨_, -, h⟩ := except_bind_ok h
    obtain ⟨_, hpre, -⟩ := except_bind_ok h
    exact Recheck.DefAsserts.check_writtenHonoured hpre rfl

/-- Per-function Theorem T2 written-contract guarantee from `checkCellsGroundedAsserts`: every
written `@borrowed` parameter, non-exported `@unique` parameter, and `@unique` result mode in
the contract-enriched FIR of `art.front` is honoured by `(art.front.admittedOwn.borrows,
art.front.admittedOwn.uniqs)`. -/
theorem checkCellsGroundedAsserts_writtenHonoured_spec {rd : Src.KernelFront.Reading}
    {cert : CellsGroundedCert} {art : CellsArtifact} {ll : Rt.Rc.Array.ListLayout}
    (h : checkCellsGroundedAsserts rd cert art ll = .ok ()) :
    let F := Own.Plain.enrichWrittenContractsFrom art.front.src art.front.anf art.front.fir
    ∀ (f : Fir.FunId) (_hf : f < F.size) (fd : Fir.Fun) (_hfd : F.fun? f = some fd),
      (f ∉ F.exports →
        ∀ i, i < fd.params.length →
          ((fd.contracts.getD i .many).isBorrowed = true →
            (art.front.admittedOwn.borrows.getD f []).getD i false = true) ∧
          ((fd.contracts.getD i .many).isUnique = true →
            (fd.contracts.getD i .many).isBorrowed = false →
            (art.front.admittedOwn.uniqs.getD f ([], false)).1.getD i false = true)) ∧
      (fd.result.isUnique = true → (art.front.admittedOwn.uniqs.getD f ([], false)).2 = true) := by
  intro F f hf fd hfd
  exact Own.Plain.writtenHonoured_spec (checkCellsGroundedAsserts_writtenHonoured h) hf hfd

/-- Whenever `resolveCellsEnvBytes p extEnv? = .ok envBytes`, supplying an external closure
`extEnv? = some b` forces `envBytes = b`. -/
private theorem envBytes_eq_of_resolveCellsEnvBytes {p : CellsGroundedPayload}
    {extEnv? : Option ByteArray} {envBytes : ByteArray}
    (h : resolveCellsEnvBytes p extEnv? = .ok envBytes) :
    ∀ b, extEnv? = some b → envBytes = b := by
  intro b hb
  rw [hb] at h
  unfold resolveCellsEnvBytes at h
  dsimp only at h
  split at h <;> cases h
  rfl

/-- Mode-independent structural witness shared by Mode `0x03` (`CellsGroundedWitness`) and
Mode `0x04` (`CellsGroundedWitnessV4`, projected via `VerifiedCellsExeGroundedV4.toV3`), allowing
every parity, replay, grounding, safety, Tier 1, and Tier 2 helper to apply uniformly without
duplication. -/
private structure PlainWitnessCore (exeBytes : ByteArray) (extEnv? : Option ByteArray)
    (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout)
    (vg : VerifiedCellsExeGrounded) where
  coreSz : Nat
  payloadBytes : ByteArray
  rootNames : List String
  certBytes : ByteArray
  envBytes : ByteArray
  eqRaw : ByteArray
  hints : Src.Hints
  inp0 : Recheck.Input
  lib : Recheck.NatLib.Prepared
  cfg : Recheck.Config
  ce : X86.Exe.Cells.Certified vg.input
  root0 : Recheck.Root
  rootAddr : Ixon.Address
  rootCId : Src.CId
  res : IxCC.Grounding.FoTy
  extract : X86.Exe.Cert.extractTrailer exeBytes = .ok (coreSz, payloadBytes)
  claimPolicy : vg.claim.policy = cellsGroundedPolicy
  claimRoleSome : vg.claim.roleTable.isSome = true
  envPin : ∀ b, extEnv? = some b → envBytes = b
  ingress : Recheck.ingressHints envBytes hints
    (CompileClaim.selectTargetRootsH { names := rootNames } hints vg.claim.target)
    limits = .ok inp0
  envRoot : inp0.env.root = vg.claim.env
  roleTable : inp0.env.bindingAddress = vg.claim.roleTable
  prepare : Recheck.NatLib.prepare inp0 = .ok lib
  replay :
    (vg.isOpt = false ∧ ∃ c : CellsCert, vg.cert = .unopt c ∧
      Recheck.RcReplay.decodeCells certBytes = .ok c ∧
      Recheck.RcReplay.encodeCells c = certBytes ∧
      runCells cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok vg.art) ∨
    (vg.isOpt = true ∧ ∃ c : CellsOptCert, vg.cert = .opt c ∧
      Recheck.RcReplay.decodeCellsOpt certBytes = .ok c ∧
      Recheck.RcReplay.encodeCellsOpt c = certBytes ∧
      runOptCells cfg lib.input.program c lib.entries lib.nUser lib.diags ll = .ok vg.art)
  seedClosure : CompileClaim.ClosureAccepted lib.input vg.claim.target vg.cert.base.table limits
  seedClosureOk :
    CompileClaim.checkSeedClosure lib.input vg.claim.target vg.cert.base.table limits =
      .ok seedClosure
  canonRel :
    Recheck.checkCanonicalRelevance cfg lib.input vg.cert.base.table vg.cert.base.relevance = true
  defAssertsOk :
    checkCellsGroundedAsserts lib.input.kernel.rd vg.cert vg.art ll = .ok ()
  exeInput : vg.art.exeInput vg.layout = .ok vg.input
  writeChecked : X86.Exe.Cells.writeChecked vg.input = .ok ce
  trailerOk : X86.Exe.Cert.checkTrailer ce.checked.bytes payloadBytes exeBytes = true
  rootHead : vg.art.roots.head? = some root0
  shapeOkT : SrcShape.certOkT vg.art.src vg.shapeCert = true
  shapeOkScalar : vg.isScalarShape = true → SrcShape.certOk vg.art.src vg.shapeCert = true
  groundScalar : vg.isScalarShape = true →
    groundCheck lib.input.kernel vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0)
      vg.claim.target = .ok vg.abi
  groundArray : vg.isScalarShape = false →
    ∃ k', groundShapeCheckSrcATB lib.input.kernel k' vg.art.src vg.art.checked
      vg.cert.base.relevance (treeViewOf vg.art.anf.ctors (fun _ => root0.ty) 0) vg.shapeCert
      (arrayLtThmFor lib.input.program) vg.claim.target = .ok vg.abi ∧
    groundNatEntriesTB lib.input.kernel k' vg.art.src vg.cert.base.relevance
      (lib.entries.map fun e => (e.op, e.entry, e.thm)) (arrayLtThmFor lib.input.program) = .ok ()
  srcRootHead : vg.art.src.roots.head? = some (rootAddr, rootCId)
  resTyEq : resTy vg.art.src rootCId = some res
  shapeRoot : shapeRootB vg.art.src vg.shapeCert rootCId
    (arityOf vg.art.src rootCId) res = true
  groundNat : groundNatEntries lib.input.kernel vg.art.src vg.cert.base.relevance
    (lib.entries.map fun e => (e.op, e.entry, e.thm)) = .ok ()
  boolEnumOk : cellsBoolEnumOkB vg.art.src vg.shapeCert = true
  entriesArityOk : cellsEntriesDeclaredArityB vg.art.src lib.entries = true
  entriesShapeOk : cellsEntriesShapeOkB vg.art.src vg.shapeCert lib.entries = true
  entriesRootsOk : cellsEntriesRootsOkB vg.art.src lib.nUser lib.entries = true
  extraUserRootsOk : cellsExtraUserRootsOkB vg.art.src vg.shapeCert lib.nUser = true
  notLib0 : cellsNotLib0B vg.art.fir vg.art.slow = true

private def PlainWitnessCore.ofV3 {exeBytes : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded}
    (w : CellsGroundedWitness exeBytes extEnv? limits ll vg) :
    PlainWitnessCore exeBytes extEnv? limits ll vg := {
  coreSz := w.coreSz
  payloadBytes := w.payloadBytes
  rootNames := w.payload.rootNames
  certBytes := w.payload.certBytes
  envBytes := w.envBytes
  eqRaw := w.eqRaw
  hints := w.hints
  inp0 := w.inp0
  lib := w.lib
  cfg := w.cfg
  ce := w.ce
  root0 := w.root0
  rootAddr := w.rootAddr
  rootCId := w.rootCId
  res := w.res
  extract := w.extract
  claimPolicy := w.claimPolicy
  claimRoleSome := w.claimRoleSome
  envPin := envBytes_eq_of_resolveCellsEnvBytes w.resolveEnv
  ingress := w.ingress
  envRoot := w.envRoot
  roleTable := w.roleTable
  prepare := w.prepare
  replay := w.replay
  seedClosure := w.seedClosure
  seedClosureOk := w.seedClosureOk
  canonRel := w.canonRel
  defAssertsOk := w.defAssertsOk
  exeInput := w.exeInput
  writeChecked := w.writeChecked
  trailerOk := w.trailerOk
  rootHead := w.rootHead
  shapeOkT := w.shapeOkT
  shapeOkScalar := w.shapeOkScalar
  groundScalar := w.groundScalar
  groundArray := w.groundArray
  srcRootHead := w.srcRootHead
  resTyEq := w.resTyEq
  shapeRoot := w.shapeRoot
  groundNat := w.groundNat
  boolEnumOk := w.boolEnumOk
  entriesArityOk := w.entriesArityOk
  entriesShapeOk := w.entriesShapeOk
  entriesRootsOk := w.entriesRootsOk
  extraUserRootsOk := w.extraUserRootsOk
  notLib0 := w.notLib0
}

private def PlainWitnessCore.ofV4 {exeBytes : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedV4}
    (w : CellsGroundedWitnessV4 exeBytes extEnv? limits ll vg) :
    PlainWitnessCore exeBytes extEnv? limits ll vg.toV3 := {
  coreSz := w.coreSz
  payloadBytes := w.payloadBytes
  rootNames := w.payload.rootNames
  certBytes := w.payload.certBytes
  envBytes := w.envBytes
  eqRaw := w.eqRaw
  hints := w.hints
  inp0 := w.inp0
  lib := w.lib
  cfg := w.cfg
  ce := w.ce
  root0 := w.root0
  rootAddr := w.rootAddr
  rootCId := w.rootCId
  res := w.res
  extract := w.extract
  claimPolicy := w.claimPolicy
  claimRoleSome := w.claimRoleSome
  envPin := envBytes_eq_of_resolveCellsEnvBytes w.resolveEnv
  ingress := w.ingress
  envRoot := w.envRoot
  roleTable := w.roleTable
  prepare := w.prepare
  replay := w.replay
  seedClosure := w.seedClosure
  seedClosureOk := w.seedClosureOk
  canonRel := w.canonRel
  defAssertsOk := w.defAssertsOk
  exeInput := w.exeInput
  writeChecked := w.writeChecked
  trailerOk := w.trailerOk
  rootHead := w.rootHead
  shapeOkT := w.shapeOkT
  shapeOkScalar := w.shapeOkScalar
  groundScalar := w.groundScalar
  groundArray := w.groundArray
  srcRootHead := w.srcRootHead
  resTyEq := w.resTyEq
  shapeRoot := w.shapeRoot
  groundNat := w.groundNat
  boolEnumOk := w.boolEnumOk
  entriesArityOk := w.entriesArityOk
  entriesShapeOk := w.entriesShapeOk
  entriesRootsOk := w.entriesRootsOk
  extraUserRootsOk := w.extraUserRootsOk
  notLib0 := w.notLib0
}

private theorem cellsGroundedParityFacts_of_core
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (w : PlainWitnessCore exe extEnv? limits ll vg) :
    CellsGroundedParityFacts.{u} (cellsGroundedClaim vg roleTable limits)
      w.lib.input.kernel.acc vg limits ll := by
  refine ⟨w.claimPolicy, checkCellsGroundedAsserts_writtenHonoured w.defAssertsOk,
    w.lib, w.cfg, w.seedClosure, rfl, w.seedClosureOk, w.seedClosure.tableRestricted,
    fun V _ => Ix.Kernel.Admission.checkBytes_has_model V w.seedClosure.accepted,
    w.canonRel, w.defAssertsOk⟩

/-- Derive `CellsGroundedParityFacts` directly from `CellsGroundedWitness`, consuming all five
Mode `0x03` verifier parity fields (`claimPolicy`, `seedClosure`, `seedClosureOk`, `canonRel`,
`defAssertsOk`). -/
theorem cellsGroundedParityFacts_of_witness
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (w : CellsGroundedWitness exe extEnv? limits ll vg) :
    CellsGroundedParityFacts.{u} (cellsGroundedClaim vg roleTable limits)
      w.lib.input.kernel.acc vg limits ll :=
  cellsGroundedParityFacts_of_core (.ofV3 w)

private theorem cellsGrounded_witness_rootsEq {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} (w : PlainWitnessCore exe extEnv? limits ll vg) :
    vg.art.roots = Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base
      vg.art.lowered.runtime ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))) := by
  rcases w.replay with ⟨-, c, -, -, -, hrun⟩ | ⟨-, c, -, -, -, hrun⟩
  · exact runCells_roots_eq hrun
  · exact runOptCells_roots_eq hrun

private theorem cellsGrounded_witness_outcome {V : Type u} [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} (w : PlainWitnessCore exe extEnv? limits ll vg)
    (hshape : SrcShape.certOk vg.art.src vg.shapeCert = true)
    (M : Model V w.lib.input.kernel.acc.env)
    (hrootsEq : vg.art.roots = Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base
      vg.art.lowered.runtime ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))))
    (hnat : CompileClaim.rootParamsAllNat vg.art.src w.root0 = true)
    (harityIn : vg.input.arity = w.root0.params)
    (hsafe : ∀ ns : List Nat, ns.length = vg.input.arity →
      ¬ SrcCellsGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty ns)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : ByteEval.State} (hload : Loaded w.ce.checked args s₀)
    {σ : List Sys} (hσ : Trace w.ce.checked.bytes s₀ σ) :
    PlainExeOutcomeBig
      (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
      (fun _ => False) vg.input.arity vg.input.result
      (fileBase + w.ce.checked.plan.placement.dataOffset) args σ := by
  have hheadR : (Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
      ((List.range vg.art.src.roots.length).zip (vg.art.src.roots.zip
        (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots)))).head? = some w.root0 := by
    rw [← hrootsEq]; exact w.rootHead
  rcases w.replay with ⟨-, c, hcertEq, -, -, hrun⟩ | ⟨-, c, hcertEq, -, -, hrun⟩
  · have hgn := w.groundNat
    rw [hcertEq] at hgn
    have hcov : ∀ ns, ns.length = vg.input.arity → vg.art.front.Covered c (0, ns) :=
      fun ns hns => Recheck.covered_rootsOf_head hheadR hnat (hns.trans harityIn)
    obtain ⟨r', hhead', -, hout⟩ :=
      cells_endToEnd_showsBig_of_shape hrun w.exeInput w.ce M
        (cellsEntriesRootsOk_spec w.entriesRootsOk) hgn hshape w.boolEnumOk w.entriesArityOk
        (cellsEntriesShapeOk_spec w.entriesShapeOk) (cellsNotLib0_spec w.notLib0) hcov
        hargs hload hσ
    have hr' : r' = w.root0 := Option.some.inj (hhead'.symm.trans w.rootHead)
    rw [hr'] at hout
    exact plainExeOutcomeBig_noWrong hout hsafe
  · have hgn := w.groundNat
    rw [hcertEq] at hgn
    have hcov : ∀ ns, ns.length = vg.input.arity → vg.art.front.Covered c.cells (0, ns) :=
      fun ns hns => Recheck.covered_rootsOf_head hheadR hnat (hns.trans harityIn)
    obtain ⟨r', hhead', -, hout⟩ :=
      cells_opt_endToEnd_showsBig_of_shape hrun w.exeInput w.ce M
        (cellsEntriesRootsOk_spec w.entriesRootsOk) hgn hshape w.boolEnumOk w.entriesArityOk
        (cellsEntriesShapeOk_spec w.entriesShapeOk) (cellsNotLib0_spec w.notLib0) hcov
        hargs hload hσ
    have hr' : r' = w.root0 := Option.some.inj (hhead'.symm.trans w.rootHead)
    rw [hr'] at hout
    exact plainExeOutcomeBig_noWrong hout hsafe

private theorem cellsGrounded_witness_outcome_shapeT {V : Type u} [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} (w : PlainWitnessCore exe extEnv? limits ll vg)
    (M : Model V w.lib.input.kernel.acc.env)
    (hrootsEq : vg.art.roots = Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base
      vg.art.lowered.runtime ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))))
    (hnat : CompileClaim.rootParamsAllNat vg.art.src w.root0 = true)
    (harityIn : vg.input.arity = w.root0.params)
    (hnoTrapLib : ∀ ent ∈ w.lib.entries, ent.op ∈ Rt.NatCells.natPrims →
      ∀ ns : List Nat, ns.length = ent.op.arity →
        ∀ fuel, IxCC.Src.run vg.art.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap)
    (hsafe : ∀ ns : List Nat, ns.length = vg.input.arity →
      ¬ SrcCellsGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty ns)
    {args : List (List Nat)} (hargs : ArgsOk args)
    {s₀ : ByteEval.State} (hload : Loaded w.ce.checked args s₀)
    {σ : List Sys} (hσ : Trace w.ce.checked.bytes s₀ σ) :
    PlainExeOutcomeBig
      (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
      (fun _ => False) vg.input.arity vg.input.result
      (fileBase + w.ce.checked.plan.placement.dataOffset) args σ := by
  have hheadR : (Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
      ((List.range vg.art.src.roots.length).zip (vg.art.src.roots.zip
        (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots)))).head? = some w.root0 := by
    rw [← hrootsEq]; exact w.rootHead
  rcases w.replay with ⟨-, c, hcertEq, -, -, hrun⟩ | ⟨-, c, hcertEq, -, -, hrun⟩
  · have hgn := w.groundNat
    rw [hcertEq] at hgn
    have hcov : ∀ ns, ns.length = vg.input.arity → vg.art.front.Covered c (0, ns) :=
      fun ns hns => Recheck.covered_rootsOf_head hheadR hnat (hns.trans harityIn)
    obtain ⟨r', hhead', -, hout⟩ :=
      cells_endToEnd_showsBig_of_shapeT hrun w.exeInput w.ce M
        (cellsEntriesRootsOk_spec w.entriesRootsOk) hgn w.shapeOkT w.boolEnumOk w.entriesArityOk
        (cellsEntriesShapeOk_spec w.entriesShapeOk) hnoTrapLib (cellsNotLib0_spec w.notLib0) hcov
        hargs hload hσ
    have hr' : r' = w.root0 := Option.some.inj (hhead'.symm.trans w.rootHead)
    rw [hr'] at hout
    exact plainExeOutcomeBig_noWrong hout hsafe
  · have hgn := w.groundNat
    rw [hcertEq] at hgn
    have hcov : ∀ ns, ns.length = vg.input.arity → vg.art.front.Covered c.cells (0, ns) :=
      fun ns hns => Recheck.covered_rootsOf_head hheadR hnat (hns.trans harityIn)
    obtain ⟨r', hhead', -, hout⟩ :=
      cells_opt_endToEnd_showsBig_of_shapeT hrun w.exeInput w.ce M
        (cellsEntriesRootsOk_spec w.entriesRootsOk) hgn w.shapeOkT w.boolEnumOk w.entriesArityOk
        (cellsEntriesShapeOk_spec w.entriesShapeOk) hnoTrapLib (cellsNotLib0_spec w.notLib0) hcov
        hargs hload hσ
    have hr' : r' = w.root0 := Option.some.inj (hhead'.symm.trans w.rootHead)
    rw [hr'] at hout
    exact plainExeOutcomeBig_noWrong hout hsafe

private theorem cellsGrounded_witness_trailer_kept {V : Type u} [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} (w : PlainWitnessCore exe extEnv? limits ll vg)
    (M : Model V w.lib.input.kernel.acc.env)
    (hOk : NatLibEntriesOk vg.art.src w.lib.entries)
    (hrootsEq : vg.art.roots = Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base
      vg.art.lowered.runtime ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))))
    (hnat : CompileClaim.rootParamsAllNat vg.art.src w.root0 = true)
    (harityIn : vg.input.arity = w.root0.params)
    {img : ByteArray} (hag : ExecAgree w.ce.checked.bytes img) :
    ∃ r' : Recheck.Root, vg.art.roots.head? = some r' ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
        ∀ {s_core s_img : ByteEval.State},
          Loaded w.ce.checked args s_core →
          ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
            (fun addr => OutsideSegments (IxCC.Exe.Cells.cSegs vg.input) addr ∧
              CanonicalUser addr ∧ ¬ HeaderAddr addr) →
          HeaderEquiv s_core s_img →
          (∀ {σ : List Sys}, Trace img s_img σ →
            PlainShowsBig
              (linkedOf vg.input.object
                [{ symbol := vg.input.root, params := vg.input.arity, ty := r'.ty }])
              w.ce.checked.plan.placement.textSize vg.input.arity vg.input.result
              (fileBase + w.ce.checked.plan.placement.dataOffset) args σ ∧
            PlainExeOutcomeBig (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors r'.ty)
              (SrcCellsGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors r'.ty)
              vg.input.arity vg.input.result
              (fileBase + w.ce.checked.plan.placement.dataOffset) args σ) ∧
          (∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
            ((∀ addr, OutsideSegments (IxCC.Exe.Cells.cSegs vg.input) addr →
                t_img.core.memory.bytes addr = s_img.core.memory.bytes addr) ∧
              ¬ Unspecified img t_img) ∨
            (args.length = vg.input.arity ∧
              ∃ ns, parseArgsListBig args = .ok ns ∧
                SrcCellsGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors r'.ty ns ∧
                started (fileBase + w.ce.checked.plan.placement.dataOffset) <+: σ)) := by
  have hheadR : (Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
      ((List.range vg.art.src.roots.length).zip (vg.art.src.roots.zip
        (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots)))).head? = some w.root0 := by
    rw [← hrootsEq]; exact w.rootHead
  rcases w.replay with ⟨-, c, hcertEq, -, -, hrun⟩ | ⟨-, c, hcertEq, -, -, hrun⟩
  · have hgn := w.groundNat
    rw [hcertEq] at hgn
    have heqLib : IxCC.Cfg.Rc.Proof.Array.Cells.NatLibEqns vg.art.fir vg.art.slow :=
      cellsFront_natLibEqns_of_front_ground (Recheck.RcReplay.runCells_parts hrun).frontOk M
        (cellsEntriesRootsOk_spec w.entriesRootsOk) hgn hOk
    have hcov : ∀ ns, ns.length = vg.input.arity → vg.art.front.Covered c (0, ns) :=
      fun ns hns => Recheck.covered_rootsOf_head hheadR hnat (hns.trans harityIn)
    exact IxCC.Exe.Cells.runCells_exeInput_trailer_kept hrun w.exeInput w.ce
      (cellsReplayEntriesCover_of_natLibEqns heqLib) (cellsNotLib0_spec w.notLib0) hcov hag
  · have hgn := w.groundNat
    rw [hcertEq] at hgn
    have heqLib : IxCC.Cfg.Rc.Proof.Array.Cells.NatLibEqns vg.art.fir vg.art.slow :=
      cellsFront_natLibEqns_of_front_ground (Recheck.RcReplay.runOptCells_parts hrun).frontOk M
        (cellsEntriesRootsOk_spec w.entriesRootsOk) hgn hOk
    have hcov : ∀ ns, ns.length = vg.input.arity → vg.art.front.Covered c.cells (0, ns) :=
      fun ns hns => Recheck.covered_rootsOf_head hheadR hnat (hns.trans harityIn)
    exact IxCC.Exe.Cells.runOptCells_exeInput_trailer_kept hrun w.exeInput w.ce
      (cellsReplayEntriesCover_of_natLibEqns heqLib) (cellsNotLib0_spec w.notLib0) hcov hag

private theorem cellsGrounded_witness_outcomes (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (w : PlainWitnessCore exe extEnv? limits ll vg)
    (hscalar : vg.isScalarShape = true)
    (hroleSome : vg.claim.roleTable = some roleTable) :
    let claim := cellsGroundedClaim vg roleTable limits
    Admits.{u} claim w.envBytes w.lib.input.kernel.acc ∧
    CellsTrailedFacts claim vg.input exe ∧
    vg.input.layout = claim.layout ∧
    GroundOk w.lib.input.kernel.acc vg.art.src
      (Lam.Erase.Input.ofProgram vg.art.src vg.art.checked)
      (treeViewOf vg.art.anf.ctors (fun _ => w.root0.ty) 0) claim.target claim.abi ∧
    claim.abi.arity = vg.input.arity ∧
    (∀ ns : List Nat, ns.length = vg.input.arity → ReturnsCanon vg.art.src ns) ∧
    (∀ args, ArgsOk args → ∀ s₀, Loaded w.ce.checked args s₀ →
      ∀ σ, Trace w.ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig
          (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
          (fun _ => False) vg.input.arity vg.input.result
          (fileBase + w.ce.checked.plan.placement.dataOffset) args σ) ∧
    (∀ {img : ByteArray}, ExecAgree w.ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded w.ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig
            (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
            (fun _ => False) vg.input.arity vg.input.result
            (fileBase + w.ce.checked.plan.placement.dataOffset) args σ) ∧
    (∀ {img : ByteArray}, ExecAgree w.ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded w.ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ∀ a : Word, OutsideSegments (X86.Exe.Cells.frame vg.input).segments a →
            t_img.core.memory.bytes a = s_img.core.memory.bytes a) := by
  have hshape : SrcShape.certOk vg.art.src vg.shapeCert = true := w.shapeOkScalar hscalar
  let claim := cellsGroundedClaim vg roleTable limits
  have hrootsEq := cellsGrounded_witness_rootsEq w
  obtain ⟨r1, hhead1, -, -, harityIn, hlayIn, -, -⟩ :=
    cellsArtifact_exeInput_parts w.exeInput
  have hrEq : r1 = w.root0 := Option.some.inj (hhead1.symm.trans w.rootHead)
  rw [hrEq] at harityIn
  have hnat1 : CompileClaim.rootParamsAllNat vg.art.src w.root0 = true :=
    cellsArtifact_exeInput_rootParamsAllNat w.exeInput w.rootHead
  have hheadRows : (Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
      ((List.range vg.art.src.roots.length).zip
        (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))))[0]? =
      some w.root0 := by
    rw [← hrootsEq, ← List.head?_eq_getElem?]
    exact w.rootHead
  obtain ⟨j, addr', fx, fn, sym, hrow, hrty⟩ := Recheck.rootsOf_get_const hheadRows
  simp only [List.getElem?_zip_eq_some] at hrow
  obtain ⟨-, hsrc0, -⟩ := hrow
  have hsrcHead0 : vg.art.src.roots.head? = some (addr', w.root0.const) := by
    rw [List.head?_eq_getElem?]
    exact hsrc0
  have hrcEq : w.root0.const = w.rootCId :=
    (Prod.mk.inj (Option.some.inj (hsrcHead0.symm.trans w.srcRootHead))).2
  have hok : GroundOk w.lib.input.kernel.acc vg.art.src
      (Lam.Erase.Input.ofProgram vg.art.src vg.art.checked)
      (treeViewOf vg.art.anf.ctors (fun _ => w.root0.ty) 0) claim.target claim.abi :=
    groundCheck_sound (w.groundScalar hscalar)
  have haccEq : w.lib.input.kernel.acc = w.inp0.kernel.acc := natLib_prepare_acc w.prepare
  have hroleEq : w.inp0.env.bindingAddress = some claim.roleTable := by
    dsimp only [claim, cellsGroundedClaim]
    rw [w.roleTable, hroleSome]
  have hkey0 : keyOf w.inp0.kernel.acc claim.target ≠ none := by
    rw [← haccEq]
    exact hok.target_key
  have hadm : Admits.{u} claim w.envBytes w.lib.input.kernel.acc := by
    rw [haccEq]
    exact admits_of_ingressHints.{u} w.ingress w.envRoot hroleEq hkey0
  obtain ⟨M⟩ := acceptedEnv_model V w.lib.input.kernel.acc
  have hok0 := hok
  obtain ⟨κ, lpsOf, ann, Sl, Inst, root', res', hroot', -, -, hparams, -, -⟩ := hok0
  have hrr := Prod.mk.inj (Option.some.inj (hroot'.symm.trans w.srcRootHead))
  have hsrcTarget : vg.art.src.roots.head? = some (claim.target, w.rootCId) := by
    rw [hrr.1]; exact w.srcRootHead
  have harityCId : arityOf vg.art.src w.rootCId = w.root0.params := by
    rw [← hrcEq]; exact arityOf_eq_rootParams hnat1
  have harity : claim.abi.arity = vg.input.arity := by
    rw [harityIn, ← harityCId]
    dsimp only [claim, cellsGroundedClaim] at hparams ⊢
    unfold Abi.arity
    rw [hparams, hrr.2]
    exact ArgTy.natCount_replicate_nat _
  have hlay : vg.input.layout = claim.layout := by
    rw [hlayIn]; rfl
  have hcanon : ∀ ns : List Nat, ns.length = vg.input.arity → ReturnsCanon vg.art.src ns := by
    intro ns hns
    have hns' : ns.length = arityOf vg.art.src w.rootCId := by
      rw [hns, harityIn, harityCId]
    exact returnsCanon_of_shape hshape hsrcTarget w.resTyEq (by rw [hns']; exact w.shapeRoot)
  have hsafe : ∀ ns : List Nat, ns.length = vg.input.arity →
      ¬ SrcCellsGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty ns := by
    intro ns hns
    have hns' : ns.length = arityOf vg.art.src w.rootCId := by
      rw [hns, harityIn, harityCId]
    exact cells_neverWrong_of_groundShape (by rw [← hrcEq]; exact hrty) hok hshape hsrcTarget
      w.resTyEq (by rw [hns']; exact w.shapeRoot)
  have htr : CellsTrailedFacts claim vg.input exe :=
    cellsTrailedFacts_of_witness w.ce hlay w.extract w.writeChecked w.trailerOk
  have hOut : ∀ args, ArgsOk args → ∀ s₀, Loaded w.ce.checked args s₀ →
      ∀ σ, Trace w.ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig
          (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
          (fun _ => False) vg.input.arity vg.input.result
          (fileBase + w.ce.checked.plan.placement.dataOffset) args σ :=
    fun _ hargs _ hload _ hσ =>
      cellsGrounded_witness_outcome w hshape M hrootsEq hnat1 harityIn hsafe hargs hload hσ
  have hOk : NatLibEntriesOk vg.art.src w.lib.entries :=
    natLibEntriesOk_of_shape hshape w.boolEnumOk w.entriesArityOk
      (cellsEntriesShapeOk_spec w.entriesShapeOk)
  obtain ⟨hTransfer, hKept⟩ := cells_shipped_transfer_kept_of_trailer w.ce w.rootHead hsafe
    (fun hag => cellsGrounded_witness_trailer_kept w M hOk hrootsEq hnat1 harityIn hag)
  exact ⟨hadm, htr, hlay, hok, harity, hcanon, hOut, hTransfer, hKept⟩

private theorem cellsGrounded_witness_outcomes_unconditional (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (w : PlainWitnessCore exe extEnv? limits ll vg)
    (hroleSome : vg.claim.roleTable = some roleTable) :
    let claim := cellsGroundedClaim vg roleTable limits
    Admits.{u} claim w.envBytes w.lib.input.kernel.acc ∧
    CellsTrailedFacts claim vg.input exe ∧
    vg.input.layout = claim.layout ∧
    GroundOkS.{u} w.lib.input.kernel.acc vg.art.src
      (Lam.Erase.Input.ofProgram vg.art.src vg.art.checked)
      (treeViewOf vg.art.anf.ctors (fun _ => w.root0.ty) 0) claim.target claim.abi ∧
    claim.abi.arity = vg.input.arity ∧
    (∀ ns : List Nat, ns.length = vg.input.arity → ReturnsCanon vg.art.src ns) ∧
    (∀ args, ArgsOk args → ∀ s₀, Loaded w.ce.checked args s₀ →
      ∀ σ, Trace w.ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig
          (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
          (fun _ => False) vg.input.arity vg.input.result
          (fileBase + w.ce.checked.plan.placement.dataOffset) args σ) ∧
    (∀ {img : ByteArray}, ExecAgree w.ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded w.ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig
            (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
            (fun _ => False) vg.input.arity vg.input.result
            (fileBase + w.ce.checked.plan.placement.dataOffset) args σ) ∧
    (∀ {img : ByteArray}, ExecAgree w.ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded w.ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ∀ a : Word, OutsideSegments (X86.Exe.Cells.frame vg.input).segments a →
            t_img.core.memory.bytes a = s_img.core.memory.bytes a) := by
  cases hsc : vg.isScalarShape with
  | true =>
    obtain ⟨hadm, htr, hlay, hok, harity, hcanon, hOut, hTransfer, hKept⟩ :=
      cellsGrounded_witness_outcomes V w hsc hroleSome
    exact ⟨hadm, htr, hlay, GroundOkR.toS (GroundOkR.of_groundOk hok), harity, hcanon, hOut,
      hTransfer, hKept⟩
  | false =>
    let claim := cellsGroundedClaim vg roleTable limits
    have hrootsEq := cellsGrounded_witness_rootsEq w
    obtain ⟨r1, hhead1, -, -, harityIn, hlayIn, -, -⟩ :=
      cellsArtifact_exeInput_parts w.exeInput
    have hrEq : r1 = w.root0 := Option.some.inj (hhead1.symm.trans w.rootHead)
    rw [hrEq] at harityIn
    have hnat1 : CompileClaim.rootParamsAllNat vg.art.src w.root0 = true :=
      cellsArtifact_exeInput_rootParamsAllNat w.exeInput w.rootHead
    have hheadRows : (Recheck.rootsOf w.cfg vg.art.src vg.art.cfg.base vg.art.lowered.runtime
        ((List.range vg.art.src.roots.length).zip
          (vg.art.src.roots.zip (vg.art.cfg.base.exports.zip vg.art.lowered.runtime.roots))))[0]? =
        some w.root0 := by
      rw [← hrootsEq, ← List.head?_eq_getElem?]
      exact w.rootHead
    obtain ⟨j, addr', fx, fn, sym, hrow, hrty⟩ := Recheck.rootsOf_get_const hheadRows
    simp only [List.getElem?_zip_eq_some] at hrow
    obtain ⟨-, hsrc0, -⟩ := hrow
    have hsrcHead0 : vg.art.src.roots.head? = some (addr', w.root0.const) := by
      rw [List.head?_eq_getElem?]
      exact hsrc0
    have hrcEq : w.root0.const = w.rootCId :=
      (Prod.mk.inj (Option.some.inj (hsrcHead0.symm.trans w.srcRootHead))).2
    obtain ⟨k', hATB, hNatTB⟩ := w.groundArray hsc
    obtain ⟨hShapeA, rootNT, hrootNT, hnoTrap0⟩ := groundShapeCheckSrcATB_sound hATB V
    obtain ⟨hOkRAL, -, -⟩ := groundShapeCheckSrcA_sound hShapeA
    have hok : GroundOkS.{u} w.lib.input.kernel.acc vg.art.src
        (Lam.Erase.Input.ofProgram vg.art.src vg.art.checked)
        (treeViewOf vg.art.anf.ctors (fun _ => w.root0.ty) 0) claim.target claim.abi :=
      hOkRAL.toS
    have haccEq : w.lib.input.kernel.acc = w.inp0.kernel.acc := natLib_prepare_acc w.prepare
    have hroleEq : w.inp0.env.bindingAddress = some claim.roleTable := by
      dsimp only [claim, cellsGroundedClaim]
      rw [w.roleTable, hroleSome]
    have hok0 := hok
    obtain ⟨κ, root', res', hroot', -, hkey0', hparams, -, -⟩ := hok
    have hkey0 : keyOf w.inp0.kernel.acc claim.target ≠ none := by
      rw [← haccEq]
      show (EnvReading.ofAccepted w.lib.input.kernel.acc).keyAt claim.target ≠ none
      rw [hkey0']
      exact Option.some_ne_none _
    have hadm : Admits.{u} claim w.envBytes w.lib.input.kernel.acc := by
      rw [haccEq]
      exact admits_of_ingressHints.{u} w.ingress w.envRoot hroleEq hkey0
    obtain ⟨M⟩ := acceptedEnv_model V w.lib.input.kernel.acc
    have hrr := Prod.mk.inj (Option.some.inj (hroot'.symm.trans w.srcRootHead))
    have hsrcTarget : vg.art.src.roots.head? = some (claim.target, w.rootCId) := by
      rw [hrr.1]; exact w.srcRootHead
    have hrootNTEq : rootNT = w.rootCId :=
      (Prod.mk.inj (Option.some.inj (hrootNT.symm.trans hsrcTarget))).2
    subst hrootNTEq
    have harityCId : arityOf vg.art.src w.rootCId = w.root0.params := by
      rw [← hrcEq]; exact arityOf_eq_rootParams hnat1
    have harity : claim.abi.arity = vg.input.arity := by
      rw [harityIn, ← harityCId]
      dsimp only [claim, cellsGroundedClaim] at hparams ⊢
      unfold Abi.arity
      rw [hparams, hrr.2]
      exact ArgTy.natCount_replicate_nat _
    have hlay : vg.input.layout = claim.layout := by
      rw [hlayIn]; rfl
    have hcanon : ∀ ns : List Nat, ns.length = vg.input.arity → ReturnsCanon vg.art.src ns := by
      intro ns hns
      have hns' : ns.length = arityOf vg.art.src w.rootCId := by
        rw [hns, harityIn, harityCId]
      exact returnsCanon_of_shapeT w.shapeOkT hsrcTarget w.resTyEq (by rw [hns']; exact w.shapeRoot)
    have hsafe : ∀ ns : List Nat, ns.length = vg.input.arity →
        ¬ SrcCellsGoesWrong vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty ns := by
      intro ns hns
      have hns' : ns.length = arityOf vg.art.src w.rootCId := by
        rw [hns, harityIn, harityCId]
      exact cells_neverWrong_of_groundShapeTS (by rw [← hrcEq]; exact hrty) hok0 w.shapeOkT
        hsrcTarget w.resTyEq (by rw [hns']; exact w.shapeRoot) (hnoTrap0 ns hns')
    have hnoTrapLib : ∀ ent ∈ w.lib.entries, ent.op ∈ Rt.NatCells.natPrims →
        ∀ ns : List Nat, ns.length = ent.op.arity →
          ∀ fuel, IxCC.Src.run vg.art.src fuel ent.entry (ns.map Src.Value.lit) ≠ .trap := by
      have hnt := (groundNatEntriesTB_sound hNatTB V).2
      intro ent hmem _ ns hns fuel
      exact hnt ent.op ent.entry ent.thm (List.mem_map.mpr ⟨ent, hmem, rfl⟩) ns hns fuel
    have htr : CellsTrailedFacts claim vg.input exe :=
      cellsTrailedFacts_of_witness w.ce hlay w.extract w.writeChecked w.trailerOk
    have hOut : ∀ args, ArgsOk args → ∀ s₀, Loaded w.ce.checked args s₀ →
        ∀ σ, Trace w.ce.checked.bytes s₀ σ →
          PlainExeOutcomeBig
            (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
            (fun _ => False) vg.input.arity vg.input.result
            (fileBase + w.ce.checked.plan.placement.dataOffset) args σ :=
      fun _ hargs _ hload _ hσ =>
        cellsGrounded_witness_outcome_shapeT w M hrootsEq hnat1 harityIn hnoTrapLib hsafe
          hargs hload hσ
    have hOk : NatLibEntriesOk vg.art.src w.lib.entries :=
      natLibEntriesOk_of_shapeT w.shapeOkT w.boolEnumOk w.entriesArityOk
        (cellsEntriesShapeOk_spec w.entriesShapeOk) hnoTrapLib
    obtain ⟨hTransfer, hKept⟩ := cells_shipped_transfer_kept_of_trailer w.ce w.rootHead hsafe
      (fun hag => cellsGrounded_witness_trailer_kept w M hOk hrootsEq hnat1 harityIn hag)
    exact ⟨hadm, htr, hlay, hok0, harity, hcanon, hOut, hTransfer, hKept⟩

private theorem cellsGrounded_witness_outcomes_shapeT (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (w : PlainWitnessCore exe extEnv? limits ll vg)
    (hroleSome : vg.claim.roleTable = some roleTable)
    (_hnoTrap : ∀ addr c, (addr, c) ∈ vg.art.src.roots →
      ∀ ns : List Nat, ns.length = arityOf vg.art.src c →
        ∀ fuel, IxCC.Src.run vg.art.src fuel c (ns.map Src.Value.lit) ≠ .trap) :
    let claim := cellsGroundedClaim vg roleTable limits
    Admits.{u} claim w.envBytes w.lib.input.kernel.acc ∧
    CellsTrailedFacts claim vg.input exe ∧
    vg.input.layout = claim.layout ∧
    GroundOkS.{u} w.lib.input.kernel.acc vg.art.src
      (Lam.Erase.Input.ofProgram vg.art.src vg.art.checked)
      (treeViewOf vg.art.anf.ctors (fun _ => w.root0.ty) 0) claim.target claim.abi ∧
    claim.abi.arity = vg.input.arity ∧
    (∀ ns : List Nat, ns.length = vg.input.arity → ReturnsCanon vg.art.src ns) ∧
    (∀ args, ArgsOk args → ∀ s₀, Loaded w.ce.checked args s₀ →
      ∀ σ, Trace w.ce.checked.bytes s₀ σ →
        PlainExeOutcomeBig
          (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
          (fun _ => False) vg.input.arity vg.input.result
          (fileBase + w.ce.checked.plan.placement.dataOffset) args σ) ∧
    (∀ {img : ByteArray}, ExecAgree w.ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded w.ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig
            (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
            (fun _ => False) vg.input.arity vg.input.result
            (fileBase + w.ce.checked.plan.placement.dataOffset) args σ) ∧
    (∀ {img : ByteArray}, ExecAgree w.ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded w.ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ∀ a : Word, OutsideSegments (X86.Exe.Cells.frame vg.input).segments a →
            t_img.core.memory.bytes a = s_img.core.memory.bytes a) :=
  cellsGrounded_witness_outcomes_unconditional V w hroleSome

/-! ## Section 2: Headline End-to-End Soundness Theorems -/

/-- **End-to-end kernel-meaning soundness of self-contained `verifyCellsExeBytesGrounded` at ANY
kernel `limits`**: whenever `verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg`
and the claim names a role table `roleTable`, there exist committed closure bytes `envBytes`,
an admitted kernel state `acc`, and a checked counted-cells ELF core `ce` such that:
* `Admits claim envBytes acc` (the kernel admits the committed closure at `limits`),
* `CellsTrailedFacts claim vg.input exe` (`LayoutIs claim exe`, exact `coreOf exe = some
  ce.checked.bytes`, `coreHashOf`, `Claim.Binds exe`, and `ExecAgree`),
* `LayoutIs claim ce.checked.bytes`, `CellsCoreSafety claim ce.checked.bytes`
  (`SysAllowed ∧ ¬ Unspecified`), and arbitrary-size `Nat` kernel-denotation agreement
  `CellsFileTier1 claim acc (fileBase + ce.checked.plan.placement.dataOffset) ce.checked.bytes`. -/
theorem cellsGrounded_core_sound (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg)
    (hscalar : vg.isScalarShape = true)
    (hroleSome : vg.claim.roleTable = some roleTable) :
    ∃ (envBytes : ByteArray) (acc : Src.KernelFront.Accepted),
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      CellsTrailedFacts claim vg.input exe ∧
      ∃ ce : X86.Exe.Cells.Certified vg.input,
        X86.Exe.Cells.writeChecked vg.input = .ok ce ∧
        coreOf exe = some ce.checked.bytes ∧
        LayoutIs claim ce.checked.bytes ∧
        CellsCoreSafety claim ce.checked.bytes ∧
        CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset)
          ce.checked.bytes := by
  obtain ⟨w⟩ := verifyCellsExeBytesGrounded_parts h
  obtain ⟨hadm, htr, hlay, hok, harity, hcanon, hOut, -, -⟩ :=
    cellsGrounded_witness_outcomes V (.ofV3 w) hscalar hroleSome
  let claim := cellsGroundedClaim vg roleTable limits
  have hexec : execImage w.ce.checked.bytes = w.ce.checked.bytes :=
    execImage_checked w.ce.checked
  have hSafety : CellsCoreSafety claim w.ce.checked.bytes := by
    intro args hargs s₀ hload
    have hcoreLoad : Loaded w.ce.checked args s₀ := LoadedFile.toLoaded w.ce.checked hload
    refine ⟨fun σ hσ e he => ?_, fun σ s hr => ?_⟩
    · have hσ' : Trace w.ce.checked.bytes s₀ σ := by
        unfold FileTrace at hσ; rwa [hexec] at hσ
      exact claim.abi.sysAllowed_of_sysAllowed
        (sysAllowed_of_outcomeBig (hOut args hargs s₀ hcoreLoad σ hσ') e he)
    · have hr' : Run w.ce.checked.bytes s₀ σ s := by
        unfold FileRun at hr; rwa [hexec] at hr
      rw [hexec]
      exact not_unspecified_of_outcomeBig (hOut args hargs s₀ hcoreLoad) hr'
  have hTier1 : CellsFileTier1.{u} claim w.lib.input.kernel.acc
      (fileBase + w.ce.checked.plan.placement.dataOffset) w.ce.checked.bytes := by
    intro args hargs s₀ hload σ hσ
    have hcoreLoad : Loaded w.ce.checked args s₀ := LoadedFile.toLoaded w.ce.checked hload
    have hσ' : Trace w.ce.checked.bytes s₀ σ := by
      unfold FileTrace at hσ; rwa [hexec] at hσ
    have hout := hOut args hargs s₀ hcoreLoad σ hσ'
    exact ⟨cellsTier1Stdout_of_outcomeBig.{u} hok harity hcanon hout,
      cellsTier1Exit_of_outcomeBig.{u} hok harity hcanon hout⟩
  exact ⟨w.envBytes, w.lib.input.kernel.acc, hadm, cellsGroundedParityFacts_of_witness w,
    htr, w.ce, w.writeChecked,
    coreOf_of_checkTrailer w.ce.checked w.trailerOk,
    layoutIs_cells_checked hlay w.ce, hSafety, hTier1⟩

/-- **End-to-end kernel-meaning soundness of `verifyCellsExeBytesGrounded` (`SrcShape.certOkT`)**:
for array-using `NatLib` entries or user roots, given per-root trap-freedom `hnoTrap`, delivers
`Admits ∧ CellsGroundedParityFacts ∧ CellsTrailedFacts ∧ LayoutIs ∧ CellsCoreSafety ∧
CellsFileTier1` on the core. -/
theorem cellsGrounded_core_sound_shapeT (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg)
    (hroleSome : vg.claim.roleTable = some roleTable)
    (hnoTrap : ∀ addr c, (addr, c) ∈ vg.art.src.roots →
      ∀ ns : List Nat, ns.length = arityOf vg.art.src c →
        ∀ fuel, IxCC.Src.run vg.art.src fuel c (ns.map Src.Value.lit) ≠ .trap) :
    ∃ (envBytes : ByteArray) (acc : Src.KernelFront.Accepted),
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      CellsTrailedFacts claim vg.input exe ∧
      ∃ ce : X86.Exe.Cells.Certified vg.input,
        X86.Exe.Cells.writeChecked vg.input = .ok ce ∧
        coreOf exe = some ce.checked.bytes ∧
        LayoutIs claim ce.checked.bytes ∧
        CellsCoreSafety claim ce.checked.bytes ∧
        CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset)
          ce.checked.bytes := by
  obtain ⟨w⟩ := verifyCellsExeBytesGrounded_parts h
  obtain ⟨hadm, htr, hlay, hok, harity, hcanon, hOut, -, -⟩ :=
    cellsGrounded_witness_outcomes_shapeT V (.ofV3 w) hroleSome hnoTrap
  let claim := cellsGroundedClaim vg roleTable limits
  have hexec : execImage w.ce.checked.bytes = w.ce.checked.bytes :=
    execImage_checked w.ce.checked
  have hSafety : CellsCoreSafety claim w.ce.checked.bytes := by
    intro args hargs s₀ hload
    have hcoreLoad : Loaded w.ce.checked args s₀ := LoadedFile.toLoaded w.ce.checked hload
    refine ⟨fun σ hσ e he => ?_, fun σ s hr => ?_⟩
    · have hσ' : Trace w.ce.checked.bytes s₀ σ := by
        unfold FileTrace at hσ; rwa [hexec] at hσ
      exact claim.abi.sysAllowed_of_sysAllowed
        (sysAllowed_of_outcomeBig (hOut args hargs s₀ hcoreLoad σ hσ') e he)
    · have hr' : Run w.ce.checked.bytes s₀ σ s := by
        unfold FileRun at hr; rwa [hexec] at hr
      rw [hexec]
      exact not_unspecified_of_outcomeBig (hOut args hargs s₀ hcoreLoad) hr'
  have hTier1 : CellsFileTier1.{u} claim w.lib.input.kernel.acc
      (fileBase + w.ce.checked.plan.placement.dataOffset) w.ce.checked.bytes := by
    intro args hargs s₀ hload σ hσ
    have hcoreLoad : Loaded w.ce.checked args s₀ := LoadedFile.toLoaded w.ce.checked hload
    have hσ' : Trace w.ce.checked.bytes s₀ σ := by
      unfold FileTrace at hσ; rwa [hexec] at hσ
    have hout := hOut args hargs s₀ hcoreLoad σ hσ'
    exact ⟨cellsTier1Stdout_of_outcomeBigS.{u} hok harity hcanon hout,
      cellsTier1Exit_of_outcomeBigS.{u} hok harity hcanon hout⟩
  exact ⟨w.envBytes, w.lib.input.kernel.acc, hadm, cellsGroundedParityFacts_of_witness w,
    htr, w.ce, w.writeChecked,
    coreOf_of_checkTrailer w.ce.checked w.trailerOk,
    layoutIs_cells_checked hlay w.ce, hSafety, hTier1⟩

/-- **Parametric shipped-file upgrade for `verifyCellsExeBytesGrounded` (scalar shape)**: given a
cells-shell trailer trace-transfer proof (`hTrace`) and `OutsideSegments` memory-preservation proof
(`hKept`) for `X86.Exe.Cells.Certified vg.input`, lifts `verifyCellsExeBytesGrounded` directly to
**`Admits ∧ CellsGroundedParityFacts ∧ LayoutIs claim exe ∧ CellsTrailedFacts ∧
CellsCoreSafety claim exe ∧ CellsFileTier1 ... exe ∧ Tier2 claim exe`** on the shipped `.ix.cert`
file `exe`. -/
theorem cellsGrounded_shipped_sound_of_trailer_kept (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg)
    (hscalar : vg.isScalarShape = true)
    (hroleSome : vg.claim.roleTable = some roleTable)
    (hTrace : ∀ ce : X86.Exe.Cells.Certified vg.input,
      X86.Exe.Cells.writeChecked vg.input = .ok ce →
      ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ → Trace ce.checked.bytes s_core σ)
    (hKept : ∀ ce : X86.Exe.Cells.Certified vg.input,
      X86.Exe.Cells.writeChecked vg.input = .ok ce →
      ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ∀ a : Word, OutsideSegments (X86.Exe.Cells.frame vg.input).segments a →
            t_img.core.memory.bytes a = s_img.core.memory.bytes a) :
    ∃ (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe := by
  obtain ⟨w⟩ := verifyCellsExeBytesGrounded_parts h
  obtain ⟨hadm, htr, hlay, hok, harity, hcanon, hOut, -, -⟩ :=
    cellsGrounded_witness_outcomes V (.ofV3 w) hscalar hroleSome
  have hTransfer : ∀ {img : ByteArray}, ExecAgree w.ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded w.ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig
            (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
            (fun _ => False) vg.input.arity vg.input.result
            (fileBase + w.ce.checked.plan.placement.dataOffset) args σ :=
    fun {img} hag {args} hargs {s_core s_img} hload hab heq {σ} hσ =>
      hOut args hargs s_core hload σ (hTrace w.ce w.writeChecked hag hargs hload hab heq hσ)
  obtain ⟨hTier1, hSafety⟩ := cells_shipped_tier1_of_trailer_transfer w.ce w.trailerOk hok harity
    hcanon hTransfer
  have hTier2 : Tier2 (cellsGroundedClaim vg roleTable limits) exe :=
    cells_shipped_tier2_of_trailer_kept w.ce w.trailerOk hTransfer
      (fun {img} hag {args} hargs {s_core s_img} hload hab heq {σ t_img} hr =>
        hKept w.ce w.writeChecked hag hargs hload hab heq hr)
  exact ⟨w.envBytes, w.lib.input.kernel.acc, w.ce, hadm, cellsGroundedParityFacts_of_witness w,
    layoutIs_cells_trailer hlay w.ce w.trailerOk, htr, hSafety, hTier1, hTier2⟩

/-- **Parametric shipped-file upgrade for `verifyCellsExeBytesGrounded` (`SrcShape.certOkT`)**:
lifts array-aware `verifyCellsExeBytesGrounded` + per-root `hnoTrap` + cells-shell trailer
transfer/preservation proofs directly to **`Admits ∧ CellsGroundedParityFacts ∧ LayoutIs claim exe ∧
CellsTrailedFacts ∧ CellsCoreSafety claim exe ∧ CellsFileTier1 ... exe ∧ Tier2 claim exe`** on
`exe`. -/
theorem cellsGrounded_shipped_sound_shapeT_of_trailer_kept (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg)
    (hroleSome : vg.claim.roleTable = some roleTable)
    (hnoTrap : ∀ addr c, (addr, c) ∈ vg.art.src.roots →
      ∀ ns : List Nat, ns.length = arityOf vg.art.src c →
        ∀ fuel, IxCC.Src.run vg.art.src fuel c (ns.map Src.Value.lit) ≠ .trap)
    (hTrace : ∀ ce : X86.Exe.Cells.Certified vg.input,
      X86.Exe.Cells.writeChecked vg.input = .ok ce →
      ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ → Trace ce.checked.bytes s_core σ)
    (hKept : ∀ ce : X86.Exe.Cells.Certified vg.input,
      X86.Exe.Cells.writeChecked vg.input = .ok ce →
      ∀ {img : ByteArray}, ExecAgree ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys} {t_img : ByteEval.State}, Run img s_img σ t_img →
          ∀ a : Word, OutsideSegments (X86.Exe.Cells.frame vg.input).segments a →
            t_img.core.memory.bytes a = s_img.core.memory.bytes a) :
    ∃ (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe := by
  obtain ⟨w⟩ := verifyCellsExeBytesGrounded_parts h
  obtain ⟨hadm, htr, hlay, hok, harity, hcanon, hOut, -, -⟩ :=
    cellsGrounded_witness_outcomes_shapeT V (.ofV3 w) hroleSome hnoTrap
  have hTransfer : ∀ {img : ByteArray}, ExecAgree w.ce.checked.bytes img →
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s_core s_img : ByteEval.State},
        Loaded w.ce.checked args s_core →
        ArgBlock s_core.core.memory (s_core.core.readReg .rsp) args
          (fun a => OutsideSegments (X86.Exe.Cells.frame vg.input).segments a ∧
            CanonicalUser a ∧ ¬ HeaderAddr a) →
        HeaderEquiv s_core s_img →
        ∀ {σ : List Sys}, Trace img s_img σ →
          PlainExeOutcomeBig
            (SrcCellsEval vg.art.src vg.art.checked vg.art.anf.ctors w.root0.ty)
            (fun _ => False) vg.input.arity vg.input.result
            (fileBase + w.ce.checked.plan.placement.dataOffset) args σ :=
    fun {img} hag {args} hargs {s_core s_img} hload hab heq {σ} hσ =>
      hOut args hargs s_core hload σ (hTrace w.ce w.writeChecked hag hargs hload hab heq hσ)
  obtain ⟨hTier1, hSafety⟩ := cells_shipped_tier1_of_trailer_transferS w.ce w.trailerOk hok harity
    hcanon hTransfer
  have hTier2 : Tier2 (cellsGroundedClaim vg roleTable limits) exe :=
    cells_shipped_tier2_of_trailer_kept w.ce w.trailerOk hTransfer
      (fun {img} hag {args} hargs {s_core s_img} hload hab heq {σ t_img} hr =>
        hKept w.ce w.writeChecked hag hargs hload hab heq hr)
  exact ⟨w.envBytes, w.lib.input.kernel.acc, w.ce, hadm, cellsGroundedParityFacts_of_witness w,
    layoutIs_cells_trailer hlay w.ce w.trailerOk, htr, hSafety, hTier1, hTier2⟩

/-- **Unconditional Mode `0x03` shipped-ELF soundness (`verifyCellsExeBytesGrounded`, scalar
shape)**: directly from `verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg`,
`vg.isScalarShape = true`, and `vg.claim.roleTable = some roleTable` (with zero `hnoTrap`,
`hTrace`, or `hKept` hypotheses), delivers `Admits`, `CellsGroundedParityFacts`, `LayoutIs claim
exe`, `CellsTrailedFacts`, `CellsCoreSafety claim exe`, arbitrary-size `CellsFileTier1`, and full
`Tier2 claim exe` (`SysAllowed ∧ ¬ Unspecified ∧ Kept`) on the shipped `.ix.cert` file `exe`. -/
theorem cellsGrounded_shipped_sound (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg)
    (hscalar : vg.isScalarShape = true)
    (hroleSome : vg.claim.roleTable = some roleTable) :
    ∃ (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe := by
  obtain ⟨w⟩ := verifyCellsExeBytesGrounded_parts h
  obtain ⟨hadm, htr, hlay, hok, harity, hcanon, -, hTransfer, hKept⟩ :=
    cellsGrounded_witness_outcomes V (.ofV3 w) hscalar hroleSome
  obtain ⟨hTier1, hSafety⟩ := cells_shipped_tier1_of_trailer_transfer w.ce w.trailerOk hok harity
    hcanon hTransfer
  have hTier2 : Tier2 (cellsGroundedClaim vg roleTable limits) exe :=
    cells_shipped_tier2_of_trailer_kept w.ce w.trailerOk hTransfer hKept
  exact ⟨w.envBytes, w.lib.input.kernel.acc, w.ce, hadm, cellsGroundedParityFacts_of_witness w,
    layoutIs_cells_trailer hlay w.ce w.trailerOk, htr, hSafety, hTier1, hTier2⟩

/-- **Unconditional Mode `0x03` shipped-ELF soundness (`verifyCellsExeBytesGrounded`,
`SrcShape.certOkT`)**: directly from `verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll =
.ok vg`, `vg.claim.roleTable = some roleTable`, and per-root `hnoTrap` (with zero `hTrace` or
`hKept` hypotheses), delivers `Admits`, `CellsGroundedParityFacts`, `LayoutIs claim exe`,
`CellsTrailedFacts`, `CellsCoreSafety claim exe`, arbitrary-size `CellsFileTier1`, and full
`Tier2 claim exe` (`SysAllowed ∧ ¬ Unspecified ∧ Kept`) on the shipped `.ix.cert` file `exe`. -/
theorem cellsGrounded_shipped_sound_shapeT (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded} {roleTable : Ixon.Address}
    (h : verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg)
    (hroleSome : vg.claim.roleTable = some roleTable)
    (hnoTrap : ∀ addr c, (addr, c) ∈ vg.art.src.roots →
      ∀ ns : List Nat, ns.length = arityOf vg.art.src c →
        ∀ fuel, IxCC.Src.run vg.art.src fuel c (ns.map Src.Value.lit) ≠ .trap) :
    ∃ (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe := by
  obtain ⟨w⟩ := verifyCellsExeBytesGrounded_parts h
  obtain ⟨hadm, htr, hlay, hok, harity, hcanon, -, hTransfer, hKept⟩ :=
    cellsGrounded_witness_outcomes_shapeT V (.ofV3 w) hroleSome hnoTrap
  obtain ⟨hTier1, hSafety⟩ := cells_shipped_tier1_of_trailer_transferS w.ce w.trailerOk hok harity
    hcanon hTransfer
  have hTier2 : Tier2 (cellsGroundedClaim vg roleTable limits) exe :=
    cells_shipped_tier2_of_trailer_kept w.ce w.trailerOk hTransfer hKept
  exact ⟨w.envBytes, w.lib.input.kernel.acc, w.ce, hadm, cellsGroundedParityFacts_of_witness w,
    layoutIs_cells_trailer hlay w.ce w.trailerOk, htr, hSafety, hTier1, hTier2⟩

/-- Shared Mode-`0x03`/Mode-`0x04` unconditional shipped-ELF soundness core over
`PlainWitnessCore`. -/
private theorem cellsGrounded_shipped_of_core (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded}
    (w : PlainWitnessCore exe extEnv? limits ll vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe := by
  obtain ⟨roleTable, hroleSome⟩ := Option.isSome_iff_exists.mp w.claimRoleSome
  obtain ⟨hadm, htr, hlay, hok, harity, hcanon, -, hTransfer, hKept⟩ :=
    cellsGrounded_witness_outcomes_unconditional V w hroleSome
  obtain ⟨hTier1, hSafety⟩ := cells_shipped_tier1_of_trailer_transferS w.ce w.trailerOk hok harity
    hcanon hTransfer
  have hTier2 : Tier2 (cellsGroundedClaim vg roleTable limits) exe :=
    cells_shipped_tier2_of_trailer_kept w.ce w.trailerOk hTransfer hKept
  exact ⟨roleTable, w.envBytes, w.lib.input.kernel.acc, w.ce, hroleSome, w.envPin, hadm,
    cellsGroundedParityFacts_of_core w, layoutIs_cells_trailer hlay w.ce w.trailerOk, htr,
    hSafety, hTier1, hTier2⟩

/-- **Unconditional Mode `0x03` shipped-ELF soundness with external-closure pinning (`R72`)**:
directly from `verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg`, extracts the
verified `roleTable`, pins `envBytes = b` whenever an external closure `extEnv? = some b` is
supplied, and delivers `Admits`, `CellsGroundedParityFacts`, `LayoutIs claim exe`,
`CellsTrailedFacts`, `CellsCoreSafety claim exe`, arbitrary-size `CellsFileTier1`, and full
`Tier2 claim exe` (`SysAllowed ∧ ¬ Unspecified ∧ Kept`) on the shipped `.ix.cert` file `exe`. -/
theorem cellsGrounded_shipped_sound_unconditional_extEnv (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded}
    (h : verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe := by
  obtain ⟨w⟩ := verifyCellsExeBytesGrounded_parts h
  exact cellsGrounded_shipped_of_core V (.ofV3 w)

/-- **Unconditional Mode `0x03` shipped-ELF soundness (scalar OR array-using, ZERO `hscalar`,
ZERO `hnoTrap`, ZERO `hroleSome`)**: directly from `verifyCellsExeBytesGrounded exe extEnv? extEq?
limits ll = .ok vg`, extracts the verified `roleTable` and delivers `Admits`,
`CellsGroundedParityFacts`, `LayoutIs claim exe`, `CellsTrailedFacts`, `CellsCoreSafety claim exe`,
arbitrary-size `CellsFileTier1`, and full `Tier2 claim exe` (`SysAllowed ∧ ¬ Unspecified ∧ Kept`)
on the shipped `.ix.cert` file `exe` (preserving the pinned return tuple consumed by
`IxCCArgument.V10ExeArgument`; see `cellsGrounded_shipped_sound_unconditional_extEnv` for the
explicit `∀ b, extEnv? = some b → envBytes = b` pinning conjunct). Closes `R7-ixcc-deep-2` and
`R16`. -/
theorem cellsGrounded_shipped_sound_unconditional (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded}
    (h : verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      vg.claim.roleTable = some roleTable ∧
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe := by
  obtain ⟨roleTable, envBytes, acc, ce, hrt, -, hrest⟩ :=
    cellsGrounded_shipped_sound_unconditional_extEnv V h
  exact ⟨roleTable, envBytes, acc, ce, hrt, hrest⟩

/-- **Unconditional Mode `0x03` shipped-ELF soundness with open extern table**: direct
refinement corollary on `verifyCellsExeBytesGroundedWithExterns` (with explicit `extEnv?` pinning). -/
theorem cellsGroundedWithExterns_shipped_sound_unconditional (V : Type u) [Ix.Kernel.SetTheory V]
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGrounded}
    (h : verifyCellsExeBytesGroundedWithExterns externTable extractAddrNames
      exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      let claim := cellsGroundedClaim vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFacts.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe :=
  cellsGrounded_shipped_sound_unconditional_extEnv V
    (verifyCellsExeBytesGroundedWithExterns_refines h)

/-! ## Section 3: Mode `0x04` (`IsaTarget` + Feature Mask) Plain-Argv End-to-End Soundness -/

/-- Canonical public `Claim` assembled from an accepted `VerifiedCellsExeGroundedV4`, role table,
and kernel limits (definitionally equal to `cellsGroundedClaim vg.toV3 roleTable limits`). -/
def cellsGroundedClaimV4 (vg : VerifiedCellsExeGroundedV4) (roleTable : Ixon.Address)
    (limits : Ix.Kernel.Admission.Limits) : Claim :=
  cellsGroundedClaim vg.toV3 roleTable limits

/-- **Mode `0x04` verifier parity, policy, seed-closure, canonical-relevance, and `DefAsserts`
facts** discharged directly by `verifyCellsExeBytesGroundedV4` (definitionally equal to
`CellsGroundedParityFacts` on `vg.toV3`). -/
def CellsGroundedParityFactsV4 (claim : Claim) (acc : Src.KernelFront.Accepted)
    (vg : VerifiedCellsExeGroundedV4) (limits : Ix.Kernel.Admission.Limits)
    (ll : Rt.Rc.Array.ListLayout) : Prop :=
  CellsGroundedParityFacts.{u} claim acc vg.toV3 limits ll

/-- **Unconditional Mode `0x04` plain-argv shipped-ELF soundness (`verifyCellsExeBytesGroundedV4`,
scalar OR array-using, ZERO `hscalar`, ZERO `hnoTrap`, ZERO `hroleSome`)**: directly from
`verifyCellsExeBytesGroundedV4 exe extEnv? extEq? limits ll = .ok vg`, extracts the verified
`roleTable`, pins `envBytes = b` whenever an external closure `extEnv? = some b` is supplied,
certifies all three Mode `0x04` ISA gates (`vg.isaTarget.allowsFeatures vg.requiredFeatures`,
exact `programFeatures` match, and `(requiredIsaOf vg.art.backend.program).within vg.isaTarget`),
and delivers `Admits`, `CellsGroundedParityFactsV4`, `LayoutIs claim exe`, `CellsTrailedFacts`,
`CellsCoreSafety claim exe`, arbitrary-size `CellsFileTier1`, and full `Tier2 claim exe`
(`SysAllowed ∧ ¬ Unspecified ∧ Kept`) on the shipped `.ix.cert` file `exe`. -/
theorem cellsGroundedV4_shipped_sound_unconditional (V : Type u) [Ix.Kernel.SetTheory V]
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedV4}
    (h : verifyCellsExeBytesGroundedV4 exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      vg.isaTarget.allowsFeatures vg.requiredFeatures = true ∧
      Xv.Select.IsaTarget.programFeatures vg.art.backend.program = vg.requiredFeatures ∧
      (requiredIsaOf vg.art.backend.program).within vg.isaTarget = true ∧
      let claim := cellsGroundedClaimV4 vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFactsV4.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe := by
  obtain ⟨w⟩ := verifyCellsExeBytesGroundedV4_parts h
  obtain ⟨roleTable, envBytes, acc, ce, hrt, hpin, hadm, hpar, hlay, htr, hsafe, h1, h2⟩ :=
    cellsGrounded_shipped_of_core V (.ofV4 w)
  exact ⟨roleTable, envBytes, acc, ce, hrt, hpin, w.isaAllowsFeats, w.actualFeatsEq,
    w.requiredIsaWithin, hadm, hpar, hlay, htr, hsafe, h1, h2⟩

/-- **Unconditional Mode `0x04` plain-argv shipped-ELF soundness with open extern table**:
direct refinement corollary on `verifyCellsExeBytesGroundedV4WithExterns`. -/
theorem cellsGroundedV4WithExterns_shipped_sound_unconditional (V : Type u) [Ix.Kernel.SetTheory V]
    {externTable : X86.ExternTable}
    {extractAddrNames : Ixon.V3.Env → Std.HashMap Ixon.Address (List String)}
    {exe : ByteArray} {extEnv? extEq? : Option ByteArray}
    {limits : Ix.Kernel.Admission.Limits} {ll : Rt.Rc.Array.ListLayout}
    {vg : VerifiedCellsExeGroundedV4}
    (h : verifyCellsExeBytesGroundedV4WithExterns externTable extractAddrNames
      exe extEnv? extEq? limits ll = .ok vg) :
    ∃ (roleTable : Ixon.Address) (envBytes : ByteArray) (acc : Src.KernelFront.Accepted)
      (ce : X86.Exe.Cells.Certified vg.input),
      vg.claim.roleTable = some roleTable ∧
      (∀ b, extEnv? = some b → envBytes = b) ∧
      vg.isaTarget.allowsFeatures vg.requiredFeatures = true ∧
      Xv.Select.IsaTarget.programFeatures vg.art.backend.program = vg.requiredFeatures ∧
      (requiredIsaOf vg.art.backend.program).within vg.isaTarget = true ∧
      let claim := cellsGroundedClaimV4 vg roleTable limits
      Admits.{u} claim envBytes acc ∧
      CellsGroundedParityFactsV4.{u} claim acc vg limits ll ∧
      LayoutIs claim exe ∧
      CellsTrailedFacts claim vg.input exe ∧
      CellsCoreSafety claim exe ∧
      CellsFileTier1.{u} claim acc (fileBase + ce.checked.plan.placement.dataOffset) exe ∧
      Tier2 claim exe :=
  cellsGroundedV4_shipped_sound_unconditional V
    (verifyCellsExeBytesGroundedV4WithExterns_refines h)

/-! ## Section 4: Formal Sub-Predicate Inhabitation Witnesses (Mode `0x03` & Mode `0x04`)

These kernel-checked witnesses inhabit the payload/claim codecs, Mode `0x04` ISA/feature gates,
external closure pinning, Mode `0x03`/`0x04` wire disjointness, built-in `ExternTable` refinement
equivalence, and fail-closed rejection paths of `verifyCellsExeBytesGrounded{,V4}{,WithExterns}`.
They do **not** construct an in-kernel positive `verifyCellsExeBytesGrounded{,V4} exe ... = .ok vg`
acceptance witness on a complete compiled ELF binary; full positive end-to-end acceptance of
compiled Mode `0x03` and Mode `0x04` ELF executables is exercised at runtime in
`IxCCTests/Pipeline/Compiler.lean` (`failClosedMode03`). -/

section NonVacuity

private def nvRoleTable : Ixon.Address := Ixon.Address.replicate 0x11

private def nvClaim : CompileClaim := {
  env := Ixon.Address.replicate 0x22
  roleTable := some nvRoleTable
  target := Ixon.Address.replicate 0x33
  policy := cellsGroundedPolicy
  abiArity := 1
  elfHash := Ixon.Address.replicate 0x44
}

private def nvEnvBytes : ByteArray := ByteArray.mk #[0xE5, 0x01, 0x02]

private def nvPayloadV3 : CellsGroundedPayload := {
  isOpt := true
  isaV3 := false
  isStdin := false
  stack := 65536
  region := 1048576
  rootNames := ["main"]
  claimBytes := nvClaim.toClaimBytes
  certBytes := ByteArray.mk #[0x04]
  envBytes := nvEnvBytes
  eqBytes := ByteArray.mk #[0x01]
  shapeBytes := ByteArray.mk #[0x02]
}

private def nvAvx512Blob : X86.ExternBlob := {
  symbolName := "nv_avx512_leaf"
  codeHead := 0xC3
  codeTail := []
  retOffset := 0
  abi := {
    regArity := 1
    argRegMask := 1
    stackParamWords := 0
    retRegs := 1
    maxStackBytes := 0
    isaFeatureMask := X86.isaMaskAvx512Ntt
    ctRequired := false
  }
  codeHash64 := List.replicate 64 0xAA
}

private def nvAvx512Program : X86.Program := {
  blocks := #[{ instructions := #[], terminator := .externBlob nvAvx512Blob }]
  entry := 0
}

private def nvPayloadV4 : CellsGroundedPayloadV4 := {
  isOpt := true
  isaTarget := .avx512
  requiredFeatures := Xv.Select.IsaTarget.programFeatures nvAvx512Program
  isStdin := false
  stack := 65536
  region := 1048576
  rootNames := ["main"]
  claimBytes := nvClaim.toClaimBytes
  certBytes := ByteArray.mk #[0x04]
  envBytes := nvEnvBytes
  eqBytes := ByteArray.mk #[0x01]
  shapeBytes := ByteArray.mk #[0x02]
}

private def nvUnverifiedExternTable : X86.ExternTable :=
  ⟨#[{ blob := nvAvx512Blob, specConstAddr := none, declNames := [], adapterTag := "direct" }]⟩

private theorem nvBuiltIn_isCertified :
    X86.IxMP.CertBlobs.isCertifiedBuiltInTable X86.IxMP.CertBlobs.ixmpBuiltInExternTable = true := by
  unfold X86.IxMP.CertBlobs.isCertifiedBuiltInTable X86.IxMP.CertBlobs.isCertifiedBuiltInEntry
  exact Array.all_eq_true.mpr fun i hi => Array.any_eq_true.mpr ⟨i, hi, decide_eq_true rfl⟩

private theorem nvUnverified_notCertified :
    X86.IxMP.CertBlobs.isCertifiedBuiltInTable nvUnverifiedExternTable = false := by
  have hsym : ∀ x ∈ X86.IxMP.CertBlobs.ixmpBuiltInExternTable.entries.toList,
      x.blob.symbolName ≠ nvAvx512Blob.symbolName := by
    decide
  have hnotEntry :
      X86.IxMP.CertBlobs.isCertifiedBuiltInEntry
        { blob := nvAvx512Blob, specConstAddr := none, declNames := [], adapterTag := "direct" } =
        false := by
    unfold X86.IxMP.CertBlobs.isCertifiedBuiltInEntry
    cases h : X86.IxMP.CertBlobs.ixmpBuiltInExternTable.entries.any (fun x =>
        decide (x = { blob := nvAvx512Blob, specConstAddr := none, declNames := [], adapterTag := "direct" })) with
    | false => rfl
    | true =>
      obtain ⟨i, hi, heq⟩ := Array.any_eq_true.mp h
      have hxe := of_decide_eq_true heq
      have hne := hsym X86.IxMP.CertBlobs.ixmpBuiltInExternTable.entries[i]
        (Array.getElem_mem_toList hi)
      exact absurd (congrArg (fun e => e.blob.symbolName) hxe) hne
  unfold X86.IxMP.CertBlobs.isCertifiedBuiltInTable nvUnverifiedExternTable
  simp [hnotEntry]

private theorem nvClaim_wf : nvClaim.WellFormed := by
  unfold CompileClaim.WellFormed nvClaim
  decide

private theorem nvClaim_bytes_lt : nvClaim.toClaimBytes.size < Recheck.Codec.natBound := by
  have h1 : nvClaim.env.hash.size = 64 := nvClaim.env.hash_size
  have h2 : nvRoleTable.hash.size = 64 := nvRoleTable.hash_size
  have h3 : nvClaim.target.hash.size = 64 := nvClaim.target.hash_size
  have h4 : nvClaim.elfHash.hash.size = 64 := nvClaim.elfHash.hash_size
  have h5 : CompileClaim.validatorHeader.size = 4 := rfl
  have h6 : (CompileClaim.n0Bytes 1).size = 1 := rfl
  have h7 : (Ixon.u8Bytes 1).size = 1 := rfl
  have h8 : (Ixon.u8Bytes CompilePolicy.plainRc.toUInt8).size = 1 := rfl
  have hsz : nvClaim.toClaimBytes.size = 263 := by
    unfold CompileClaim.toClaimBytes CompileClaim.toPayloadBytes CompileClaim.optAddrBytes
    change (CompileClaim.validatorHeader ++
        (nvClaim.env.hash ++ (Ixon.u8Bytes 1 ++ nvRoleTable.hash) ++
          nvClaim.target.hash ++ Ixon.u8Bytes CompilePolicy.plainRc.toUInt8 ++
          CompileClaim.n0Bytes 1 ++ nvClaim.elfHash.hash)).size = 263
    simp only [ByteArray.size_append, h1, h2, h3, h4, h5, h6, h7, h8]
  rw [hsz]
  decide

private theorem nvPayloadV3_wf : nvPayloadV3.WellFormed := by
  refine ⟨by decide, by decide, by decide, ?_, nvClaim_bytes_lt, by decide, by decide,
    by decide, by decide⟩
  intro s hs
  simp only [nvPayloadV3, List.mem_singleton] at hs
  subst hs
  decide

private theorem nvPayloadV4_wf : nvPayloadV4.WellFormed := by
  refine ⟨by decide, by decide, by decide, ?_, nvClaim_bytes_lt, by decide, by decide,
    by decide, by decide⟩
  intro s hs
  simp only [nvPayloadV4, List.mem_singleton] at hs
  subst hs
  decide

private theorem nvDisjoint_v3_v4 :
    (CellsGroundedPayloadV4.decode nvPayloadV3.encode).isOk = false := by
  have hne : List.take CellsGroundedPayloadV4.headerBytes.length nvPayloadV3.encode.data.toList ≠
      CellsGroundedPayloadV4.headerBytes := by
    intro h
    have h8 := congrArg (fun l => l[8]?) h
    simp [nvPayloadV3, CellsGroundedPayload.encode, CellsGroundedPayload.headerBytes,
      CellsGroundedPayloadV4.headerBytes, X86.Exe.Cert.certMagic,
      IxCC.Exe.Cert.modeCellsGrounded, IxCC.Exe.Cert.modeCellsGroundedV4] at h8
  have hstrip : CellsGroundedPayloadV4.stripHeader? nvPayloadV3.encode = none := by
    unfold CellsGroundedPayloadV4.stripHeader?
    exact ite_eq_right (fun h => (hne h).elim)
  unfold CellsGroundedPayloadV4.decode
  rw [hstrip]
  rfl

private theorem nvDisjoint_v4_v3 :
    (CellsGroundedPayload.decode nvPayloadV4.encode).isOk = false := by
  have hne : List.take CellsGroundedPayload.headerBytes.length nvPayloadV4.encode.data.toList ≠
      CellsGroundedPayload.headerBytes := by
    intro h
    have h8 := congrArg (fun l => l[8]?) h
    simp [nvPayloadV4, CellsGroundedPayloadV4.encode, CellsGroundedPayloadV4.headerBytes,
      CellsGroundedPayload.headerBytes, X86.Exe.Cert.certMagic,
      IxCC.Exe.Cert.modeCellsGrounded, IxCC.Exe.Cert.modeCellsGroundedV4] at h8
  have hstrip : CellsGroundedPayload.stripHeader? nvPayloadV4.encode = none := by
    unfold CellsGroundedPayload.stripHeader?
    exact ite_eq_right (fun h => (hne h).elim)
  unfold CellsGroundedPayload.decode
  rw [hstrip]
  rfl

/-- **Formal Mode `0x03` verifier sub-predicate inhabitation witness** (component/codec/gate
non-vacuity): concretely inhabits the Mode `0x03` plain-argv payload codec (`decode`/`encode`),
`CompileClaim` round-trip / well-formedness / `plainRc` / `roleTable.isSome`,
`resolveCellsEnvBytes` pinning (and mismatch rejection), Mode `0x03`/`0x04` wire disjointness,
built-in `ExternTable` refinement equivalence on `verifyCellsExeBytesGroundedWithExterns`, and
fail-closed rejection of empty ELF bytes and unverified external `.ixffi` tables.
Does not exhibit an in-kernel `∃ exe vg, verifyCellsExeBytesGrounded exe ... = .ok vg` full ELF
acceptance witness (full positive Mode `0x03` ELF acceptance is tested at runtime by
`IxCCTests.Pipeline.Compiler.failClosedMode03`). -/
theorem cellsGroundedV3_nonvacuity_witness :
    CellsGroundedPayload.decode nvPayloadV3.encode = .ok nvPayloadV3 ∧
    nvPayloadV3.isStdin = false ∧
    CompileClaim.ofClaimBytes nvPayloadV3.claimBytes = some nvClaim ∧
    nvClaim.checkWellFormed = true ∧
    nvClaim.policy = cellsGroundedPolicy ∧
    nvClaim.roleTable = some nvRoleTable ∧
    resolveCellsEnvBytes nvPayloadV3 (some nvEnvBytes) = .ok nvEnvBytes ∧
    resolveCellsEnvBytes nvPayloadV3 none = .ok nvEnvBytes ∧
    (resolveCellsEnvBytes nvPayloadV3 (some (ByteArray.mk #[0x00]))).isOk = false ∧
    (CellsGroundedPayloadV4.decode nvPayloadV3.encode).isOk = false ∧
    (∀ (f : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
        (exe : ByteArray) (extEnv? extEq? : Option ByteArray)
        (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout),
      verifyCellsExeBytesGroundedWithExterns X86.IxMP.CertBlobs.ixmpBuiltInExternTable f
        exe extEnv? extEq? limits ll =
        verifyCellsExeBytesGrounded exe extEnv? extEq? limits ll) ∧
    (verifyCellsExeBytesGrounded ByteArray.empty none none
      Src.KernelFront.defaultLimits {}).isOk = false ∧
    (∀ (f : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
        (exe : ByteArray) (extEnv? extEq? : Option ByteArray)
        (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout),
      (verifyCellsExeBytesGroundedWithExterns nvUnverifiedExternTable f
        exe extEnv? extEq? limits ll).isOk = false) := by
  refine ⟨CellsGroundedPayload.decode_encode nvPayloadV3 nvPayloadV3_wf, rfl,
    CompileClaim.ofClaimBytes_toClaimBytes nvClaim_wf, by decide, rfl, rfl,
    rfl, rfl, by decide, nvDisjoint_v3_v4,
    fun f exe extEnv? extEq? limits ll =>
      IxCC.Exe.Cert.verifyCellsExeBytesGroundedWithExterns_eq_of_builtIn
        nvBuiltIn_isCertified f exe extEnv? extEq? limits ll,
    by decide,
    fun f exe extEnv? extEq? limits ll =>
      IxCC.Exe.Cert.verifyCellsExeBytesGroundedWithExterns_err_of_unverified
        rfl nvUnverified_notCertified f exe extEnv? extEq? limits ll⟩

/-- **Formal Mode `0x04` verifier sub-predicate inhabitation witness** (component/codec/gate
non-vacuity): concretely inhabits the Mode `0x04` plain-argv payload codec (`decode`/`encode`),
non-trivial AVX-512 feature bitmask and all three ISA gates (`isaTarget.allowsFeatures`, exact
`programFeatures`, `requiredIsaOf.within`) alongside negative ISA-escalation controls (`.modern`
rejects the AVX-512 feature mask and program), `CompileClaim` + `roleTable` +
`resolveCellsEnvBytes` pinning via `toV3View`, Mode `0x04`/`0x03` wire disjointness, built-in
`ExternTable` refinement equivalence on `verifyCellsExeBytesGroundedV4WithExterns`, and
fail-closed rejection of empty ELF bytes and unverified external `.ixffi` tables.
Does not exhibit an in-kernel `∃ exe vg, verifyCellsExeBytesGroundedV4 exe ... = .ok vg` full ELF
acceptance witness (full positive Mode `0x04` ELF acceptance is tested at runtime by
`IxCCTests.Pipeline.Compiler.failClosedMode03`). -/
theorem cellsGroundedV4_nonvacuity_witness :
    CellsGroundedPayloadV4.decode nvPayloadV4.encode = .ok nvPayloadV4 ∧
    nvPayloadV4.isStdin = false ∧
    nvPayloadV4.isaTarget = .avx512 ∧
    nvPayloadV4.requiredFeatures ≠ 0 ∧
    nvPayloadV4.isaTarget.allowsFeatures nvPayloadV4.requiredFeatures = true ∧
    Xv.Select.IsaTarget.programFeatures nvAvx512Program = nvPayloadV4.requiredFeatures ∧
    (requiredIsaOf nvAvx512Program).within nvPayloadV4.isaTarget = true ∧
    Xv.Select.IsaTarget.modern.allowsFeatures nvPayloadV4.requiredFeatures = false ∧
    (requiredIsaOf nvAvx512Program).within .modern = false ∧
    CompileClaim.ofClaimBytes nvPayloadV4.claimBytes = some nvClaim ∧
    nvClaim.checkWellFormed = true ∧
    nvClaim.policy = cellsGroundedPolicy ∧
    nvClaim.roleTable = some nvRoleTable ∧
    resolveCellsEnvBytes nvPayloadV4.toV3View (some nvEnvBytes) = .ok nvEnvBytes ∧
    resolveCellsEnvBytes nvPayloadV4.toV3View none = .ok nvEnvBytes ∧
    (resolveCellsEnvBytes nvPayloadV4.toV3View (some (ByteArray.mk #[0x00]))).isOk = false ∧
    (CellsGroundedPayload.decode nvPayloadV4.encode).isOk = false ∧
    (∀ (f : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
        (exe : ByteArray) (extEnv? extEq? : Option ByteArray)
        (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout),
      verifyCellsExeBytesGroundedV4WithExterns X86.IxMP.CertBlobs.ixmpBuiltInExternTable f
        exe extEnv? extEq? limits ll =
        verifyCellsExeBytesGroundedV4 exe extEnv? extEq? limits ll) ∧
    (verifyCellsExeBytesGroundedV4 ByteArray.empty none none
      Src.KernelFront.defaultLimits {}).isOk = false ∧
    (∀ (f : Ixon.V3.Env → Std.HashMap Ixon.Address (List String))
        (exe : ByteArray) (extEnv? extEq? : Option ByteArray)
        (limits : Ix.Kernel.Admission.Limits) (ll : Rt.Rc.Array.ListLayout),
      (verifyCellsExeBytesGroundedV4WithExterns nvUnverifiedExternTable f
        exe extEnv? extEq? limits ll).isOk = false) := by
  refine ⟨CellsGroundedPayloadV4.decode_encode nvPayloadV4 nvPayloadV4_wf, rfl, rfl,
    by decide, by decide, rfl, by decide, by decide, by decide,
    CompileClaim.ofClaimBytes_toClaimBytes nvClaim_wf, by decide, rfl, rfl,
    rfl, rfl, by decide, nvDisjoint_v4_v3,
    fun f exe extEnv? extEq? limits ll =>
      IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns_eq_of_builtIn
        nvBuiltIn_isCertified f exe extEnv? extEq? limits ll,
    by decide,
    fun f exe extEnv? extEq? limits ll =>
      IxCC.Exe.Cert.verifyCellsExeBytesGroundedV4WithExterns_err_of_unverified
        rfl nvUnverified_notCertified f exe extEnv? extEq? limits ll⟩

end NonVacuity

end IxCC.Correct
