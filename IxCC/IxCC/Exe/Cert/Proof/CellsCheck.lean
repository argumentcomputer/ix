import IxCC.Exe.Cert.CellsCheck
import IxCC.Recheck.Rc.Proof.CellsReplaySound
import IxCC.Cfg.Rc.Proof.Array.CellsLibrarySim

/-! # End-to-End Soundness of `IxCC.Exe.Cert.CellsCheck`

Connects the standalone counted-cells certified-ELF verifiers (`verifyCellsExeBytes`,
`verifyCellsOptExeBytes`, `verifyCellsTrailedExeBytes`, `verifyCellsOptTrailedExeBytes`) to:

1. Canonical certificate decoding (`decodeCells` / `decodeCellsOpt` + `ofBytes_eq`), replay
   (`runCells` / `runOptCells`), first-root executable input construction (`exeInput`), and
   `X86.Exe.Cells.writeChecked` byte equality (`verifyCells*_parts`).
2. `CellsReplaySound.runCells_exeInput_showsBig` / `runOptCells_exeInput_showsBig` and
   `CellsLibrarySim.cellsEntriesCover_of_admission`, proving `PlainShowsBig ∧ PlainExeOutcomeBig`
   directly on the verified `exeBytes` — parameterized by `NatLibEqns` (for arbitrary `Nat`
   library entries) or unconditionally for `E = []` (`_of_nil`).
3. Hardened `.ix.cert` trailer invariants (`X86.Exe.Cert.checkTrailer`) for the trailed-image
   verifiers. -/

set_option autoImplicit false

namespace IxCC.Exe.Cert

open IxCC.Recheck
open IxCC.Recheck.RcReplay
open IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.X86.Exe (fileBase)
open IxCC.X86.Exe.Process (Sys ArgsOk Loaded Trace linkedOf)
open IxCC.X86.Exe.Plain (PlainShowsBig)
open IxCC.X86.Exe.Cells (Certified)

private theorem cellsCheck_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem cellsCheck_mapError_ok {ε₁ ε₂ α : Type} {f : ε₁ → ε₂} {x : Except ε₁ α} {a : α}
    (h : x.mapError f = .ok a) : x = .ok a := by
  cases x with
  | error _ => cases h
  | ok _ => cases h; rfl

/-- Discharge `CellsReplayEntriesCover` from `NatLibEqns` via
`CellsLibrarySim.cellsEntriesCover_of_admission`. -/
theorem cellsReplayEntriesCover_of_natLibEqns {cfg : Config} {ll : ListLayout} {a : CellsArtifact}
    {i : Nat} (heq : NatLibEqns a.fir a.slow) :
    CellsReplayEntriesCover cfg ll a i :=
  fun adm => cellsEntriesCover_of_admission adm heq _ _

/-! ## Parts extraction -/

/-- Unpack an accepted `verifyCellsExeBytes` run into its canonical certificate decode, replay
acceptance, executable input, and `X86.Exe.Cells.Certified` witness matching `exeBytes`. -/
theorem verifyCellsExeBytes_parts {cfg : Config} {P : Src.Program} {E : List NatLib.Entry}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {layout : X86.Exe.Layout}
    {certBytes exeBytes : ByteArray} {ll : ListLayout} {v : CellsVerified}
    (h : verifyCellsExeBytes cfg P E nUser diags layout certBytes exeBytes ll = .ok v) :
    decodeCells certBytes = .ok v.cert ∧
    encodeCells v.cert = certBytes ∧
    runCells cfg P v.cert E nUser diags ll = .ok v.art ∧
    v.art.exeInput layout = .ok v.input ∧
    ∃ ce : Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧ ce.checked.bytes = exeBytes := by
  unfold verifyCellsExeBytes at h
  obtain ⟨cert, hdec, h⟩ := cellsCheck_bind_ok h
  obtain ⟨art, hrun, h⟩ := cellsCheck_bind_ok h
  obtain ⟨input, hinp, h⟩ := cellsCheck_bind_ok h
  obtain ⟨ce, hceM, h⟩ := cellsCheck_bind_ok h
  have hce := cellsCheck_mapError_ok hceM
  cases hcmp : (ce.checked.bytes == exeBytes) with
  | false =>
    simp only [hcmp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h
  | true =>
    simp only [hcmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hdec, CellsCert.ofBytes_eq hdec, hrun, hinp, ce, hce, beq_iff_eq.mp hcmp⟩

/-- Unpack an accepted `verifyCellsOptExeBytes` run into its canonical certificate decode, replay
acceptance, executable input, and `X86.Exe.Cells.Certified` witness matching `exeBytes`. -/
theorem verifyCellsOptExeBytes_parts {cfg : Config} {P : Src.Program} {E : List NatLib.Entry}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {layout : X86.Exe.Layout}
    {certBytes exeBytes : ByteArray} {ll : ListLayout} {v : CellsOptVerified}
    (h : verifyCellsOptExeBytes cfg P E nUser diags layout certBytes exeBytes ll = .ok v) :
    decodeCellsOpt certBytes = .ok v.cert ∧
    encodeCellsOpt v.cert = certBytes ∧
    runOptCells cfg P v.cert E nUser diags ll = .ok v.art ∧
    v.art.exeInput layout = .ok v.input ∧
    ∃ ce : Certified v.input,
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧ ce.checked.bytes = exeBytes := by
  unfold verifyCellsOptExeBytes at h
  obtain ⟨cert, hdec, h⟩ := cellsCheck_bind_ok h
  obtain ⟨art, hrun, h⟩ := cellsCheck_bind_ok h
  obtain ⟨input, hinp, h⟩ := cellsCheck_bind_ok h
  obtain ⟨ce, hceM, h⟩ := cellsCheck_bind_ok h
  have hce := cellsCheck_mapError_ok hceM
  cases hcmp : (ce.checked.bytes == exeBytes) with
  | false =>
    simp only [hcmp, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h
  | true =>
    simp only [hcmp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨hdec, CellsOptCert.ofBytes_eq hdec, hrun, hinp, ce, hce, beq_iff_eq.mp hcmp⟩

/-- Unpack an accepted `verifyCellsTrailedExeBytes` run into its extracted payload, canonical
certificate decode, replay acceptance, `Certified` core, and exact `.ix.cert` trailer check. -/
theorem verifyCellsTrailedExeBytes_parts {cfg : Config} {P : Src.Program} {E : List NatLib.Entry}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {layout : X86.Exe.Layout}
    {imageBytes : ByteArray} {ll : ListLayout} {v : CellsVerified}
    (h : verifyCellsTrailedExeBytes cfg P E nUser diags layout imageBytes ll = .ok v) :
    ∃ coreSz certBytes,
      X86.Exe.Cert.extractTrailer imageBytes = .ok (coreSz, certBytes) ∧
      decodeCells certBytes = .ok v.cert ∧
      encodeCells v.cert = certBytes ∧
      runCells cfg P v.cert E nUser diags ll = .ok v.art ∧
      v.art.exeInput layout = .ok v.input ∧
      ∃ ce : Certified v.input,
        X86.Exe.Cells.writeChecked v.input = .ok ce ∧
        X86.Exe.Cert.checkTrailer ce.checked.bytes certBytes imageBytes = true := by
  unfold verifyCellsTrailedExeBytes at h
  obtain ⟨⟨coreSz, certBytes⟩, hextM, h⟩ := cellsCheck_bind_ok h
  have hext := cellsCheck_mapError_ok hextM
  obtain ⟨cert, hdec, h⟩ := cellsCheck_bind_ok h
  obtain ⟨art, hrun, h⟩ := cellsCheck_bind_ok h
  obtain ⟨input, hinp, h⟩ := cellsCheck_bind_ok h
  obtain ⟨ce, hceM, h⟩ := cellsCheck_bind_ok h
  have hce := cellsCheck_mapError_ok hceM
  cases hchk : X86.Exe.Cert.checkTrailer ce.checked.bytes certBytes imageBytes with
  | false =>
    simp only [hchk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h
  | true =>
    simp only [hchk, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨coreSz, certBytes, hext, hdec, CellsCert.ofBytes_eq hdec, hrun, hinp, ce, hce, hchk⟩

/-- Unpack an accepted `verifyCellsOptTrailedExeBytes` run into its extracted payload, canonical
certificate decode, replay acceptance, `Certified` core, and exact `.ix.cert` trailer check. -/
theorem verifyCellsOptTrailedExeBytes_parts {cfg : Config} {P : Src.Program}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {layout : X86.Exe.Layout} {imageBytes : ByteArray} {ll : ListLayout} {v : CellsOptVerified}
    (h : verifyCellsOptTrailedExeBytes cfg P E nUser diags layout imageBytes ll = .ok v) :
    ∃ coreSz certBytes,
      X86.Exe.Cert.extractTrailer imageBytes = .ok (coreSz, certBytes) ∧
      decodeCellsOpt certBytes = .ok v.cert ∧
      encodeCellsOpt v.cert = certBytes ∧
      runOptCells cfg P v.cert E nUser diags ll = .ok v.art ∧
      v.art.exeInput layout = .ok v.input ∧
      ∃ ce : Certified v.input,
        X86.Exe.Cells.writeChecked v.input = .ok ce ∧
        X86.Exe.Cert.checkTrailer ce.checked.bytes certBytes imageBytes = true := by
  unfold verifyCellsOptTrailedExeBytes at h
  obtain ⟨⟨coreSz, certBytes⟩, hextM, h⟩ := cellsCheck_bind_ok h
  have hext := cellsCheck_mapError_ok hextM
  obtain ⟨cert, hdec, h⟩ := cellsCheck_bind_ok h
  obtain ⟨art, hrun, h⟩ := cellsCheck_bind_ok h
  obtain ⟨input, hinp, h⟩ := cellsCheck_bind_ok h
  obtain ⟨ce, hceM, h⟩ := cellsCheck_bind_ok h
  have hce := cellsCheck_mapError_ok hceM
  cases hchk : X86.Exe.Cert.checkTrailer ce.checked.bytes certBytes imageBytes with
  | false =>
    simp only [hchk, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at h
    cases h
  | true =>
    simp only [hchk, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨coreSz, certBytes, hext, hdec, CellsOptCert.ofBytes_eq hdec, hrun, hinp, ce, hce, hchk⟩

/-! ## End-to-end ELF-bytes soundness of `verifyCellsExeBytes` and `verifyCellsOptExeBytes` -/

/-- **Soundness of `verifyCellsExeBytes`**, parameterized by `CellsReplayEntriesCover`: every trace
of the verified `exeBytes` satisfies `PlainShowsBig` and `PlainExeOutcomeBig`. -/
theorem verifyCellsExeBytes_sound_of_entries {cfg : Config} {P : Src.Program}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {layout : X86.Exe.Layout} {certBytes exeBytes : ByteArray} {ll : ListLayout}
    {v : CellsVerified}
    (h : verifyCellsExeBytes cfg P E nUser diags layout certBytes exeBytes ll = .ok v)
    (entries : CellsReplayEntriesCover cfg ll v.art 0)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns)) :
    ∃ (r : Root) (ce : Certified v.input),
      v.art.roots.head? = some r ∧
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s₀ : X86.ByteEval.State}, Loaded ce.checked args s₀ →
      ∀ {σ : List Sys}, Trace exeBytes s₀ σ →
        PlainShowsBig
          (linkedOf v.input.object
            [{ symbol := v.input.root, params := v.input.arity, ty := r.ty }])
          ce.checked.plan.placement.textSize v.input.arity
          v.input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty)
          v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨-, -, hrun, hinp, ce, hce, hbytes⟩ := verifyCellsExeBytes_parts h
  obtain ⟨r, hhead, -, -, -, -, -, -⟩ := cellsArtifact_exeInput_parts hinp
  refine ⟨r, ce, hhead, hce, hbytes, fun {_args} hargs {s₀} hload {σ} hσ => ?_⟩
  have hσ' : Trace ce.checked.bytes s₀ σ := hbytes.symm ▸ hσ
  obtain ⟨r', hhead', hshows, hout⟩ :=
    runCells_exeInput_showsBig hrun hinp ce entries hnotLib0 hcov hargs hload hσ'
  have hr : r' = r := Option.some.inj (hhead'.symm.trans hhead)
  subst hr
  exact ⟨hshows, hout⟩

/-- **Soundness of `verifyCellsExeBytes` with `Nat` library equations (`NatLibEqns`)**: discharges
`CellsReplayEntriesCover` directly via `CellsLibrarySim.cellsEntriesCover_of_admission`. -/
theorem verifyCellsExeBytes_sound {cfg : Config} {P : Src.Program} {E : List NatLib.Entry}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {layout : X86.Exe.Layout}
    {certBytes exeBytes : ByteArray} {ll : ListLayout} {v : CellsVerified}
    (h : verifyCellsExeBytes cfg P E nUser diags layout certBytes exeBytes ll = .ok v)
    (heq : NatLibEqns v.art.fir v.art.slow)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns)) :
    ∃ (r : Root) (ce : Certified v.input),
      v.art.roots.head? = some r ∧
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s₀ : X86.ByteEval.State}, Loaded ce.checked args s₀ →
      ∀ {σ : List Sys}, Trace exeBytes s₀ σ →
        PlainShowsBig
          (linkedOf v.input.object
            [{ symbol := v.input.root, params := v.input.arity, ty := r.ty }])
          ce.checked.plan.placement.textSize v.input.arity
          v.input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty)
          v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  verifyCellsExeBytes_sound_of_entries h (cellsReplayEntriesCover_of_natLibEqns heq) hnotLib0 hcov

/-- **Unconditional soundness of `verifyCellsExeBytes`** when `E = []` (no slow `Nat` library
entries). -/
theorem verifyCellsExeBytes_sound_of_nil {cfg : Config} {P : Src.Program} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {layout : X86.Exe.Layout}
    {certBytes exeBytes : ByteArray} {ll : ListLayout} {v : CellsVerified}
    (h : verifyCellsExeBytes cfg P [] nUser diags layout certBytes exeBytes ll = .ok v)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert (0, ns)) :
    ∃ (r : Root) (ce : Certified v.input),
      v.art.roots.head? = some r ∧
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s₀ : X86.ByteEval.State}, Loaded ce.checked args s₀ →
      ∀ {σ : List Sys}, Trace exeBytes s₀ σ →
        PlainShowsBig
          (linkedOf v.input.object
            [{ symbol := v.input.root, params := v.input.arity, ty := r.ty }])
          ce.checked.plan.placement.textSize v.input.arity
          v.input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty)
          v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨-, -, hrun, -, -, -, -⟩ := verifyCellsExeBytes_parts h
  have hnone : ∀ op, v.art.slow.entry op = none :=
    runCellsFront_slow_none_of_nil (runCells_parts hrun).frontOk
  exact verifyCellsExeBytes_sound_of_entries h (cellsReplayEntriesCover_of_none hnone)
    (fun _ _ op _ he => by rw [hnone op] at he; cases he) hcov

/-- **Soundness of `verifyCellsOptExeBytes`**, parameterized by `CellsReplayEntriesCover`. -/
theorem verifyCellsOptExeBytes_sound_of_entries {cfg : Config} {P : Src.Program}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {layout : X86.Exe.Layout} {certBytes exeBytes : ByteArray} {ll : ListLayout}
    {v : CellsOptVerified}
    (h : verifyCellsOptExeBytes cfg P E nUser diags layout certBytes exeBytes ll = .ok v)
    (entries : CellsReplayEntriesCover cfg ll v.art 0)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns)) :
    ∃ (r : Root) (ce : Certified v.input),
      v.art.roots.head? = some r ∧
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s₀ : X86.ByteEval.State}, Loaded ce.checked args s₀ →
      ∀ {σ : List Sys}, Trace exeBytes s₀ σ →
        PlainShowsBig
          (linkedOf v.input.object
            [{ symbol := v.input.root, params := v.input.arity, ty := r.ty }])
          ce.checked.plan.placement.textSize v.input.arity
          v.input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty)
          v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨-, -, hrun, hinp, ce, hce, hbytes⟩ := verifyCellsOptExeBytes_parts h
  obtain ⟨r, hhead, -, -, -, -, -, -⟩ := cellsArtifact_exeInput_parts hinp
  refine ⟨r, ce, hhead, hce, hbytes, fun {_args} hargs {s₀} hload {σ} hσ => ?_⟩
  have hσ' : Trace ce.checked.bytes s₀ σ := hbytes.symm ▸ hσ
  obtain ⟨r', hhead', hshows, hout⟩ :=
    runOptCells_exeInput_showsBig hrun hinp ce entries hnotLib0 hcov hargs hload hσ'
  have hr : r' = r := Option.some.inj (hhead'.symm.trans hhead)
  subst hr
  exact ⟨hshows, hout⟩

/-- **Soundness of `verifyCellsOptExeBytes` with `Nat` library equations (`NatLibEqns`)**:
discharges `CellsReplayEntriesCover` directly via `CellsLibrarySim.cellsEntriesCover_of_admission`.
-/
theorem verifyCellsOptExeBytes_sound {cfg : Config} {P : Src.Program} {E : List NatLib.Entry}
    {nUser : Nat} {diags : List (Option Lam.Prim × String)} {layout : X86.Exe.Layout}
    {certBytes exeBytes : ByteArray} {ll : ListLayout} {v : CellsOptVerified}
    (h : verifyCellsOptExeBytes cfg P E nUser diags layout certBytes exeBytes ll = .ok v)
    (heq : NatLibEqns v.art.fir v.art.slow)
    (hnotLib0 : ∀ root, v.art.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, v.art.slow.entry op ≠ some root)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns)) :
    ∃ (r : Root) (ce : Certified v.input),
      v.art.roots.head? = some r ∧
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s₀ : X86.ByteEval.State}, Loaded ce.checked args s₀ →
      ∀ {σ : List Sys}, Trace exeBytes s₀ σ →
        PlainShowsBig
          (linkedOf v.input.object
            [{ symbol := v.input.root, params := v.input.arity, ty := r.ty }])
          ce.checked.plan.placement.textSize v.input.arity
          v.input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty)
          v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ :=
  verifyCellsOptExeBytes_sound_of_entries h
    (cellsReplayEntriesCover_of_natLibEqns heq) hnotLib0 hcov

/-- **Unconditional soundness of `verifyCellsOptExeBytes`** when `E = []` (no slow `Nat` library
entries). -/
theorem verifyCellsOptExeBytes_sound_of_nil {cfg : Config} {P : Src.Program} {nUser : Nat}
    {diags : List (Option Lam.Prim × String)} {layout : X86.Exe.Layout}
    {certBytes exeBytes : ByteArray} {ll : ListLayout} {v : CellsOptVerified}
    (h : verifyCellsOptExeBytes cfg P [] nUser diags layout certBytes exeBytes ll = .ok v)
    (hcov : ∀ ns, ns.length = v.input.arity → v.art.front.Covered v.cert.cells (0, ns)) :
    ∃ (r : Root) (ce : Certified v.input),
      v.art.roots.head? = some r ∧
      X86.Exe.Cells.writeChecked v.input = .ok ce ∧
      ce.checked.bytes = exeBytes ∧
      ∀ {args : List (List Nat)}, ArgsOk args →
      ∀ {s₀ : X86.ByteEval.State}, Loaded ce.checked args s₀ →
      ∀ {σ : List Sys}, Trace exeBytes s₀ σ →
        PlainShowsBig
          (linkedOf v.input.object
            [{ symbol := v.input.root, params := v.input.arity, ty := r.ty }])
          ce.checked.plan.placement.textSize v.input.arity
          v.input.result (fileBase + ce.checked.plan.placement.dataOffset) args σ ∧
        PlainExeOutcomeBig (SrcCellsEval v.art.src v.art.checked v.art.anf.ctors r.ty)
          (SrcCellsGoesWrong v.art.src v.art.checked v.art.anf.ctors r.ty)
          v.input.arity v.input.result
          (fileBase + ce.checked.plan.placement.dataOffset) args σ := by
  obtain ⟨-, -, hrun, -, -, -, -⟩ := verifyCellsOptExeBytes_parts h
  have hnone : ∀ op, v.art.slow.entry op = none :=
    runCellsFront_slow_none_of_nil (runOptCells_parts hrun).frontOk
  exact verifyCellsOptExeBytes_sound_of_entries h (cellsReplayEntriesCover_of_none hnone)
    (fun _ _ op _ he => by rw [hnone op] at he; cases he) hcov

end IxCC.Exe.Cert
