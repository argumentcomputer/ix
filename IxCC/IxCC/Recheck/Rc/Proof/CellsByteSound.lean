import IxCC.Rt.Rc.Proof.LayListCells
import IxCC.Recheck.Rc.Proof.CellsReplaySound
import IxCC.Recheck.Rc.Proof.ByteSound
import IxCC.X86.Exe.CellsBytes.Proof.Spec
import IxCC.Cfg.Rc.Proof.Array.CellsLibrarySim

/-! # End-to-End Standard-Input (`--stdin`) Soundness for Counted Cells (`CellsByteSound`)

Proves end-to-end `Src` → `X86.Exe.CellsBytes.callCellsBytes` behavioural refinement for both
unoptimized (`runCellsBytes`) and optimized + GC-compacted (`runOptCellsBytes`) counted-cells
standard-input executables:

1. **Replay & input decomposition**: `CellsBytesParts`, `runCellsBytes_parts`,
   `CellsOptBytesParts`, `runOptCellsBytes_parts`, `runCellsBytes_roots_eq`,
   `runOptCellsBytes_roots_eq`, `cellsArtifact_exeBytesInput_parts`, and
   `cellsBytes_root0_of_head`.
2. **Front-end byte-array refinement (`src_fir_cells_bytes`)**: composes
   `Src → Lam → Anf → Fir.lowerArr → Own.Plain.FirOpt.runRaw → Cfg.Rc.NatCells.Box.run →
   Own.Plain.plainLowerFir` at arbitrary `srcByteArray?` inputs (both native-array `firByteArr bs`
   and cons-list `firByteList nilInfo consInfo bs`).
3. **Unified `callCellsBytes` lift (`soundCells_bytes_at`, `soundOptCells_bytes_at`)**: shares a
   single two-call simulation lemma `callCellsBytes_of_eval` over `cx_init`, `Bytes.layList`,
   `wrapCellsBytesProgram` (`cellsBytesArrEntry` / `cellsBytesListEntry`), and `Linked.observeBig`,
   instantiated with `Backend.call_sim_exportFor` (unoptimized) and
   `OptReplay.call_sim_export_optStage_gc` + `stubCellsProgram` + `Lir.Gc.compactExports`
   (optimized). -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Sem (Obs Result Behaviour ClockMono Sim behaviour)
open IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Array IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Rt.Proof (ownTables layList_congr_inLir)
open IxCC.Rt.Rc (maxClass)
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.Rt.Rc.Proof (firByteArr wrapCellsBytesProgram_spec wrapCellsBytesProgram_eval_transfer
  unifiedAllocatorReady_empty_toGen cellsBytesArrEntry_sim_fir cellsBytesListEntry_sim_fir)
open IxCC.X86 (Driver Word Memory Linked LinkedAt)
open IxCC.X86.ObjectEval (Lifted call_mono)
open IxCC.Xv.Stacking.Proof (EntryInv mainReps wrapperArgs ArgsFit)
open IxCC.X86.Exe (ResultKind)
open IxCC.X86.Exe.Bytes (layList rootCallWords)
open IxCC.X86.Exe.CellsBytes (callCellsBytes)

/-! ## Section 1: Replay & `exeBytesInput` decomposition -/

private theorem backendCheckSymbols_of_recheck_bytes {es : List Xv.Stacking.Export}
    (hsym : Recheck.checkSymbols es = .ok ()) :
    Backend.checkSymbols es = .ok () := by
  unfold Recheck.checkSymbols at hsym
  unfold Backend.checkSymbols
  split at hsym
  · rename_i hs0
    simp only [Recheck.sharedSymbol?] at hs0
    rw [hs0]; rfl
  · cases hsym

/-- Full witness of an accepted unoptimized `runCellsBytes` replay. -/
structure CellsBytesParts (cfg : Config) (P : Src.Program) (c : CellsCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : ListLayout) (a : CellsArtifact) (prog' : Lir.Program) (entryFn : Lir.FunId) : Prop where
  frontOk : runCellsFront cfg P c E nUser diags ll = .ok a.front
  frontParts : CellsFrontParts cfg P c E nUser diags ll a.front
  wrap : wrapCellsBytesProgram a.front = some (prog', entryFn)
  optLirEq : a.optLir = prog'
  compactLirEq : a.compactLir = prog'
  select : Xv.Select.selectFor cfg.isa prog' = .ok a.xv
  validate : Xv.Validate.run (cellsBytesBackendConfig cfg a.front entryFn c.base).env
    a.xv c.base.alloc = .ok a.xl
  emit : Backend.emit a.xl (cellsBytesBackendConfig cfg a.front entryFn c.base) = .ok a.backend
  apart : Backend.SymbolsApart a.backend

/-- Unpack an accepted `runCellsBytes` replay. -/
theorem runCellsBytes_parts {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a) :
    ∃ prog' entryFn, CellsBytesParts cfg P c E nUser diags ll a prog' entryFn := by
  unfold runCellsBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c E nUser diags ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapCellsBytesProgram f with
    | none => simp [hw] at h
    | some pe =>
      obtain ⟨prog', entryFn⟩ := pe
      simp only [hw] at h
      cases hs : Xv.Select.selectFor cfg.isa prog' with
      | error e => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program (cellsBytesBackendConfig cfg f entryFn c.base).env
            xv c.base.alloc with
        | error e => simp [hv] at h
        | ok u =>
          cases u; simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
          | error e => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (cellsBytesBackendConfig cfg f entryFn c.base) with
            | error e => simp [hl] at h
            | ok triple =>
              obtain ⟨stacked, program, exports⟩ := triple
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols stacked.exports with
              | error e => simp [hsym] at h
              | ok u' =>
                cases u'; simp only [hsym] at h
                cases hfin : Backend.finish xl.main stacked program exports
                    (cellsProvenance cfg f) with
                | error e => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst a
                  exact ⟨prog', entryFn,
                    { frontOk := hf
                      frontParts := runCellsFront_parts hf
                      wrap := hw
                      optLirEq := rfl
                      compactLirEq := rfl
                      select := hs
                      validate := by
                        change Xv.Validate.run (cellsBytesBackendConfig cfg f entryFn c.base).env
                          xv c.base.alloc = .ok xl
                        unfold Xv.Validate.run; rw [hv]; exact ha
                      emit := Backend.emit_of_lay_finish rfl hl
                        (backendCheckSymbols_of_recheck_bytes hsym) hfin
                      apart := by
                        show (backend.stacked.exports.map (·.symbol)).Nodup
                        rw [Recheck.finish_stacked hfin]
                        exact Recheck.checkSymbols_ok hsym }⟩

/-- Full witness of an accepted optimized `runOptCellsBytes` replay. -/
structure CellsOptBytesParts (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : ListLayout) (a : CellsArtifact) (prog' : Lir.Program) (entryFn : Lir.FunId) : Prop where
  frontOk : runCellsFront cfg P c.cells E nUser diags ll = .ok a.front
  frontParts : CellsFrontParts cfg P c.cells E nUser diags ll a.front
  wrap : wrapCellsBytesProgram a.front = some (prog', entryFn)
  optStage : OptReplay.optStage
    (OptReplay.optDeny cfg a.cfg.base (stubCellsProgram prog'))
    (stubCellsProgram prog') c.trace = .ok a.optLir
  compact : Lir.Gc.compactExports a.optLir = (a.compactLir, a.gcMap)
  select : Xv.Select.selectFor cfg.isa a.compactLir = .ok a.xv
  validate : Xv.Validate.run (cellsOptBytesBackendConfig cfg a.front entryFn c.cells.base a.gcMap).env
    a.xv c.cells.base.alloc = .ok a.xl
  emit : Backend.emit a.xl (cellsOptBytesBackendConfig cfg a.front entryFn c.cells.base a.gcMap) =
    .ok a.backend
  apart : Backend.SymbolsApart a.backend

/-- Unpack an accepted `runOptCellsBytes` replay. -/
theorem runOptCellsBytes_parts {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a) :
    ∃ prog' entryFn, CellsOptBytesParts cfg P c E nUser diags ll a prog' entryFn := by
  unfold runOptCellsBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c.cells E nUser diags ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapCellsBytesProgram f with
    | none => simp [hw] at h
    | some pe =>
      obtain ⟨prog', entryFn⟩ := pe
      simp only [hw] at h
      cases ho : OptReplay.optStage
          (OptReplay.optDeny cfg f.cfg.base (stubCellsProgram prog'))
          (stubCellsProgram prog') c.trace with
      | error e => simp [ho] at h
      | ok optLir =>
        simp only [ho] at h
        cases hgc : Lir.Gc.compactExports optLir with
        | mk compactLir gcMap =>
          simp only [hgc] at h
          cases hs : Xv.Select.selectFor cfg.isa compactLir with
          | error e => simp [hs] at h
          | ok xv =>
            simp only [hs] at h
            cases hv : Xv.Validate.program
                (cellsOptBytesBackendConfig cfg f entryFn c.cells.base gcMap).env
                xv c.cells.base.alloc with
            | error e => simp [hv] at h
            | ok u =>
              cases u; simp only [hv] at h
              cases ha : Xv.Alloc.applyProgram xv c.cells.base.alloc with
              | error e => simp [ha] at h
              | ok xl =>
                simp only [ha] at h
                cases hl : Backend.lay xl
                    (cellsOptBytesBackendConfig cfg f entryFn c.cells.base gcMap) with
                | error e => simp [hl] at h
                | ok triple =>
                  obtain ⟨stacked, program, exports⟩ := triple
                  simp only [hl] at h
                  cases hsym : Recheck.checkSymbols stacked.exports with
                  | error e => simp [hsym] at h
                  | ok u' =>
                    cases u'; simp only [hsym] at h
                    cases hfin : Backend.finish xl.main stacked program exports
                        (cellsOptProvenance cfg f) with
                    | error e => simp [hfin] at h
                    | ok backend =>
                      simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                      subst a
                      exact ⟨prog', entryFn,
                        { frontOk := hf
                          frontParts := runCellsFront_parts hf
                          wrap := hw
                          optStage := ho
                          compact := hgc
                          select := hs
                          validate := by
                            change Xv.Validate.run
                              (cellsOptBytesBackendConfig cfg f entryFn c.cells.base gcMap).env
                              xv c.cells.base.alloc = .ok xl
                            unfold Xv.Validate.run; rw [hv]; exact ha
                          emit := Backend.emit_of_lay_finish rfl hl
                            (backendCheckSymbols_of_recheck_bytes hsym) hfin
                          apart := by
                            show (backend.stacked.exports.map (·.symbol)).Nodup
                            rw [Recheck.finish_stacked hfin]
                            exact Recheck.checkSymbols_ok hsym }⟩

/-- Exact `roots` field equation for an accepted `runCellsBytes` artifact. -/
theorem runCellsBytes_roots_eq {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a) :
    a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))) := by
  unfold runCellsBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c E nUser diags ll with
  | error _ => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapCellsBytesProgram f with
    | none => simp [hw] at h
    | some pe =>
      simp only [hw] at h
      cases hs : Xv.Select.selectFor cfg.isa pe.1 with
      | error _ => simp [hs] at h
      | ok xv =>
        simp only [hs] at h
        cases hv : Xv.Validate.program (cellsBytesBackendConfig cfg f pe.2 c.base).env
            xv c.base.alloc with
        | error _ => simp [hv] at h
        | ok u =>
          cases u; simp only [hv] at h
          cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
          | error _ => simp [ha] at h
          | ok xl =>
            simp only [ha] at h
            cases hl : Backend.lay xl (cellsBytesBackendConfig cfg f pe.2 c.base) with
            | error _ => simp [hl] at h
            | ok triple =>
              simp only [hl] at h
              cases hsym : Recheck.checkSymbols triple.1.exports with
              | error _ => simp [hsym] at h
              | ok u' =>
                cases u'; simp only [hsym] at h
                cases hfin : Backend.finish xl.main triple.1 triple.2.1 triple.2.2
                    (cellsProvenance cfg f) with
                | error _ => simp [hfin] at h
                | ok backend =>
                  simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                  subst a; rfl

/-- Exact `roots` field equation for an accepted `runOptCellsBytes` artifact. -/
theorem runOptCellsBytes_roots_eq {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a) :
    a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))) := by
  unfold runOptCellsBytes at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c.cells E nUser diags ll with
  | error _ => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hw : wrapCellsBytesProgram f with
    | none => simp [hw] at h
    | some pe =>
      simp only [hw] at h
      cases ho : OptReplay.optStage
          (OptReplay.optDeny cfg f.cfg.base (stubCellsProgram pe.1))
          (stubCellsProgram pe.1) c.trace with
      | error _ => simp [ho] at h
      | ok optLir =>
        simp only [ho] at h
        cases hgc : Lir.Gc.compactExports optLir with
        | mk compactLir gcMap =>
          simp only [hgc] at h
          cases hs : Xv.Select.selectFor cfg.isa compactLir with
          | error _ => simp [hs] at h
          | ok xv =>
            simp only [hs] at h
            cases hv : Xv.Validate.program
                (cellsOptBytesBackendConfig cfg f pe.2 c.cells.base gcMap).env
                xv c.cells.base.alloc with
            | error _ => simp [hv] at h
            | ok u =>
              cases u; simp only [hv] at h
              cases ha : Xv.Alloc.applyProgram xv c.cells.base.alloc with
              | error _ => simp [ha] at h
              | ok xl =>
                simp only [ha] at h
                cases hl : Backend.lay xl
                    (cellsOptBytesBackendConfig cfg f pe.2 c.cells.base gcMap) with
                | error _ => simp [hl] at h
                | ok triple =>
                  simp only [hl] at h
                  cases hsym : Recheck.checkSymbols triple.1.exports with
                  | error _ => simp [hsym] at h
                  | ok u' =>
                    cases u'; simp only [hsym] at h
                    cases hfin : Backend.finish xl.main triple.1 triple.2.1 triple.2.2
                        (cellsOptProvenance cfg f) with
                    | error _ => simp [hfin] at h
                    | ok backend =>
                      simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                      subst a; rfl

/-- Unpack an accepted `CellsArtifact.exeBytesInput`. -/
theorem cellsArtifact_exeBytesInput_parts {a : CellsArtifact} {layout : X86.Exe.Layout}
    {input : X86.Exe.Input} (h : a.exeBytesInput layout = .ok input) :
    ∃ (r : Root) (ids : Exe.ByteArrayIds),
      a.roots.head? = some r ∧
      Exe.rootByteArrayIds? a.src r = some ids ∧
      (if cellsHasArray a.src a.checked then cellsByteArrLayoutOk a ids
       else cellsByteListLayoutOk a ids) = true ∧
      input.object = a.backend.object ∧
      input.root = r.symbol ∧
      input.arity = 1 ∧
      input.layout = layout ∧
      layout.check = true ∧
      X86.Exe.Plain.PlainRootMatches input { symbol := r.symbol, params := 1, ty := r.ty } := by
  unfold CellsArtifact.exeBytesInput CellsArtifact.fragmentBytes at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  cases hh : a.roots.head? with
  | none => simp [hh] at h
  | some r =>
    simp only [hh] at h
    cases hids : Exe.rootByteArrayIds? a.src r with
    | none => simp [hids] at h
    | some ids =>
      simp only [hids] at h
      have hlay : (if cellsHasArray a.src a.checked then cellsByteArrLayoutOk a ids
          else cellsByteListLayoutOk a ids) = true := by
        cases hha : cellsHasArray a.src a.checked with
        | true =>
          simp only [hha, ↓reduceIte] at h ⊢
          cases hc : cellsByteArrLayoutOk a ids with
          | false => simp [hc] at h
          | true => rfl
        | false =>
          simp only [hha, Bool.false_eq_true, ↓reduceIte] at h ⊢
          cases hc : cellsByteListLayoutOk a ids with
          | false => simp [hc] at h
          | true => rfl
      cases hha : cellsHasArray a.src a.checked with
      | true =>
        simp only [hha, ↓reduceIte] at h hlay
        simp only [hlay, ↓reduceIte] at h
        cases hty : r.ty with
        | none => simp [hty] at h
        | some st =>
          obtain ⟨sig, t⟩ := st
          cases t with
          | nat =>
            simp only [hty] at h
            cases hlc : layout.check with
            | false => simp [hlc] at h
            | true =>
              simp only [hlc, ↓reduceIte, Except.ok.injEq] at h
              subst input
              exact ⟨r, ids, rfl, hids, by simp [hlay], rfl, rfl, rfl, rfl, rfl,
                ⟨rfl, rfl, by simp [hty]⟩⟩
          | ind i =>
            simp only [hty] at h
            cases himm : CompileClaim.isImmortalViewType sig (.ind i) with
            | false => simp [himm] at h
            | true =>
              simp only [himm, ↓reduceIte] at h
              cases hlc : layout.check with
              | false => simp [hlc] at h
              | true =>
                simp only [hlc, ↓reduceIte, Except.ok.injEq] at h
                subst input
                have hct : ∃ ctors, sig.inds[i]? = some ctors ∧ ctors.all List.isEmpty = true := by
                  unfold CompileClaim.isImmortalViewType at himm
                  cases hind : sig.inds[i]? with
                  | none => simp [hind] at himm
                  | some ctors => simp only [hind, Bool.and_eq_true] at himm; exact ⟨ctors, rfl, himm.2⟩
                obtain ⟨ctors, hind, hall⟩ := hct
                exact ⟨r, ids, rfl, hids, by simp [hlay], rfl, rfl, rfl, rfl, rfl,
                  ⟨rfl, rfl, ⟨sig, i, ctors, hty, hind, by rw [hind]; rfl, hall⟩⟩⟩
          | arr _ => simp [hty] at h
      | false =>
        simp only [hha, Bool.false_eq_true, ↓reduceIte] at h hlay
        simp only [hlay, ↓reduceIte] at h
        cases hty : r.ty with
        | none => simp [hty] at h
        | some st =>
          obtain ⟨sig, t⟩ := st
          cases t with
          | nat =>
            simp only [hty] at h
            cases hlc : layout.check with
            | false => simp [hlc] at h
            | true =>
              simp only [hlc, ↓reduceIte, Except.ok.injEq] at h
              subst input
              exact ⟨r, ids, rfl, hids, by simp [hlay], rfl, rfl, rfl, rfl, rfl,
                ⟨rfl, rfl, by simp [hty]⟩⟩
          | ind i =>
            simp only [hty] at h
            cases himm : CompileClaim.isImmortalViewType sig (.ind i) with
            | false => simp [himm] at h
            | true =>
              simp only [himm, ↓reduceIte] at h
              cases hlc : layout.check with
              | false => simp [hlc] at h
              | true =>
                simp only [hlc, ↓reduceIte, Except.ok.injEq] at h
                subst input
                have hct : ∃ ctors, sig.inds[i]? = some ctors ∧ ctors.all List.isEmpty = true := by
                  unfold CompileClaim.isImmortalViewType at himm
                  cases hind : sig.inds[i]? with
                  | none => simp [hind] at himm
                  | some ctors => simp only [hind, Bool.and_eq_true] at himm; exact ⟨ctors, rfl, himm.2⟩
                obtain ⟨ctors, hind, hall⟩ := hct
                exact ⟨r, ids, rfl, hids, by simp [hlay], rfl, rfl, rfl, rfl, rfl,
                  ⟨rfl, rfl, ⟨sig, i, ctors, hty, hind, by rw [hind]; rfl, hall⟩⟩⟩
          | arr _ => simp [hty] at h

/-! ## Section 2: `Box.run` & `FirOpt.runRaw` call-level simulation + `src_fir_cells_bytes` -/

/-- Source observation through erasure for a counted-cells front half. -/
def srcObsCells (src : Src.Program) (checked : Src.Relevance.Checked) (v : Src.Value) :
    Option Obs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram src checked) v).bind Lam.Erase.Proof.obsV

/-- Parametric `EntriesCover` at the internal root `rootFn` of a counted-cells `--stdin` artifact. -/
def CellsReplayBytesEntriesCover (cfg : Config) (ll : ListLayout) (a : CellsArtifact)
    (rootFn : Lir.FunId) : Prop :=
  ∀ {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func},
    CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows a.admittedOwn.uniqs
      ll a.slow main pairs functions →
    EntriesCover (cellsTablesOf a.fir a.cfg pairs a.slow).slow
      (cellsStage (cellsTablesOf a.fir a.cfg pairs a.slow) a.cfg pairs
        (Cfg.Rc.ArrayInline.cellsUserRoots a.slow (Spec.rootsOf { names := cfg.names } a.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf a.fir a.cfg pairs a.slow).base)
      (ArrBodyCtorOk (arrTablesOf a.cfg pairs))

theorem cellsReplayBytesEntriesCover_of_none {cfg : Config} {ll : ListLayout} {a : CellsArtifact}
    {rootFn : Lir.FunId} (hnone : ∀ op, a.slow.entry op = none) :
    CellsReplayBytesEntriesCover cfg ll a rootFn :=
  fun _ => cellsEntriesCover_of_none hnone

theorem cellsReplayBytesEntriesCover_of_natLibEqns {cfg : Config} {ll : ListLayout}
    {a : CellsArtifact} {rootFn : Lir.FunId} (heq : NatLibEqns a.fir a.slow) :
    CellsReplayBytesEntriesCover cfg ll a rootFn :=
  fun adm => cellsEntriesCover_of_admission adm heq _ _

private theorem boxRun_exports_ctors_size (P : Fir.Program) :
    (Cfg.Rc.NatCells.Box.run P).exports = P.exports ∧
    (Cfg.Rc.NatCells.Box.run P).ctors = P.ctors ∧
    (Cfg.Rc.NatCells.Box.run P).size = P.size := by
  unfold Cfg.Rc.NatCells.Box.run
  suffices h : ∀ fuel Q,
      (Cfg.Rc.NatCells.Box.run.go fuel Q).exports = Q.exports ∧
      (Cfg.Rc.NatCells.Box.run.go fuel Q).ctors = Q.ctors ∧
      (Cfg.Rc.NatCells.Box.run.go fuel Q).size = Q.size from h 4 P
  intro fuel
  induction fuel with
  | zero => intro Q; exact ⟨rfl, rfl, rfl⟩
  | succ fuel ih =>
    intro Q
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · exact ih (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round Q).1)
    · exact ⟨rfl, rfl, rfl⟩

private theorem boxProg_export_call_sim (Q : Fir.Program) (f : Fir.FunId) (hf : f ∈ Q.exports)
    (vs : List Fir.Val) (k : Nat) :
    Cfg.Rc.NatCells.Box.SoE (Fir.run Q k f vs)
      (Fir.run (Cfg.Rc.NatCells.Box.round Q).1 k f vs) := by
  let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir Q)
  let Q1 := Cfg.Rc.NatCells.Box.boxProg Q L
  have h1 : Cfg.Rc.NatCells.Box.SoE (Fir.run Q k f vs) (Fir.run Q1 k f vs) := by
    simp only [Q1, L, Cfg.Rc.ArrayNative.verifiedArrLayoutCells]
    split
    · rename_i hL
      rw [Fir.run_eq, Fir.run_eq, ← Fir.run_eq, ← Own.Plain.FirOpt.run_plainLowerFir Q k f vs,
        Fir.run_eq]
      let E := Cfg.Rc.NatCells.Box.roundEnv Q _ hL
      cases hS : (Own.Plain.plainLowerFir Q).fun? f with
      | none =>
        rw [Fir.evalCall_eq, hS]; exact Cfg.Rc.NatCells.Box.SoE.stuck _
      | some fdS =>
        obtain ⟨fdT, hT, hps, -⟩ := E.funs f fdS hS
        by_cases hlen : vs.length = fdS.params.length
        · refine Cfg.Rc.NatCells.Box.call_sim E k f vs ?_
          refine Cfg.Rc.NatCells.Box.valsOk_any vs (E.chk.funs f fdS hS).1 ?_ (by simp [hlen])
          intro x hx
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact (((Cfg.Rc.Proof.Array.arrLayoutOk_parts hL).exportsOk hf hS).2 p hp).2
        · rw [Fir.evalCall_eq, hS]
          simp only [Result.ofOption, Result.bind_ok, Fir.callFun, hlen, ↓reduceIte]
          exact Cfg.Rc.NatCells.Box.SoE.stuck _
    · rw [Cfg.Rc.NatCells.Box.boxProg_trivial]
      exact Cfg.Rc.NatCells.Box.SoE.refl _
  have h2 : Cfg.Rc.NatCells.Box.SoE (Fir.run Q1 k f vs)
      (Fir.run (Cfg.Rc.NatCells.Box.round Q).1 k f vs) := by
    rw [Fir.run_eq, Fir.run_eq]
    exact Cfg.Rc.NatCells.Box.litCall_sim
      (Cfg.Rc.NatCells.Box.litEnv (Own.Plain.plainLowerFir Q)
        (Cfg.Rc.NatCells.cellsLayout (Cfg.Rc.NatCells.Box.wordDefs (Own.Plain.plainLowerFir Q) L) L)
        (Cfg.Rc.NatCells.Box.wordDefs (Own.Plain.plainLowerFir Q) L) Q1) k f vs
  rcases h1 with h | h
  · exact .inl h
  · rw [h] at h2; exact h2

private theorem boxRun_export_call_refines (P : Fir.Program) (f : Fir.FunId) (hf : f ∈ P.exports)
    (vs : List Fir.Val) :
    Behaviour.Refines Eq (behaviour fun k => Fir.run P k f vs)
      (behaviour fun k => Fir.run (Cfg.Rc.NatCells.Box.run P) k f vs) := by
  unfold Cfg.Rc.NatCells.Box.run
  suffices h : ∀ fuel Q, f ∈ Q.exports →
      Behaviour.Refines Eq (behaviour fun k => Fir.run Q k f vs)
        (behaviour fun k => Fir.run (Cfg.Rc.NatCells.Box.run.go fuel Q) k f vs) from h 4 P hf
  intro fuel
  induction fuel with
  | zero => intro Q _; exact Behaviour.Refines.refl fun _ => rfl
  | succ fuel ih =>
    intro Q hfQ
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · have r1 := (Cfg.Rc.NatCells.Box.sim_of_soe (boxProg_export_call_sim Q f hfQ vs)).refines
        (Fir.run_mono Q f vs) (Fir.run_mono _ f vs)
      have r2 := (Own.Plain.AlphaRename.run_call_sim (Cfg.Rc.NatCells.Box.round Q).1 f vs).refines
        (Fir.run_mono _ f vs) (Fir.run_mono _ f vs)
      have r3 := ih (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round Q).1) hfQ
      exact ((r1.trans r2).mono fun _ _ ⟨_, a, b⟩ => a.trans b).trans r3
        |>.mono fun _ _ ⟨_, a, b⟩ => a.trans b
    · exact Behaviour.Refines.refl fun _ => rfl

private theorem fir_fun_of_lt_and_box {Q : Fir.Program} {f : Fir.FunId} (hf : f < Q.size)
    {fd : Fir.Fun} (hfd : Q.fun? f = some fd) :
    ∃ fd', (Cfg.Rc.NatCells.Box.run Q).fun? f = some fd' ∧
      fd'.params.length = fd.params.length := by
  unfold Cfg.Rc.NatCells.Box.run
  suffices h : ∀ fuel P (fd0 : Fir.Fun), f < P.size → P.fun? f = some fd0 →
      ∃ fd', (Cfg.Rc.NatCells.Box.run.go fuel P).fun? f = some fd' ∧
        fd'.params.length = fd0.params.length from h 4 Q fd hf hfd
  intro fuel
  induction fuel with
  | zero => intro P fd0 _ h0; exact ⟨fd0, h0, rfl⟩
  | succ fuel ih =>
    intro P fd0 hlt h0
    unfold Cfg.Rc.NatCells.Box.run.go
    dsimp only
    split
    · let L := Cfg.Rc.ArrayNative.verifiedArrLayoutCells (Own.Plain.plainLowerFir P)
      have hbox : ∃ fdb, (Cfg.Rc.NatCells.Box.boxProg P L).fun? f = some fdb ∧
          fdb.params.length = fd0.params.length := by
        simp only [L, Cfg.Rc.ArrayNative.verifiedArrLayoutCells]
        split
        · rename_i hL
          obtain ⟨fdp, hfdp, hpdp⟩ := Own.Plain.FirOpt.plainLowerFir_fun_params P h0
          obtain ⟨fdb, hfb, hpb, -⟩ := (Cfg.Rc.NatCells.Box.roundEnv P _ hL).funs f fdp hfdp
          exact ⟨fdb, hfb, by rw [hpb, hpdp]⟩
        · rw [Cfg.Rc.NatCells.Box.boxProg_trivial]; exact ⟨fd0, h0, rfl⟩
      obtain ⟨fdb, hfb, hpb⟩ := hbox
      obtain ⟨fd1, hf1, hp1, -⟩ := (Cfg.Rc.NatCells.Box.litEnv (Own.Plain.plainLowerFir P)
        (Cfg.Rc.NatCells.cellsLayout (Cfg.Rc.NatCells.Box.wordDefs (Own.Plain.plainLowerFir P) L) L)
        (Cfg.Rc.NatCells.Box.wordDefs (Own.Plain.plainLowerFir P) L)
        (Cfg.Rc.NatCells.Box.boxProg P L)).funs f fdb hfb
      obtain ⟨fd2, h2, hp2⟩ := Own.Plain.AlphaRename.run_fun_params _ hf1
      have hsz2 : f < (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round P).1).size := hlt
      obtain ⟨fd', hf', hp'⟩ := ih (Own.Plain.AlphaRename.run (Cfg.Rc.NatCells.Box.round P).1) fd2 hsz2 h2
      exact ⟨fd', hf', hp'.trans (hp2.trans (by rw [hp1, hpb]))⟩
    · exact ⟨fd0, h0, rfl⟩

mutual
private theorem cellsArrVR_valCanonical {A : Anf.Program} {F : Fir.Program} (hc : F.ctors = A.ctors) :
    ∀ {a : Anf.Val} {v : Fir.Val}, Fir.Proof.ArrVR A a v → Own.Plain.ProjHoist.ValCanonical F v
  | _, _, .lit l => .lit l
  | _, _, .box => .erased
  | _, _, .con (info := info) _ hi hvs hlen =>
    .ctor hlen (.inr (by
      show Fir.CtorInfo.ofKey F.ctors info.key = some info
      rw [hc, Fir.Proof.ofKey_key hi]; exact hi)) (cellsArrVRs_valCanonical hc hvs)
  | _, _, .arr hvs =>
    .ctor (by simp [Fir.arrInfo, Fir.CtorInfo.arity]) (.inl rfl) (cellsArrVRs_valCanonical hc hvs)

private theorem cellsArrVRs_valCanonical {A : Anf.Program} {F : Fir.Program} (hc : F.ctors = A.ctors) :
    ∀ {as : List Anf.Val} {vs : List Fir.Val}, Fir.Proof.ArrVRs A as vs →
      ∀ v ∈ vs, Own.Plain.ProjHoist.ValCanonical F v
  | _, _, .nil => fun _ h => nomatch h
  | _, _, .cons h hs => fun v hv => by
    cases hv with
    | head => exact cellsArrVR_valCanonical hc h
    | tail _ hm => exact cellsArrVRs_valCanonical hc hs v hm
end

private theorem cellsForall2_get0 {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Lam.Erase.Proof.Forall2 R xs ys) {a : α} (ha : xs[0]? = some a) :
    ∃ b, ys[0]? = some b ∧ R a b := by
  cases h with
  | nil => simp at ha
  | cons hab _ =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
    subst ha; exact ⟨_, rfl, hab⟩

/-- **Counted-cells `Src` → `f.fir` refinement on a single `ByteArray` argument**, composing
`Lam.erase`, `Recheck.anfOf`, `Fir.lowerArr`, `Own.Plain.FirOpt.runRaw`, `Cfg.Rc.NatCells.Box.run`,
and `Own.Plain.plainLowerFir`. -/
theorem src_fir_cells_bytes {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront}
    (hf : runCellsFront cfg P c E nUser diags ll = .ok f)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hsrc0 : f.src.roots[0]? = some (r.addr, r.const))
    {rootFn : Lir.FunId} (hanf0 : f.anf.roots[0]? = some rootFn)
    (hids : Exe.rootByteArrayIds? f.src r = some ids)
    {sf : Fir.Fun} (hsf : f.fir.fun? rootFn = some sf) (hsf1 : sf.params.length = 1)
    {vBa : Src.Value} {anfArg : Anf.Val} {firArg : Fir.Val}
    (hfo : Anf.isFirstOrderVal anfArg = true)
    (hvr : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G vBa (Anf.lamOfFO anfArg))
    (harrVR : Fir.Proof.ArrVR f.anf anfArg firArg) :
    Behaviour.Refines (SourceArrFirWitness f.anf)
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
      (behaviour fun k => Fir.run f.fir k rootFn [firArg]) := by
  have fp := runCellsFront_parts hf
  obtain ⟨st, herase⟩ := fp.erase
  obtain ⟨_, hdecl1⟩ := rootByteArrayIds?_spec hids
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  obtain ⟨gLam, hlam0, hsimLam⟩ := cellsForall2_get0 hF2 (a := r.const) (by simp [hsrc0])
  have hSrcLamSim : Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G) id
      (fun k => Src.run f.src k r.const [vBa])
      (fun k => Lam.run f.lam k gLam [Anf.lamOfFO anfArg]) :=
    hsimLam [vBa] [Anf.lamOfFO anfArg] (.cons (hvr G) .nil)
  have hSrcLamRef : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
      (Anf.lamBehavAt f.lam 0 [Anf.lamOfFO anfArg]) := by
    have hbeh := (hSrcLamSim.map_eq (g₁ := srcObsCells f.src f.checked) (g₂ := Lam.Erase.Proof.obsV)
      fun _ _ h => Lam.Erase.Proof.vr_obs h).refines
      (ClockMono.bind (Src.run_mono f.src r.const [vBa]) fun _ => ClockMono.const _)
      (ClockMono.bind (Lam.run_mono (P := f.lam) gLam [Anf.lamOfFO anfArg]) fun _ => ClockMono.const _)
    unfold Anf.lamBehavAt Anf.lamRunAt; simp only [hlam0]; exact hbeh
  obtain ⟨pre, hpre, hcl⟩ := anfOf_ok fp.anf
  obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
  have hfoList : ∀ v ∈ [anfArg], Anf.isFirstOrderVal v = true := fun v hv => by
    simp only [List.mem_singleton] at hv; subst hv; exact hfo
  have hLamPre := Anf.Pipeline.Proof.run_refines_fo hpre 0 [anfArg] hfoList
  have hdecl0 : ∀ n, decl[0]? = some n → ([anfArg] : List Anf.Val).length = n := by
    intro n hn
    obtain ⟨_, c', hr', hd'⟩ := declaredCounts_get hdecl hn
    rw [hsrc0, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨-, rfl⟩ := hr'
    rw [hdecl1, Option.some.injEq] at hd'
    simpa using hd'
  have hPreAnf := Anf.Pipeline.Proof.closures_refines_fo (Anf.Pipeline.Proof.run_wf hpre) hclos 0
    [anfArg] hfoList hdecl0
  have hSrcAnf : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k r.const [vBa]).map (srcObsCells f.src f.checked))
      (Anf.behavAt f.anf 0 [anfArg]) :=
    ((hSrcLamRef.trans hLamPre).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2).trans hPreAnf
      |>.mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have hfirOk := Fir.Proof.lowerArr_ok fp.fir
  have hfnLt : rootFn < f.anf.size := hfirOk.2.2.2.1 rootFn (List.mem_of_getElem? hanf0)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lowerArr_global fp.fir hfnLt
  obtain ⟨fdRaw, hfdRaw, hfunRaw⟩ := (Fir.Proof.arrSetting_of fp.fir).funs hgd hfnLt
  obtain ⟨_, _, hfpRaw⟩ := Fir.Proof.functionArr_ok hfunRaw
  have hrawExp : rootFn ∈ f.rawFir.exports := by
    rw [(Fir.Proof.lowerArr_fields fp.fir).2.1]
    exact List.mem_of_getElem? hanf0
  obtain ⟨sfOpt, hsfOpt, hsfOptLen⟩ :=
    Own.Plain.FirOpt.run_export_fun_params (A := cfg.copyGate) f.rawFir hrawExp hfdRaw
  have hoptExp : rootFn ∈ f.optFir.exports := by
    rw [fp.optFirEq, Own.Plain.FirOpt.runRaw_exports]; exact hrawExp
  have hrawLt : rootFn < f.rawFir.size := by
    rw [(Fir.Proof.lowerArr_fields fp.fir).1]; exact hfnLt
  have hoptLt : rootFn < f.optFir.size := by
    rw [fp.optFirEq]
    exact Nat.lt_of_lt_of_le hrawLt (Own.Plain.FirOpt.runRaw_size_le f.rawFir)
  obtain ⟨fdOpt, hfdOptEq, hfdOptLen⟩ :
      ∃ fdOpt, f.optFir.fun? rootFn = some fdOpt ∧ fdOpt.params.length = fdRaw.params.length := by
    rw [Own.Plain.FirOpt.run] at hsfOpt
    obtain ⟨hm, hmp, hmeq⟩ := Cfg.Rc.NatCells.Box.plainLowerFir_fun? (Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir) rootFn
    rw [hmeq, Option.map_eq_some_iff] at hsfOpt
    obtain ⟨fdOpt, h1, h2⟩ := hsfOpt
    rw [← fp.optFirEq] at h1
    exact ⟨fdOpt, h1, by rw [← (hmp fdOpt).1, h2, hsfOptLen]⟩
  obtain ⟨fdBox, hfdBoxEq, hfdBoxLen⟩ := fir_fun_of_lt_and_box hoptLt hfdOptEq
  have hsfBoxLen : sf.params.length = fdBox.params.length := by
    obtain ⟨fdp, hfdp, hpdp⟩ := Own.Plain.FirOpt.plainLowerFir_fun_params
      (Cfg.Rc.NatCells.Box.run f.optFir) hfdBoxEq
    rw [fp.firEq, fp.boxedFirEq] at hsf
    rw [hsf, Option.some.injEq] at hfdp; subst hfdp; exact hpdp
  have hgd1 : gd.ps.length = 1 := by
    have : fdRaw.params.length = gd.ps.length := by simp [hfpRaw]
    omega
  have hAnfRaw := (Fir.Proof.arrRun_sim fp.fir hfnLt hgd (.cons harrVR .nil) (by simp [hgd1])).refines
    (Anf.run_mono f.anf rootFn [anfArg]) (Fir.run_mono f.rawFir rootFn [firArg])
  have hcanArg : ∀ v ∈ [firArg], Own.Plain.ProjHoist.ValCanonical f.rawFir v := fun v hv => by
    rw [List.mem_singleton] at hv; subst hv
    exact cellsArrVR_valCanonical (Fir.Proof.lowerArr_fields fp.fir).2.2.1 harrVR
  have hRawOpt : Behaviour.Refines Eq
      (behaviour fun k => Fir.run f.rawFir k rootFn [firArg])
      (behaviour fun k => Fir.run f.optFir k rootFn [firArg]) := by
    have hrun := Own.Plain.FirOpt.run_export_call_refines (A := cfg.copyGate)
      f.rawFir rootFn hrawExp [firArg] hcanArg
    unfold Own.Plain.FirOpt.CallRefines at hrun
    have heq : (fun k => Fir.run (Own.Plain.FirOpt.run cfg.copyGate f.rawFir) k rootFn [firArg]) =
        fun k => Fir.run f.optFir k rootFn [firArg] := by
      funext k
      rw [fp.optFirEq, Own.Plain.FirOpt.run, Own.Plain.FirOpt.run_plainLowerFir]
    rwa [heq] at hrun
  have hOptBox : Behaviour.Refines Eq
      (behaviour fun k => Fir.run f.optFir k rootFn [firArg])
      (behaviour fun k => Fir.run f.boxedFir k rootFn [firArg]) := by
    rw [fp.boxedFirEq]
    exact boxRun_export_call_refines f.optFir rootFn hoptExp [firArg]
  have hBoxFir : (fun k => Fir.run f.fir k rootFn [firArg]) =
      fun k => Fir.run f.boxedFir k rootFn [firArg] := by
    funext k; rw [fp.firEq, Own.Plain.FirOpt.run_plainLowerFir]
  have hAnfFir : Behaviour.Refines (Fir.Proof.ArrVR f.anf)
      (behaviour fun k => Anf.run f.anf k rootFn [anfArg])
      (behaviour fun k => Fir.run f.fir k rootFn [firArg]) := by
    rw [hBoxFir]
    have r1 := (hAnfRaw.trans hRawOpt).mono fun _ _ ⟨_, a, b⟩ => b ▸ a
    exact (r1.trans hOptBox).mono fun _ _ ⟨_, a, b⟩ => b ▸ a
  have hAnfFirRef : Behaviour.Refines (SourceArrFirWitness f.anf)
      (Anf.behavAt f.anf 0 [anfArg])
      (behaviour fun k => Fir.run f.fir k rootFn [firArg]) := by
    have hmap : behaviour (fun k => (Anf.run f.anf k rootFn [anfArg]).map Anf.obsV) =
        (behaviour fun k => Anf.run f.anf k rootFn [anfArg]).then (fun v => .ok (Anf.obsV v)) :=
      Sem.behaviour_bind (Anf.run_mono f.anf rootFn [anfArg]) _ (fun _ => by simp)
    unfold Anf.behavAt Anf.runAt; simp only [hanf0]; rw [hmap]
    generalize behaviour (fun k => Anf.run f.anf k rootFn [anfArg]) = b1 at hAnfFir ⊢
    generalize behaviour (fun k => Fir.run f.fir k rootFn [firArg]) = b2 at hAnfFir ⊢
    cases hAnfFir with
    | terminates hvr => exact .terminates ⟨_, rfl, .inl hvr⟩
    | diverges => exact .diverges
    | trap => exact .trap
    | stuck => exact .stuck
    | resource fl => exact .resource fl
  exact (hSrcAnf.trans hAnfFirRef).mono fun _ _ ⟨_, h1, h2⟩ => h1 ▸ h2

/-- Compose `SourceArrFirWitness` (`Src → Fir`) with `CellsBigObsRel` (`Fir → target`) into viewed
`Eq` behavioural refinement under `treeViewOf ctors (fun _ => ty)`. -/
theorem compose_source_cells_viewed {src : Src.Program} {checked : Src.Relevance.Checked}
    {anf : Anf.Program} {F : Fir.Program} {c : Src.CId} {vBa : Src.Value}
    {rootFn : Lir.FunId} {firArg : Fir.Val} {ty : Option (Rt.Sig × Rt.FoTy)}
    {target : Nat → Result (Option Obs)}
    (hSrcFir : Behaviour.Refines (SourceArrFirWitness anf)
      (behaviour fun k => (Src.run src k c [vBa]).map (srcObsCells src checked))
      (behaviour fun k => Fir.run F k rootFn [firArg]))
    (hFirTgt : Behaviour.Refines (CellsBigObsRel ty)
      (behaviour fun k => Fir.run F k rootFn [firArg])
      (behaviour target)) :
    Behaviour.Refines Eq
      (behaviour fun k => (Src.run src k c [vBa]).bind fun v =>
        Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0 (srcObsCells src checked v))
      (behaviour target) := by
  have hcomp := hSrcFir.trans hFirTgt
  have hmap : behaviour (fun k => (Src.run src k c [vBa]).map (srcObsCells src checked)) =
      (behaviour fun k => Src.run src k c [vBa]).then (fun v => .ok (srcObsCells src checked v)) :=
    Sem.behaviour_bind (Src.run_mono src c [vBa]) _ (fun _ => by simp)
  have hbind : behaviour (fun k => (Src.run src k c [vBa]).bind fun v =>
        Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0 (srcObsCells src checked v)) =
      (behaviour fun k => Src.run src k c [vBa]).then (fun v =>
        Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0 (srcObsCells src checked v)) :=
    Sem.behaviour_bind (Src.run_mono src c [vBa]) _ fun v => by
      unfold Sem.viewResult; cases treeViewOf anf.ctors (fun _ => ty) 0 (srcObsCells src checked v) <;> simp
  rw [hmap] at hcomp
  rw [hbind]
  generalize behaviour target = bt at hcomp ⊢
  cases hsrc : behaviour (fun k => Src.run src k c [vBa]) <;> rw [hsrc] at hcomp
  · rename_i v
    simp only [Behaviour.then] at hcomp ⊢
    cases hcomp with
    | terminates hrel =>
      obtain ⟨logical, witness, hobs⟩ := hrel
      unfold CellsBigObsRel at hobs
      unfold treeViewOf Sem.viewResult
      cases ty with
      | none => exact .terminates hobs.symm
      | some pair =>
        obtain ⟨sig, t⟩ := pair
        cases hso : srcObsCells src checked v with
        | none => exact .stuck
        | some srcObs =>
          rw [hso] at witness
          cases hview : Rt.Rc.Procs.Readback.treeView anf.ctors sig t srcObs with
          | none => simp only [Option.bind_some, hview, Option.map_none]; exact .stuck
          | some tgt =>
            simp only [Option.bind_some, hview, Option.map_some]
            obtain ⟨_, related, obsEq⟩ := witness.value
            exact .terminates (hobs (treeView_of_arrVR related obsEq hview)).symm
    | resource fl =>
      cases Sem.viewResult (treeViewOf anf.ctors (fun _ => ty)) 0 (srcObsCells src checked v) <;>
        exact .resource fl
  · simp only [Behaviour.then] at hcomp ⊢; cases hcomp with | diverges => exact .diverges | resource fl => exact .resource fl
  · simp only [Behaviour.then] at hcomp ⊢; cases hcomp with | resource fl => exact .resource fl
  · simp only [Behaviour.then] at hcomp ⊢; cases hcomp with | trap => exact .trap | resource fl => exact .resource fl
  · simp only [Behaviour.then] at hcomp ⊢; exact .stuck

/-! ## Section 3: Unified `callCellsBytes` lift & `soundCells_bytes_at` / `soundOptCells_bytes_at` -/

/-- `callCellsBytes` is monotone in the execution clock. -/
theorem callCellsBytes_mono (L : LinkedAt) (r : Linked.Root) (bs : List UInt8) :
    ClockMono (callCellsBytes L r bs) :=
  ClockMono.bind (call_mono _ _ _ _ _) fun v₀ => by
    cases layList L.linked.driver v₀.2.bytes bs with
    | none => exact ClockMono.const _
    | some _ => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _

private theorem cellsSim_of_target_resource {α β : Type} {R : α → β → Prop} {f : Nat → Nat}
    {c₁ : Nat → Result α} {c₂ : Nat → Result β} (hm : ClockMono c₂) {k₀ : Nat} {fl : Sem.Resource}
    (hres : c₂ k₀ = .resource fl) : Sim R f c₁ c₂ where
  forward _ _ := ⟨k₀, by rw [hres]; exact .resource fl⟩
  timeout k _ := by
    by_cases ht : c₂ k = .timeout
    · exact .inl ht
    · refine .inr ⟨fl, ?_⟩
      rw [hm.eq_of_ne_timeout ht (by rw [hres]; simp), hres]

/-- Shared two-call lift: given LIR-to-object simulations for `cx_init` and `entryFn` of
`wrapCellsBytesProgram f`, lifts a `CellsObservedOutput` entry simulation to `callCellsBytes`. -/
private theorem callCellsBytes_of_eval {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront}
    (hf : runCellsFront cfg P c E nUser diags ll = .ok f)
    {pairs : List (Nat × Cfg.Fun)}
    {prog' : Lir.Program} {entryFn : Lir.FunId}
    (hw : wrapCellsBytesProgram f = some (prog', entryFn))
    {L : LinkedAt} {r : Linked.Root} {textSize : Nat}
    (hD : L.linked.driver.Ok textSize) (hsite : L.rootDriver.Ok textSize)
    {cmBack : Nat → Nat}
    (hsimInit : Sim (Lifted Backend.StackFinal) cmBack
      (fun k => Lir.eval { prog' with main := f.lowered.runtime.init } k
        [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem L.linked.driver.ctx)
      L.linked.initCall)
    (hsimEntry : ∀ (w : Word) (mem'' : Memory) (bytes_m : Word → UInt8),
      Xv.Stacking.Proof.EntryBase (L.rootDriver.core [w] bytes_m) L.rootDriver.ret
        mem'' L.rootDriver.ctx →
      Sim (Lifted Backend.StackFinal) cmBack
        (fun k => Lir.eval { prog' with main := entryFn } k [w] mem'' L.linked.driver.ctx)
        (fun k => rootCallWords L r [w] bytes_m k))
    {bs : List UInt8} {cFir : Nat → Result Fir.Val}
    (hEntry : ∀ {mem0 : Memory} {base limit : Word} {bytes' : Word → UInt8} {w : Word},
      Rt.Rc.Gen.AllocatorReady maxClass ({} : Own.Heap true) (fun _ => none) mem0 (fun _ => 0)
        L.linked.driver.ctx base base limit [] (fun _ => []) →
      limit.toNat - base.toNat ≤ L.linked.driver.size.toNat →
      layList L.linked.driver mem0.bytes bs = some (bytes', w) →
      ∃ (base' : Word) (cm : Nat → Nat),
        Sim (CellsObservedOutput f.cfg pairs L.linked.driver.ctx base' limit L.linked.driver.size.toNat)
          cm cFir
          (fun k => Lir.eval { prog' with main := entryFn } k [w]
            ⟨bytes', mem0.readable, mem0.writable⟩ L.linked.driver.ctx)) :
    ∃ clockMap, Sim (CellsBigObsRel r.ty) clockMap cFir (callCellsBytes L r bs) := by
  let D := L.linked.driver
  have fp := runCellsFront_parts hf
  obtain ⟨left, mem', base, limit, hinit0, hpost, hcells0⟩ :=
    cells_init_ready fp.lowerPublic pairs hD
  have hready0 := unifiedAllocatorReady_empty_toGen hcells0.arr.ready
  have hextent : limit.toNat - base.toNat ≤ D.size.toNat := hcells0.arr.extent
  have hinit' : ∀ k, Lir.eval { prog' with main := f.lowered.runtime.init } k
      [D.size, D.budget] D.lirMem D.ctx = .ok ([left], mem') := fun k =>
    (wrapCellsBytesProgram_eval_transfer hw f.lowered.runtime.init k [D.size, D.budget]
      D.lirMem D.ctx (by rw [hinit0 k]; simp)).trans (hinit0 k)
  cases hlay : layList D mem'.bytes bs with
  | none =>
    obtain ⟨k₀, hr₀⟩ := hsimInit.forward 0 (by rw [hinit']; simp)
    rw [hinit'] at hr₀
    generalize hb₀ : L.linked.initCall k₀ = t at hr₀
    cases hr₀ with
    | resource fl =>
      exact ⟨id, cellsSim_of_target_resource (callCellsBytes_mono L r bs) (k₀ := k₀) (fl := fl)
        (by unfold callCellsBytes; rw [hb₀]; rfl)⟩
    | ok hlift =>
      rename_i v₀
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → v₀.2.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hlay₀ : layList D v₀.2.bytes bs = none := (layList_congr_inLir hD hag bs).1.mpr hlay
      exact ⟨id, cellsSim_of_target_resource (callCellsBytes_mono L r bs) (k₀ := k₀) (fl := .heap)
        (by unfold callCellsBytes; rw [hb₀, Result.bind_ok, hlay₀])⟩
  | some p =>
    obtain ⟨bytes', w⟩ := p
    let mem'' : Memory := ⟨bytes', mem'.readable, mem'.writable⟩
    obtain ⟨base', cm, hSimFirLir⟩ := hEntry hready0 hextent hlay
    have hctxLo : 64 ≤ D.ctx.toNat := driver_ctx_ge_64 hD
    have hBudgetEq := (Rt.Rc.Proof.layList_rc_init (nc := true) (D := D) rfl hctxLo hready0 hlay).2.2.2.2.2.2.2.2.2
    let fCont : (Word × Memory) → Nat → Result (Option Obs) := fun v₀ k =>
      match layList D v₀.2.bytes bs with
      | none => .resource .heap
      | some (bytes_m, w_m) =>
        (rootCallWords L r [w_m] bytes_m k).map fun v' => L.linked.observeBig r v'.1 v'.2
    have hmonoCont : ∀ v₀, ClockMono (fCont v₀) := fun v₀ => by
      dsimp only [fCont]
      cases layList D v₀.2.bytes bs with
      | none => exact ClockMono.const _
      | some _ => exact ClockMono.bind (call_mono _ _ _ _ _) fun _ => ClockMono.const _
    have hSimBack : Sim (fun lirOut obs =>
          ∃ v', Lifted Backend.StackFinal lirOut v' ∧ Lir.SamePerms D.lirMem lirOut.2 ∧
            obs = L.linked.observeBig r v'.1 v'.2) cmBack
        (fun k => (Lir.eval { prog' with main := f.lowered.runtime.init } k [D.size, D.budget]
          D.lirMem D.ctx).bind fun _ =>
            Lir.eval { prog' with main := entryFn } k [w] mem'' D.ctx)
        (fun k => (L.linked.initCall k).bind fun v₀ => fCont v₀ k) := by
      refine Sim.bind_const hinit' (call_mono _ _ _ _ _) hsimInit hmonoCont fun ⟨wv, m⟩ hlift => ?_
      obtain ⟨-, hbytes⟩ := lifted_final hlift
      have hag : ∀ x, D.inLir x = true → m.bytes x = mem'.bytes x := fun x hx =>
        hbytes x (.inl (by rw [hpost.readable]; exact hx))
      have hcongr := layList_congr_inLir hD hag bs
      cases hlaym : layList D m.bytes bs with
      | none => exact absurd (hcongr.1.mp hlaym) (by rw [hlay]; simp)
      | some pm =>
        obtain ⟨bytes_m, w_m⟩ := pm
        obtain ⟨hwEq, hbytesEq⟩ := hcongr.2 bytes_m bytes' w_m w hlaym hlay
        subst hwEq
        have hbase : Xv.Stacking.Proof.EntryBase (L.rootDriver.core [w_m] bytes_m)
            L.rootDriver.ret mem'' L.rootDriver.ctx := by
          have hr' : mem''.readable = L.rootDriver.inLir := hpost.readable
          have hw' : mem''.writable = L.rootDriver.inLir := hpost.writable
          refine X86.Driver.entryBase hsite _ (fun i hi => ?_) hr' hw'
            (fun x hx => (hbytesEq x hx).symm)
          show bytes_m (D.ctx - 48 + UInt64.ofNat i) = (D.budget >>> UInt64.ofNat (8 * i)).toUInt8
          have hin48 : D.inLir (D.ctx - 48 + UInt64.ofNat i) = true := by
            show D.lirMem.readable (D.ctx - 48 + UInt64.ofNat i) = true
            rw [← hpost.readable]; exact hpost.budget.readable i hi
          rw [hbytesEq _ hin48]
          have hlt24 : (D.ctx - 48 + UInt64.ofNat i).toNat < D.region.toNat + 24 := by
            have hlo : 4096 ≤ D.size.toNat := hD.minSize
            have hfit : D.region.toNat + D.size.toNat < 2 ^ 63 := hD.below
            have hctxNat : D.ctx.toNat = D.region.toNat + 64 := by
              show (D.region + 64).toNat = D.region.toNat + 64
              rw [UInt64.toNat_add, show (64 : Word).toNat = 64 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            have hsub : (D.ctx - 48).toNat = D.ctx.toNat - 48 :=
              Rt.Proof.ctx_sub_toNat (by omega) (by decide)
            have hadd : (D.ctx - 48 + UInt64.ofNat i).toNat = (D.ctx - 48).toNat + i := by
              rw [UInt64.toNat_add]
              change ((D.ctx - 48).toNat + i % 2 ^ 64) % 2 ^ 64 = (D.ctx - 48).toNat + i
              rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), hsub, Nat.mod_eq_of_lt (by omega)]
            omega
          exact (hBudgetEq _ hlt24).trans (hpost.budget.bytes i hi)
        have hsim₁ := (hsimEntry w_m mem'' bytes_m hbase).and_source
          (P := fun v => Lir.SamePerms mem'' v.2) fun k v hk => Lir.eval_perms hk
        refine (hsim₁.map_right fun v' => L.linked.observeBig r v'.1 v'.2).mono
          (fun lirOut obs ⟨v', ⟨hlift₁, hperm₁⟩, hobsEq⟩ =>
            ⟨v', hlift₁, ⟨hperm₁.1.trans hpost.readable, hperm₁.2.trans hpost.writable⟩, hobsEq⟩)
          |>.ofEq (fun _ => rfl) (fun k => by simp only [fCont, hlaym])
    have hFirLir : Sim (CellsObservedOutput f.cfg pairs D.ctx base' limit D.size.toNat) cm cFir
        (fun k => (Lir.eval { prog' with main := f.lowered.runtime.init } k [D.size, D.budget]
          D.lirMem D.ctx).bind fun _ =>
            Lir.eval { prog' with main := entryFn } k [w] mem'' D.ctx) :=
      hSimFirLir.ofEq (fun _ => rfl) (fun k => by rw [hinit' k, Result.bind_ok])
    refine ⟨_, (hFirLir.comp (ClockMono.bind (call_mono _ _ _ _ _) hmonoCont) hSimBack).mono ?_⟩
    rintro logical obs ⟨lirOut, hObs, v', hlift₁, hperm', rfl⟩
    exact cellsObservedOutput_linkedObserveBig (D := D) rfl hObs hlift₁ hperm'

private def dummyOwnProg : Own.Program :=
  { size := 0, funs := .leaf, exports := [], ctors := [], known := {} }

private def asRecheckArtifact (a : CellsArtifact) : Recheck.Artifact :=
  { src := a.src, checked := a.checked, lam := a.lam, anf := a.anf, fir := a.fir,
    own := dummyOwnProg, cfg := a.cfg.base, lowered := a.lowered.runtime,
    xv := a.xv, xl := a.xl, backend := a.backend, roots := a.roots }

private theorem cellsBytes_root0_of_head {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact} {r : Root}
    (hfront : runCellsFront cfg P c E nUser diags ll = .ok a.front)
    (hrootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))))
    (hhead : a.roots.head? = some r)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root) :
    ∃ (rootFn wrapFn : Lir.FunId) (sfd : Fir.Fun),
      a.src.roots[0]? = some (r.addr, r.const) ∧
      a.anf.roots[0]? = some rootFn ∧
      a.cfg.base.exports[0]? = some rootFn ∧
      a.fir.exports[0]? = some rootFn ∧
      a.lowered.runtime.roots[0]? = some (wrapFn, r.symbol) ∧
      (Cfg.Rc.NatCells.userSet a.fir a.slow).contains rootFn = true ∧
      a.fir.fun? rootFn = some sfd ∧
      r.params = sfd.params.length := by
  have fp := runCellsFront_parts hfront
  obtain ⟨main, pairs, functions, adm⟩ := runCellsFront_admission hfront
  obtain ⟨-, -, hlowRoots, -, -⟩ := cells_lowerPublic_exact adm fp.lowerPublic
  rw [hrootsEq, List.head?_eq_getElem?] at hhead
  cases hsr : a.src.roots with
  | nil => simp [hsr, Recheck.rootsOf] at hhead
  | cons p0 srRest =>
    cases hce : a.cfg.base.exports with
    | nil => simp [hsr, hce, Recheck.rootsOf] at hhead
    | cons rootFn ceRest =>
      cases hlr : a.lowered.runtime.roots with
      | nil => simp [hsr, hce, hlr, Recheck.rootsOf] at hhead
      | cons q0 lrRest =>
        obtain ⟨addr0, const0⟩ := p0
        obtain ⟨wrapFn, sym0⟩ := q0
        simp only [hsr, hce, hlr, List.length_cons, List.range_succ_eq_map, List.zip_cons_cons,
          Recheck.rootsOf, List.getElem?_cons_zero, Option.some.injEq] at hhead
        have hce0 : a.cfg.base.exports[0]? = some rootFn := by simp [hce]
        have hfir0 : a.fir.exports[0]? = some rootFn := by
          have := Cfg.Rc.generate_exports fp.generate
          change a.cfg.base.exports = a.fir.exports at this
          rw [← this]; exact hce0
        have hbox := boxRun_exports_ctors_size a.optFir
        have hanf0 : a.anf.roots[0]? = some rootFn := by
          have hf1 := (Fir.Proof.lowerArr_fields fp.fir).2.1
          change a.rawFir.exports = a.anf.roots at hf1
          rw [← hf1]
          have h1 : a.fir.exports = a.rawFir.exports := by
            have e1 : a.fir = Own.Plain.plainLowerFir a.boxedFir := fp.firEq
            have e2 : a.boxedFir = Cfg.Rc.NatCells.Box.run a.optFir := fp.boxedFirEq
            have e3 : a.optFir = Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir := fp.optFirEq
            rw [e1]; change a.boxedFir.exports = _
            rw [e2, hbox.1, e3, Own.Plain.FirOpt.runRaw_exports]
          rwa [← h1]
        have huser : (Cfg.Rc.NatCells.userSet a.fir a.slow).contains rootFn = true :=
          userSet_of_export (List.mem_of_getElem? hfir0) (hnotLib0 rootFn hfir0)
        obtain ⟨sfd, hsfd⟩ := cellsFront_export_fun? hfront (List.mem_of_getElem? hfir0)
        have hltFir : rootFn < a.fir.size := by
          have hrawLt : rootFn < a.rawFir.size := by
            have hs1 := (Fir.Proof.lowerArr_fields fp.fir).1
            change a.rawFir.size = a.anf.size at hs1
            rw [hs1]
            exact (Fir.Proof.lowerArr_ok fp.fir).2.2.2.1 rootFn (List.mem_of_getElem? hanf0)
          have e1 : a.fir = Own.Plain.plainLowerFir a.boxedFir := fp.firEq
          have e2 : a.boxedFir = Cfg.Rc.NatCells.Box.run a.optFir := fp.boxedFirEq
          have e3 : a.optFir = Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir := fp.optFirEq
          rw [e1]; change rootFn < a.boxedFir.size
          rw [e2, hbox.2.2, e3]
          exact Nat.lt_of_lt_of_le hrawLt (Own.Plain.FirOpt.runRaw_size_le a.rawFir)
        have hcfgP : cfgParams a.cfg.base rootFn = sfd.params.length := by
          obtain ⟨fd, _, hfd, _, source, body, hsource, _, hfdEq, _, _⟩ :=
            Cfg.Rc.generate_entry fp.generate hltFir
          change a.cfg.base.fun? rootFn = some fd at hfd
          rw [hsfd] at hsource; cases hsource
          change fd = Cfg.Rc.lowerFunction a.fir.size rootFn sfd body a.fir.ctors at hfdEq
          unfold cfgParams; rw [hfd, hfdEq]
          let bodySkel := Cfg.Rc.skeleton a.fir.size (sfd.vars + Own.Plain.slotBound body) body
            a.fir.ctors sfd.vars
          obtain ⟨t, ht⟩ := Cfg.Proof.impl_head (Cfg.Proof.function_impl rootFn
            { Own.immFun sfd with
              body := bodySkel
              vars := sfd.vars + Own.Plain.slotBound body + Cfg.Rc.actionCount body })
          have hhd : (Cfg.Rc.lowerFunction a.fir.size rootFn sfd body a.fir.ctors).blocks.head? =
              some { params := (Own.immFun sfd).params.zip (Own.immFun sfd).sig.params,
                     body := Cfg.Proof.spine bodySkel, term := t } := by
            rw [List.head?_eq_getElem?]
            simpa [Cfg.Rc.lowerFunction, Cfg.Fun.block?, bodySkel] using ht
          simp only [Option.map_some, Option.getD_some, Cfg.Fun.params]; rw [hhd]; simp [Own.immFun]
        have haddr : r.addr = addr0 := by rw [← hhead]
        have hconst : r.const = const0 := by rw [← hhead]
        have hsym : r.symbol = sym0 := by rw [← hhead]
        have hpar : r.params = cfgParams a.cfg.base rootFn := by rw [← hhead]
        exact ⟨rootFn, wrapFn, sfd, by simp [haddr, hconst], hanf0, rfl, hfir0,
          by simp [hsym], huser, hsfd, hpar.trans hcfgP⟩

private theorem soundCells_bytes_common {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (hf : runCellsFront cfg P c E nUser diags ll = .ok a.front)
    (hrootsEq : a.roots = Recheck.rootsOf cfg a.src a.cfg.base a.lowered.runtime
      ((List.range a.src.roots.length).zip
        (a.src.roots.zip (a.cfg.base.exports.zip a.lowered.runtime.roots))))
    {prog' : Lir.Program} {entryFn : Lir.FunId}
    (hw : wrapCellsBytesProgram a.front = some (prog', entryFn))
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : (if cellsHasArray a.src a.checked then cellsByteArrLayoutOk a ids
      else cellsByteListLayoutOk a ids) = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    {L : LinkedAt} {r0 : Linked.Root} {textSize : Nat}
    (hD : L.linked.driver.Ok textSize) (hsite : L.rootDriver.Ok textSize)
    {cmBack : Nat → Nat}
    (hsimInit : Sim (Lifted Backend.StackFinal) cmBack
      (fun k => Lir.eval { prog' with main := a.lowered.runtime.init } k
        [L.linked.driver.size, L.linked.driver.budget] L.linked.driver.lirMem L.linked.driver.ctx)
      L.linked.initCall)
    (hsimEntry : ∀ (w : Word) (mem'' : Memory) (bytes_m : Word → UInt8),
      Xv.Stacking.Proof.EntryBase (L.rootDriver.core [w] bytes_m) L.rootDriver.ret
        mem'' L.rootDriver.ctx →
      Sim (Lifted Backend.StackFinal) cmBack
        (fun k => Lir.eval { prog' with main := entryFn } k [w] mem'' L.linked.driver.ctx)
        (fun k => rootCallWords L r0 [w] bytes_m k))
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ (vBa : Src.Value),
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult (treeViewOf a.anf.ctors (fun _ => r0.ty)) 0 (srcObsCells a.src a.checked v))
        (behaviour fun k => callCellsBytes L r0 bs k) := by
  have fp := runCellsFront_parts hf
  obtain ⟨main, pairs, functions, adm⟩ := runCellsFront_admission hf
  obtain ⟨rootFn, wrapFn, sfd, hsrc0, hanf0, hce0, hfir0, -, huser, hsfd, hparEq⟩ :=
    cellsBytes_root0_of_head hf hrootsEq hhead hnotLib0
  obtain ⟨hrp1, _⟩ := rootByteArrayIds?_spec hids
  have hsfd1 : sfd.params.length = 1 := hparEq.symm.trans hrp1
  have hctxLo : 64 ≤ L.linked.driver.ctx.toNat := driver_ctx_ge_64 hD
  have hent := entries rootFn hfir0 adm
  cases harr : cellsHasArray a.src a.checked with
  | true =>
    simp only [harr, ↓reduceIte] at hlay
    have hlayR : Exe.byteArrLayoutOk (asRecheckArtifact a) ids = true := hlay
    obtain ⟨hHA, hPins, hW8, hBa, hArrP, hNilP, hConsP⟩ := byteArrLayoutOk_unpack hlayR
    obtain ⟨vBa, hvBa, -⟩ := srcByteArray?_vr_arr (G := fun _ _ => False)
      hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
    have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.src a.checked) G
        vBa (Anf.lamOfFO (anfByteArr bs)) := fun G => by
      obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr_arr (G := G)
        hHA hPins hW8 hBa hArrP hNilP hConsP pArr pList bs
      rw [hvBa] at hvBa'; cases hvBa'; rw [lamOfFO_anfByteArr]; exact hvr'
    have hSrcFir := src_fir_cells_bytes hf hsrc0 hanf0 hids hsfd hsfd1
      (isFirstOrderVal_anfByteArr bs) hvrAll (arrVR_anfByteArr a.anf bs)
    obtain ⟨_, hSimBack⟩ := callCellsBytes_of_eval hf (pairs := pairs) hw hD hsite
      hsimInit hsimEntry (bs := bs)
      (cFir := fun k => Fir.run a.fir k rootFn [firByteArr bs])
      fun hready0 hextent hlayBs =>
        ⟨_, cellsBytesArrEntry_sim_fir hf adm hent harr hw hce0 huser hsfd hsfd1
          rfl hctxLo hready0 hextent hlayBs⟩
    have hFirX86 := hSimBack.refines (Fir.run_mono a.fir rootFn [firByteArr bs])
      (callCellsBytes_mono L r0 bs)
    exact ⟨vBa, hsrc0, hvBa, compose_source_cells_viewed hSrcFir hFirX86⟩
  | false =>
    simp only [harr, Bool.false_eq_true, ↓reduceIte] at hlay
    have hlayR : Exe.byteListLayoutOk (asRecheckArtifact a) ids = true := hlay
    obtain ⟨nilInfo, consInfo, hNilK, hConsK, hNilKey, hNilNN, hNilTag, hNilAr, hNilFl,
      hConsKey, hConsNN, hConsTag, hConsAr, hConsFl, hConsNobj, hConsNsc, hConsFk⟩ :=
      byteListLayoutOk_ctors hlayR
    have hctorsEq : a.cfg.base.ctors = a.anf.ctors := by
      have hbox := boxRun_exports_ctors_size a.optFir
      have c0 : a.cfg.base.ctors = a.fir.ctors := Cfg.Rc.generate_ctors fp.generate
      have e1 : a.fir = Own.Plain.plainLowerFir a.boxedFir := fp.firEq
      have e2 : a.boxedFir = Cfg.Rc.NatCells.Box.run a.optFir := fp.boxedFirEq
      have e3 : a.optFir = Own.Plain.FirOpt.runRaw cfg.copyGate a.rawFir := fp.optFirEq
      have c4 : a.rawFir.ctors = a.anf.ctors := (Fir.Proof.lowerArr_fields fp.fir).2.2.1
      rw [c0, e1]; change a.boxedFir.ctors = _
      rw [e2, hbox.2.1, e3, Own.Plain.FirOpt.runRaw_ctors, c4]
    obtain ⟨vBa, hvBa, -⟩ := srcByteArray?_vr (G := fun _ _ => False) hlayR pArr pList bs
    have hvrAll : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram a.src a.checked) G
        vBa (Anf.lamOfFO (anfByteList ids bs)) := fun G => by
      obtain ⟨vBa', hvBa', hvr'⟩ := srcByteArray?_vr (G := G) hlayR pArr pList bs
      rw [hvBa] at hvBa'; cases hvBa'; rw [lamOfFO_anfByteList]; exact hvr'
    have harrVR := arrVR_anfByteList (hctorsEq ▸ hNilK) hNilAr (hctorsEq ▸ hConsK) hConsAr bs
    have hSrcFir := src_fir_cells_bytes hf hsrc0 hanf0 hids hsfd hsfd1
      (isFirstOrderVal_anfByteList ids bs) hvrAll harrVR
    obtain ⟨_, hSimBack⟩ := callCellsBytes_of_eval hf (pairs := pairs) hw hD hsite
      hsimInit hsimEntry (bs := bs)
      (cFir := fun k => Fir.run a.fir k rootFn [Rt.Proof.firByteList nilInfo consInfo bs])
      fun hready0 hextent hlayBs =>
        ⟨_, cellsBytesListEntry_sim_fir hf adm hent harr hw hce0 huser hsfd hsfd1
          (hNilKey.symm ▸ hNilK) hNilNN hNilTag hNilAr hNilFl
          (hConsKey.symm ▸ hConsK) hConsNN hConsTag hConsAr hConsFl hConsNobj hConsNsc hConsFk
          (by rw [hNilKey]; exact fun h => Key.CtorKey.noConfusion h)
          (by rw [hConsKey]; exact fun h => Key.CtorKey.noConfusion h)
          rfl hctxLo hready0 hextent hlayBs⟩
    have hFirX86 := hSimBack.refines
      (Fir.run_mono a.fir rootFn [Rt.Proof.firByteList nilInfo consInfo bs])
      (callCellsBytes_mono L r0 bs)
    exact ⟨vBa, hsrc0, hvBa, compose_source_cells_viewed hSrcFir hFirX86⟩

/-- **End-to-end unoptimized counted-cells `--stdin` soundness (`runCellsBytes`)** for
`X86.Exe.CellsBytes.callCellsBytes`. -/
theorem soundCells_bytes_at {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runCellsBytes cfg P c E nUser diags ll = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : (if cellsHasArray a.src a.checked then cellsByteArrLayoutOk a ids
      else cellsByteListLayoutOk a ids) = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    {L : LinkedAt} {r0 : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r0.symbol = r.symbol)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ (vBa : Src.Value),
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult (treeViewOf a.anf.ctors (fun _ => r0.ty)) 0 (srcObsCells a.src a.checked v))
        (behaviour fun k => callCellsBytes L r0 bs k) := by
  obtain ⟨prog', entryFn, hp⟩ := runCellsBytes_parts h
  have hrootsEq := runCellsBytes_roots_eq h
  obtain ⟨_, _, _, -, -, -, -, hlr0, -, -, -⟩ :=
    cellsBytes_root0_of_head hp.frontOk hrootsEq hhead hnotLib0
  obtain ⟨_, _, sym', _, _, -, hlr0', hneInit, -, -, -, -, -, -, -, hEntryIdx, _,
    hEntryFunc, hother, -, -, -⟩ := wrapCellsBytesProgram_spec hp.wrap
  change a.lowered.runtime.roots[0]? = some (_, sym') at hlr0'
  rw [hlr0] at hlr0'; simp only [Option.some.injEq, Prod.mk.injEq] at hlr0'
  obtain ⟨_, rfl⟩ := hlr0'
  obtain ⟨hinitF, hinitLt⟩ := cells_lowerPublic_init hp.frontParts.lowerPublic
  have hinitF' : prog'.funcs[a.lowered.runtime.init]? = some Rt.Procs.cxInit :=
    (hother _ hinitLt (Ne.symm hneInit)).trans hinitF
  have hinitLt' : a.lowered.runtime.init < a.lowered.runtime.program.funcs.size := hinitLt
  have hEntryIdx' : entryFn = a.lowered.runtime.program.funcs.size := hEntryIdx
  have hneEntryInit : a.lowered.runtime.init ≠ entryFn := by
    rw [hEntryIdx']; exact Nat.ne_of_lt hinitLt'
  have hEntryConv : ∃ ef, prog'.funcs[entryFn]? = some ef ∧ ef.conv = .sysvExport r.symbol := by
    refine ⟨_, hEntryFunc, ?_⟩
    split <;> rfl
  obtain ⟨ef, hEF, hEFconv⟩ := hEntryConv
  obtain ⟨xi, hxi, hxic, -⟩ := Backend.xl_funcFor hp.select hp.validate hinitF'
  obtain ⟨xf, hxf, hxfc, -⟩ := Backend.xl_funcFor hp.select hp.validate hEF
  let bcfg := cellsBytesBackendConfig cfg a.front entryFn c.base
  have hinitReps : bcfg.reps a.lowered.runtime.init = some [.word, .word] := by
    simp only [bcfg, cellsBytesBackendConfig, CellsFront.repsBytes, beq_eq_false_iff_ne.mpr hneEntryInit,
      Bool.false_eq_true, ↓reduceIte]
    exact cellsReplay_reps_init hp.frontParts.lowerPublic
  have hentryReps : bcfg.reps entryFn = some [.word] := by
    simp [bcfg, cellsBytesBackendConfig, CellsFront.repsBytes]
  let D := L.linked.driver
  refine soundCells_bytes_common hp.frontOk hrootsEq hp.wrap hhead hids hlay hnotLib0 entries
    hD hsite (cmBack := fun k => (a.backend.stacked.program.blocks.size + 1) * (2 * k + 1))
    ?_ ?_ pArr pList bs
  · have hinv₀ : EntryInv { a.xl with main := a.lowered.runtime.init } bcfg.reps
        (D.core [D.size, D.budget] D.initBytes) D.ret [D.size, D.budget] D.lirMem D.ctx :=
      { toEntryBase := X86.Driver.entryBase_init hD _
        args := by simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]; rfl
        fit := by simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]
                  exact X86.Driver.argsFit_words _ }
    show Sim _ _ _ (fun k => L.linked.initCall k)
    simpa only [X86.Linked.initCall, hobj, hinitSym] using
      Backend.call_sim_exportFor hp.select hp.validate hp.emit hp.apart hxi hxic
        [D.size, D.budget] D.lirMem D.ctx (D.core [D.size, D.budget] D.initBytes)
        D.base D.ret D.flags hinv₀ hD.retOut
  · intro w mem'' bytes_m hbase
    have hinv : EntryInv { a.xl with main := entryFn } bcfg.reps
        (L.rootDriver.core [w] bytes_m) L.rootDriver.ret [w] mem'' L.linked.driver.ctx :=
      { toEntryBase := hbase
        args := by simp only [mainReps, hxf, Xv.Stacking.exportReps, hentryReps, Option.getD_some]; rfl
        fit := by simp only [mainReps, hxf, Xv.Stacking.exportReps, hentryReps, Option.getD_some]
                  exact argsFit_words_replicate 1 _ }
    exact (Backend.call_sim_exportFor hp.select hp.validate hp.emit hp.apart hxf (hxfc.trans hEFconv)
      [w] mem'' L.linked.driver.ctx (L.rootDriver.core [w] bytes_m)
      L.rootDriver.base L.rootDriver.ret L.rootDriver.flags hinv hsite.retOut).ofEq
      (fun _ => rfl) (fun k => by simp only [rootCallWords, hobj, hrSym])

/-- **End-to-end optimized + GC-compacted counted-cells `--stdin` soundness (`runOptCellsBytes`)**
for `X86.Exe.CellsBytes.callCellsBytes`. -/
theorem soundOptCells_bytes_at {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {a : CellsArtifact}
    (h : runOptCellsBytes cfg P c E nUser diags ll = .ok a)
    {r : Root} {ids : Exe.ByteArrayIds}
    (hhead : a.roots.head? = some r)
    (hids : Exe.rootByteArrayIds? a.src r = some ids)
    (hlay : (if cellsHasArray a.src a.checked then cellsByteArrLayoutOk a ids
      else cellsByteListLayoutOk a ids) = true)
    (hnotLib0 : ∀ root, a.fir.exports[0]? = some root →
      ∀ op ∈ Rt.NatCells.natPrims, a.slow.entry op ≠ some root)
    (entries : ∀ rootFn, a.fir.exports[0]? = some rootFn →
      CellsReplayBytesEntriesCover cfg ll a rootFn)
    {L : LinkedAt} {r0 : Linked.Root}
    (hobj : L.linked.object = a.backend.object)
    (hinitSym : L.linked.init = Rt.Procs.initSymbol)
    (hrSym : r0.symbol = r.symbol)
    (hD : L.linked.driver.Ok a.backend.encoded.text.size)
    (hsite : L.rootDriver.Ok a.backend.encoded.text.size)
    (pArr pList : Src.Slot) (bs : List UInt8) :
    ∃ (vBa : Src.Value),
      a.src.roots[0]? = some (r.addr, r.const) ∧
      srcByteArray? a.src ids pArr pList bs = some vBa ∧
      Behaviour.Refines Eq
        (behaviour fun k => (Src.run a.src k r.const [vBa]).bind fun v =>
          Sem.viewResult (treeViewOf a.anf.ctors (fun _ => r0.ty)) 0 (srcObsCells a.src a.checked v))
        (behaviour fun k => callCellsBytes L r0 bs k) := by
  obtain ⟨prog', entryFn, hp⟩ := runOptCellsBytes_parts h
  have hrootsEq := runOptCellsBytes_roots_eq h
  obtain ⟨_, _, _, -, -, -, -, hlr0, -, -, -⟩ :=
    cellsBytes_root0_of_head hp.frontOk hrootsEq hhead hnotLib0
  obtain ⟨_, _, sym', _, _, -, hlr0', hneInit, -, -, -, -, -, -, -, hEntryIdx, hProgSz,
    hEntryFunc, hother, -, -, -⟩ := wrapCellsBytesProgram_spec hp.wrap
  change a.lowered.runtime.roots[0]? = some (_, sym') at hlr0'
  rw [hlr0] at hlr0'; simp only [Option.some.injEq, Prod.mk.injEq] at hlr0'
  obtain ⟨_, rfl⟩ := hlr0'
  obtain ⟨hinitF, hinitLt⟩ := cells_lowerPublic_init hp.frontParts.lowerPublic
  have hinitF' : prog'.funcs[a.lowered.runtime.init]? = some Rt.Procs.cxInit :=
    (hother _ hinitLt (Ne.symm hneInit)).trans hinitF
  have hEntryConv : ∃ ef, prog'.funcs[entryFn]? = some ef ∧ ef.conv = .sysvExport r.symbol :=
    ⟨_, hEntryFunc, by split <;> rfl⟩
  obtain ⟨ef, hEF, hEFconv⟩ := hEntryConv
  have hinitLt' : a.lowered.runtime.init < a.lowered.runtime.program.funcs.size := hinitLt
  have hEntryIdx' : entryFn = a.lowered.runtime.program.funcs.size := hEntryIdx
  have hProgSz' : prog'.funcs.size = a.lowered.runtime.program.funcs.size + 1 := hProgSz
  have hneEntryInit : a.lowered.runtime.init ≠ entryFn := by
    rw [hEntryIdx']; exact Nat.ne_of_lt hinitLt'
  have hinitLtP : a.lowered.runtime.init < prog'.funcs.size :=
    Nat.lt_trans hinitLt' (by rw [hProgSz']; exact Nat.lt_succ_self _)
  have hEntryLtP : entryFn < prog'.funcs.size := by
    rw [hEntryIdx', hProgSz']; exact Nat.lt_succ_self _
  have hinitS := stubCellsProgram_get_sysvExport hinitF' rfl
  have hEntryS := stubCellsProgram_get_sysvExport hEF hEFconv
  have hinitLtS : a.lowered.runtime.init < (stubCellsProgram prog').funcs.size := by
    rw [stubCellsProgram, Recheck.NatCells.stubCellsProgram, Lir.Gc.stubUnreachable_size]; exact hinitLtP
  have hEntryLtS : entryFn < (stubCellsProgram prog').funcs.size := by
    rw [stubCellsProgram, Recheck.NatCells.stubCellsProgram, Lir.Gc.stubUnreachable_size]; exact hEntryLtP
  obtain ⟨Gi, hGi, hGiconv, -⟩ := OptReplay.optStage_func hp.optStage hinitS
  obtain ⟨Ge, hGe, hGeconv, -⟩ := OptReplay.optStage_func hp.optStage hEntryS
  obtain ⟨init', Gi', hmapInit, hGi', hGi'conv, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hGi hGiconv
  obtain ⟨entry', Ge', hmapEntry, hGe', hGe'conv, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hGe (hGeconv.trans hEFconv)
  have hsel' : Xv.Select.selectFor cfg.isa (Lir.Gc.compactExports a.optLir).1 = .ok a.xv := by
    rw [hp.compact]; exact hp.select
  obtain ⟨xi, hxi, hxic, -⟩ := Backend.xl_funcFor hsel' hp.validate hGi'
  obtain ⟨xf, hxf, hxfc, -⟩ := Backend.xl_funcFor hsel' hp.validate hGe'
  let bcfg := cellsOptBytesBackendConfig cfg a.front entryFn c.cells.base a.gcMap
  have hgcEq : a.gcMap = (Lir.Gc.compactExports a.optLir).2 := by rw [hp.compact]
  have hinitReps : bcfg.reps init' = some [.word, .word] := by
    simp only [bcfg, cellsOptBytesBackendConfig, hgcEq]
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmapInit]
    simp only [CellsFront.repsBytes, beq_eq_false_iff_ne.mpr hneEntryInit, Bool.false_eq_true,
      ↓reduceIte]
    exact cellsReplay_reps_init hp.frontParts.lowerPublic
  have hentryReps : bcfg.reps entry' = some [.word] := by
    simp only [bcfg, cellsOptBytesBackendConfig, hgcEq]
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmapEntry]
    simp [CellsFront.repsBytes]
  let D := L.linked.driver
  refine soundCells_bytes_common hp.frontOk hrootsEq hp.wrap hhead hids hlay hnotLib0 entries
    hD hsite (cmBack := fun k => Lir.Opt.traceClock c.trace
      ((a.backend.stacked.program.blocks.size + 1) * (2 * k + 1)))
    ?_ ?_ pArr pList bs
  · have hinv₀ : EntryInv { a.xl with main := init' } bcfg.reps
        (D.core [D.size, D.budget] D.initBytes) D.ret [D.size, D.budget] D.lirMem D.ctx :=
      { toEntryBase := X86.Driver.entryBase_init hD _
        args := by simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]; rfl
        fit := by simp only [mainReps, hxi, Xv.Stacking.exportReps, hinitReps, Option.getD_some]
                  exact X86.Driver.argsFit_words _ }
    have hsim := OptReplay.call_sim_export_optStage_gc hp.optStage hinitLtS hGi hGiconv hmapInit
      hsel' hp.validate hp.emit hp.apart hxi (hxic.trans hGi'conv)
      [D.size, D.budget] D.lirMem D.ctx (D.core [D.size, D.budget] D.initBytes)
      D.base D.ret D.flags hinv₀ hD.retOut
    have hev : ∀ k, Lir.eval { stubCellsProgram prog' with main := a.lowered.runtime.init } k
        [D.size, D.budget] D.lirMem D.ctx =
        Lir.eval { prog' with main := a.lowered.runtime.init } k
        [D.size, D.budget] D.lirMem D.ctx :=
      fun k => stubCellsProgram_eval_sysvExport hinitF' rfl k _ _ _
    show Sim _ _ _ (fun k => L.linked.initCall k)
    simpa only [X86.Linked.initCall, hobj, hinitSym, hev] using hsim
  · intro w mem'' bytes_m hbase
    have hinv : EntryInv { a.xl with main := entry' } bcfg.reps
        (L.rootDriver.core [w] bytes_m) L.rootDriver.ret [w] mem'' L.linked.driver.ctx :=
      { toEntryBase := hbase
        args := by simp only [mainReps, hxf, Xv.Stacking.exportReps, hentryReps, Option.getD_some]; rfl
        fit := by simp only [mainReps, hxf, Xv.Stacking.exportReps, hentryReps, Option.getD_some]
                  exact argsFit_words_replicate 1 _ }
    have hsim := OptReplay.call_sim_export_optStage_gc hp.optStage hEntryLtS hGe (hGeconv.trans hEFconv) hmapEntry
      hsel' hp.validate hp.emit hp.apart hxf (hxfc.trans hGe'conv)
      [w] mem'' L.linked.driver.ctx (L.rootDriver.core [w] bytes_m)
      L.rootDriver.base L.rootDriver.ret L.rootDriver.flags hinv hsite.retOut
    have hev : ∀ k, Lir.eval { stubCellsProgram prog' with main := entryFn } k
        [w] mem'' D.ctx =
        Lir.eval { prog' with main := entryFn } k [w] mem'' D.ctx :=
      fun k => stubCellsProgram_eval_sysvExport hEF hEFconv k _ _ _
    exact hsim.ofEq (fun k => (hev k).symm) (fun k => by simp only [rootCallWords, hobj, hrSym])

end IxCC.Recheck.RcReplay
