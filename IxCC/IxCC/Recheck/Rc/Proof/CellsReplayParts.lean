import IxCC.Recheck.Rc.CellsReplay
import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Cfg.Rc.Proof.Array.CellsSound
import IxCC.Recheck.OptReplay
import IxCC.Recheck.Proof.Parts
import IxCC.Backend.Proof.Emit
import IxCC.Backend.Proof.Exports
import IxCC.Backend.Proof.Funcs
import IxCC.Lir.Proof.Opt.Trace
import IxCC.Lir.Proof.Gc

/-! # Decomposition of Certified Counted-Cells Replay (`IxCC.Recheck.Rc.Proof.CellsReplayParts`)

Unpacks an accepted counted-cells replay (`runCellsFront`, `runCells`, `runOptCells`) into the
exact proof hypotheses consumed by `CellsAdmission`, `CellsSound`, `OptReplay`, and downstream
grounding and executable soundness theorems:

* `CellsFrontParts` & `runCellsFront_parts`: all front-half equations (`Recheck.front`,
  `Lam.erase`, `Recheck.anfOf`, `Fir.lowerArr`, `FirOpt.runRaw`, `Box.run`, `plainLowerFir`,
  `admitNatCells`, `Cfg.Rc.generate`, `checkScopedProgramN true`, `NatLib.slowChecked`, and
  `ArrayInline.lowerPublic … true slow`).
* `runCellsFront_admission`, `runCells_admission`, `runOptCells_admission`: extract
  `CellsAdmission` directly from an accepted replay.
* `CellsParts` & `runCells_parts`: unoptimized backend witness (`Xv.Select.select`,
  `Xv.Validate.run`, `Backend.emit`, `Backend.SymbolsApart`).
* `CellsOptParts` & `runOptCells_parts`: optimized backend witness (`Lir.Opt.replayTrace`,
  `Lir.Gc.compactExports`, `Xv.Select.selectFor`, `Xv.Validate.run`, `Backend.emit`,
  `Backend.SymbolsApart`).
* `cellsReplay_reps_init`, `cellsReplay_reps_ge_base`,
  `runCells_{init,rootWrapper,placedExport}_func`, and
  `runOptCells_{init,rootWrapper,placedExport}_func`: exact export lookup, calling convention,
  parameter arity, and `ArgRep` equalities for `cx_init`, root wrappers, and `placedExport`s. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Cfg.Rc.Proof.Array.Cells
  (CellsAdmission cellsBase cells_lowerPublic_exact cells_lowerPublic_parts
   cells_lowerNative_parts cells_accepted_init rootArity)
open IxCC.Cfg.Rc.Native.Spec (layoutOf consumed)

/-! ## Section 1: Front-half decomposition (`runCellsFront_parts`) -/

/-- Full step-by-step witness of an accepted `runCellsFront` replay. -/
structure CellsFrontParts (cfg : Config) (P : Src.Program) (c : CellsCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : Rt.Rc.Array.ListLayout) (f : CellsFront) : Prop where
  front : Recheck.front cfg P c.base = .ok (f.src, f.checked)
  erase : ∃ st, Lam.erase f.src f.checked = .ok (f.lam, st)
  anf : Recheck.anfOf c.base f.src f.lam Recheck.NatCells.cellsMaxBackWork = .ok f.anf
  fir : Fir.lowerArr f.anf = .ok f.rawFir
  optFirEq : f.optFir = Own.Plain.FirOpt.runRaw cfg.copyGate f.rawFir
  boxedFirEq : f.boxedFir = Cfg.Rc.NatCells.Box.run f.optFir
  firEq : f.fir = Own.Plain.plainLowerFir f.boxedFir
  admit : Own.Plain.Certificate.admitNatCells f.fir c.own = .ok f.admittedOwn
  generate : Cfg.Rc.generate f.fir f.admittedOwn.bodies = some f.cfg
  scopedOk : Cfg.Rc.checkScopedProgramN true f.fir f.admittedOwn.bodies f.cfg
    f.admittedOwn.borrows f.admittedOwn.uniqs = true
  slowChecked : NatLib.slowChecked f.fir E nUser diags = .ok f.slow
  lowerPublic : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
    f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered
  entriesEq : f.natLibEntries = E
  nUserEq : f.nUser = nUser

/-- Unpack an accepted `runCellsFront` into every front-half step equation. -/
theorem runCellsFront_parts {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {f : CellsFront}
    (h : runCellsFront cfg P c E nUser diags ll = .ok f) :
    CellsFrontParts cfg P c E nUser diags ll f := by
  unfold runCellsFront at h
  simp only [Except.mapError, bind, Except.bind, pure, Except.pure,
    throw, throwThe, MonadExceptOf.throw] at h
  cases hfr : Recheck.front cfg P c.base with
  | error e => simp [hfr] at h
  | ok sc =>
    obtain ⟨src, checked⟩ := sc
    simp only [hfr] at h
    cases her : Lam.erase src checked with
    | error e => simp [her] at h
    | ok ls =>
      obtain ⟨lam, st⟩ := ls
      simp only [her] at h
      cases hanf : Recheck.anfOf c.base src lam Recheck.NatCells.cellsMaxBackWork with
      | error e => simp [hanf] at h
      | ok anf =>
        simp only [hanf] at h
        cases hfir : Fir.lowerArr anf with
        | error e => simp [hfir] at h
        | ok rawFir =>
          simp only [hfir] at h
          generalize hopt : Own.Plain.FirOpt.runRaw cfg.copyGate rawFir = optFir at h
          generalize hbox : Cfg.Rc.NatCells.Box.run optFir = boxedFir at h
          generalize hfirE : Own.Plain.plainLowerFir boxedFir = fir at h
          cases hadm : Own.Plain.Certificate.admitNatCells fir c.own with
          | error e => simp [hadm] at h
          | ok admittedOwn =>
            simp only [hadm] at h
            cases hgen : Cfg.Rc.generate fir admittedOwn.bodies with
            | none => simp [hgen] at h
            | some cand =>
              simp only [hgen] at h
              cases hsc : Cfg.Rc.checkScopedProgramN true fir admittedOwn.bodies cand
                  admittedOwn.borrows admittedOwn.uniqs with
              | false => simp [hsc] at h
              | true =>
                simp only [hsc, ↓reduceIte] at h
                cases hslow : NatLib.slowChecked fir E nUser diags with
                | error e => simp [hslow] at h
                | ok slow =>
                  simp only [hslow] at h
                  cases hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } fir
                      admittedOwn.bodies cand admittedOwn.borrows admittedOwn.uniqs
                      ll true slow with
                  | error e => simp [hlow] at h
                  | ok lowered =>
                    simp only [hlow, Except.ok.injEq] at h
                    subst f
                    exact
                      { front := hfr
                        erase := ⟨st, her⟩
                        anf := hanf
                        fir := hfir
                        optFirEq := hopt.symm
                        boxedFirEq := hbox.symm
                        firEq := hfirE.symm
                        admit := hadm
                        generate := hgen
                        scopedOk := hsc
                        slowChecked := hslow
                        lowerPublic := hlow
                        entriesEq := rfl
                        nUserEq := rfl }

/-- Extract `CellsAdmission` directly from an accepted `runCellsFront`. -/
theorem runCellsFront_admission {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {f : CellsFront}
    (h : runCellsFront cfg P c E nUser diags ll = .ok f) :
    ∃ main pairs functions,
      CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
        ll f.slow main pairs functions :=
  CellsAdmission.of_lowerPublic (runCellsFront_parts h).lowerPublic

/-- Combined `CellsAdmission` and `cells_lowerPublic_exact` from an accepted `runCellsFront`. -/
theorem runCellsFront_lowerPublic_exact {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {f : CellsFront}
    (h : runCellsFront cfg P c E nUser diags ll = .ok f) :
    ∃ main pairs functions,
      CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
        ll f.slow main pairs functions ∧
      let rs := Cfg.Rc.ArrayInline.cellsUserRoots f.slow
        (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } f.cfg)
      f.lowered.runtime.program.funcs =
        (cellsBase f.cfg
          (Cfg.Rc.Proof.Array.Cells.cellsInstFuncs f.fir f.cfg f.admittedOwn.borrows f.slow
            functions) main ll).funcs ++
        (Cfg.Rc.Proof.Array.Cells.cellsRootFuncs (layoutOf f.cfg) (consumed f.cfg pairs) rs ++
          [Cfg.Rc.Public.dropWrapper (layoutOf f.cfg).decProc]).toArray ∧
      f.lowered.runtime.program.main = (cellsBase f.cfg functions main ll).funcs.size ∧
      f.lowered.runtime.roots =
        Cfg.Rc.NatCells.wrappedRoots (cellsBase f.cfg functions main ll).funcs.size rs ∧
      f.lowered.runtime.init = (layoutOf f.cfg).init ∧
      f.lowered.drop = (cellsBase f.cfg functions main ll).funcs.size + 2 * rs.length := by
  have hp := runCellsFront_parts h
  obtain ⟨main, pairs, functions, adm⟩ := CellsAdmission.of_lowerPublic hp.lowerPublic
  exact ⟨main, pairs, functions, adm, cells_lowerPublic_exact adm hp.lowerPublic⟩

/-! ## Section 2: Unoptimized replay decomposition (`runCells_parts`) -/

private theorem backendCheckSymbols_of_recheck {es : List Xv.Stacking.Export}
    (hsym : Recheck.checkSymbols es = .ok ()) :
    Backend.checkSymbols es = .ok () := by
  unfold Recheck.checkSymbols at hsym
  unfold Backend.checkSymbols
  split at hsym
  · rename_i hs0
    simp only [Recheck.sharedSymbol?] at hs0
    rw [hs0]
    rfl
  · cases hsym

/-- Full witness of an accepted unoptimized `runCells` replay. -/
structure CellsParts (cfg : Config) (P : Src.Program) (c : CellsCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : Rt.Rc.Array.ListLayout) (a : CellsArtifact) : Prop where
  frontOk : runCellsFront cfg P c E nUser diags ll = .ok a.front
  frontParts : CellsFrontParts cfg P c E nUser diags ll a.front
  optLirEq : a.optLir = a.lowered.runtime.program
  compactLirEq : a.compactLir = a.lowered.runtime.program
  select : Xv.Select.selectFor cfg.isa a.lowered.runtime.program = .ok a.xv
  validate : Xv.Validate.run (cellsBackendConfig cfg a.front c.base).env a.xv c.base.alloc =
    .ok a.xl
  emit : Backend.emit a.xl (cellsBackendConfig cfg a.front c.base) = .ok a.backend
  apart : Backend.SymbolsApart a.backend

/-- Unpack an accepted `runCells` replay into front, selection, validation, emission, and distinct
export symbol witnesses. -/
theorem runCells_parts {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a) :
    CellsParts cfg P c E nUser diags ll a := by
  unfold runCells at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c E nUser diags ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases hs : Xv.Select.selectFor cfg.isa f.lowered.runtime.program with
    | error e => simp [hs] at h
    | ok xv =>
      simp only [hs] at h
      cases hv : Xv.Validate.program (cellsBackendConfig cfg f c.base).env xv c.base.alloc with
      | error e => simp [hv] at h
      | ok u =>
        cases u
        simp only [hv] at h
        cases ha : Xv.Alloc.applyProgram xv c.base.alloc with
        | error e => simp [ha] at h
        | ok xl =>
          simp only [ha] at h
          cases hl : Backend.lay xl (cellsBackendConfig cfg f c.base) with
          | error e => simp [hl] at h
          | ok triple =>
            obtain ⟨stacked, program, exports⟩ := triple
            simp only [hl] at h
            cases hsym : Recheck.checkSymbols stacked.exports with
            | error e => simp [hsym] at h
            | ok u' =>
              cases u'
              simp only [hsym] at h
              cases hfin : Backend.finish xl.main stacked program exports
                  (cellsProvenance cfg f) with
              | error e => simp [hfin] at h
              | ok backend =>
                simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                subst a
                refine
                  { frontOk := hf
                    frontParts := runCellsFront_parts hf
                    optLirEq := rfl
                    compactLirEq := rfl
                    select := hs
                    validate := by
                      change Xv.Validate.run (cellsBackendConfig cfg f c.base).env xv
                        c.base.alloc = .ok xl
                      unfold Xv.Validate.run
                      rw [hv]
                      exact ha
                    emit := Backend.emit_of_lay_finish rfl hl
                      (backendCheckSymbols_of_recheck hsym) hfin
                    apart := by
                      show (backend.stacked.exports.map (·.symbol)).Nodup
                      rw [Recheck.finish_stacked hfin]
                      exact Recheck.checkSymbols_ok hsym }

/-- Extract `CellsAdmission` from an accepted `runCells` replay. -/
theorem runCells_admission {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a) :
    ∃ main pairs functions,
      CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows a.admittedOwn.uniqs
        ll a.slow main pairs functions :=
  runCellsFront_admission (runCells_parts h).frontOk

/-- Every object accepted by `runCells` admits a valid `X86.Driver`. -/
theorem runCells_driver_exists {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a) :
    ∃ D : X86.Driver, D.Ok a.backend.encoded.text.size := by
  obtain ⟨_, em⟩ := Backend.emit_parts (runCells_parts h).emit
  apply X86.Driver.exists_ok
  rw [← em.encoded, em.stream.textLength]
  exact em.stream.textBound

/-- Unpack an accepted `runCellsPrepared` replay. -/
theorem runCellsPrepared_parts {cfg : Config} {lib : NatLib.Prepared} {c : CellsCert}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runCellsPrepared cfg lib c ll = .ok a) :
    CellsParts cfg lib.input.program c lib.entries lib.nUser lib.diags ll a :=
  runCells_parts h

/-! ## Section 3: Optimized replay decomposition (`runOptCells_parts`) -/

/-- `stubCellsProgram` preserves every `.sysvExport` function verbatim. -/
theorem stubCellsProgram_get_sysvExport {P : Lir.Program} {g : Lir.FunId} {F : Lir.Func}
    {sym : String} (hF : P.funcs[g]? = some F) (hconv : F.conv = .sysvExport sym) :
    (stubCellsProgram P).funcs[g]? = some F := by
  have hreach : (Lir.Gc.reachable (Lir.Gc.exportRoots P) P).contains g = true :=
    (Lir.Gc.reachable_spec _ P).2.1 g (Lir.Gc.mem_exportRoots_of_sysvExport hF hconv)
      (Array.getElem?_eq_some_iff.1 hF).1
  show (Lir.Gc.stubUnreachable (Lir.Gc.exportRoots P) P).funcs[g]? = some F
  rw [Lir.Gc.stubUnreachable_get_of_reached hreach, hF]

/-- `stubCellsProgram` preserves `Lir.eval` identically at every `.sysvExport` entry. -/
theorem stubCellsProgram_eval_sysvExport {P : Lir.Program} {g : Lir.FunId} {F : Lir.Func}
    {sym : String} (hF : P.funcs[g]? = some F) (hconv : F.conv = .sysvExport sym)
    (k : Nat) (args : List X86.Word) (mem : X86.Memory) (ctx : X86.Word) :
    Lir.eval { stubCellsProgram P with main := g } k args mem ctx =
      Lir.eval { P with main := g } k args mem ctx :=
  Lir.Gc.eval_stubUnreachable (fun _ =>
    (Lir.Gc.reachable_spec _ P).2.1 g (Lir.Gc.mem_exportRoots_of_sysvExport hF hconv)
      (Array.getElem?_eq_some_iff.1 hF).1) k args mem ctx

/-- Full witness of an accepted optimized `runOptCells` replay. -/
structure CellsOptParts (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (E : List NatLib.Entry) (nUser : Nat) (diags : List (Option Lam.Prim × String))
    (ll : Rt.Rc.Array.ListLayout) (a : CellsArtifact) : Prop where
  frontOk : runCellsFront cfg P c.cells E nUser diags ll = .ok a.front
  frontParts : CellsFrontParts cfg P c.cells E nUser diags ll a.front
  optStage : OptReplay.optStage
    (OptReplay.optDeny cfg a.cfg.base (stubCellsProgram a.lowered.runtime.program))
    (stubCellsProgram a.lowered.runtime.program) c.trace = .ok a.optLir
  replayTrace : Lir.Opt.replayTrace
    (OptReplay.optDeny cfg a.cfg.base (stubCellsProgram a.lowered.runtime.program))
    (stubCellsProgram a.lowered.runtime.program) c.trace = .ok a.optLir
  compact : Lir.Gc.compactExports a.optLir = (a.compactLir, a.gcMap)
  select : Xv.Select.selectFor cfg.isa a.compactLir = .ok a.xv
  validate : Xv.Validate.run (cellsOptBackendConfig cfg a.front c.cells.base a.gcMap).env
    a.xv c.cells.base.alloc = .ok a.xl
  emit : Backend.emit a.xl (cellsOptBackendConfig cfg a.front c.cells.base a.gcMap) = .ok a.backend
  apart : Backend.SymbolsApart a.backend

/-- Unpack an accepted `runOptCells` replay into front, LIR optimization trace replay, GC
compaction, selection, validation, emission, and distinct export symbol witnesses. -/
theorem runOptCells_parts {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a) :
    CellsOptParts cfg P c E nUser diags ll a := by
  unfold runOptCells at h
  simp only [bind, Except.bind, Except.mapError] at h
  cases hf : runCellsFront cfg P c.cells E nUser diags ll with
  | error e => simp [hf] at h
  | ok f =>
    simp only [hf] at h
    cases ho : OptReplay.optStage
        (OptReplay.optDeny cfg f.cfg.base (stubCellsProgram f.lowered.runtime.program))
        (stubCellsProgram f.lowered.runtime.program) c.trace with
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
              (cellsOptBackendConfig cfg f c.cells.base gcMap).env xv c.cells.base.alloc with
          | error e => simp [hv] at h
          | ok u =>
            cases u
            simp only [hv] at h
            cases ha : Xv.Alloc.applyProgram xv c.cells.base.alloc with
            | error e => simp [ha] at h
            | ok xl =>
              simp only [ha] at h
              cases hl : Backend.lay xl (cellsOptBackendConfig cfg f c.cells.base gcMap) with
              | error e => simp [hl] at h
              | ok triple =>
                obtain ⟨stacked, program, exports⟩ := triple
                simp only [hl] at h
                cases hsym : Recheck.checkSymbols stacked.exports with
                | error e => simp [hsym] at h
                | ok u' =>
                  cases u'
                  simp only [hsym] at h
                  cases hfin : Backend.finish xl.main stacked program exports
                      (cellsOptProvenance cfg f) with
                  | error e => simp [hfin] at h
                  | ok backend =>
                    simp only [hfin, pure, Except.pure, Except.ok.injEq] at h
                    subst a
                    refine
                      { frontOk := hf
                        frontParts := runCellsFront_parts hf
                        optStage := ho
                        replayTrace := OptReplay.optStage_spec ho
                        compact := hgc
                        select := hs
                        validate := by
                          change Xv.Validate.run
                            (cellsOptBackendConfig cfg f c.cells.base gcMap).env xv
                            c.cells.base.alloc = .ok xl
                          unfold Xv.Validate.run
                          rw [hv]
                          exact ha
                        emit := Backend.emit_of_lay_finish rfl hl
                          (backendCheckSymbols_of_recheck hsym) hfin
                        apart := by
                          show (backend.stacked.exports.map (·.symbol)).Nodup
                          rw [Recheck.finish_stacked hfin]
                          exact Recheck.checkSymbols_ok hsym }

/-- When `cfg.isa = none`, `runOptCells` selects `a.compactLir` directly via `Xv.Select.select`. -/
theorem runOptCells_parts_select {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a) (hisa : cfg.isa = none) :
    Xv.Select.select a.compactLir = .ok a.xv := by
  have hs := (runOptCells_parts h).select
  rw [hisa] at hs
  exact hs

/-- Extract `CellsAdmission` from an accepted `runOptCells` replay. -/
theorem runOptCells_admission {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a) :
    ∃ main pairs functions,
      CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows a.admittedOwn.uniqs
        ll a.slow main pairs functions :=
  runCellsFront_admission (runOptCells_parts h).frontOk

/-- Every object accepted by `runOptCells` admits a valid `X86.Driver`. -/
theorem runOptCells_driver_exists {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a) :
    ∃ D : X86.Driver, D.Ok a.backend.encoded.text.size := by
  obtain ⟨_, em⟩ := Backend.emit_parts (runOptCells_parts h).emit
  apply X86.Driver.exists_ok
  rw [← em.encoded, em.stream.textLength]
  exact em.stream.textBound

/-- Unpack an accepted `runOptCellsPrepared` replay. -/
theorem runOptCellsPrepared_parts {cfg : Config} {lib : NatLib.Prepared} {c : CellsOptCert}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runOptCellsPrepared cfg lib c ll = .ok a) :
    CellsOptParts cfg lib.input.program c lib.entries lib.nUser lib.diags ll a :=
  runOptCells_parts h

/-! ## Section 4: `cellsReps` and exported function interfaces -/

private theorem init_lt_cellsBase_size {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Cfg.Rc.Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
    {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    (layoutOf P).init < (cellsBase P functions main ll).funcs.size := by
  have hlen : functions.length = (layoutOf P).sourceCount := adm.lowered.2
  simp only [cellsBase, Lir.Program.splitCriticalEdges_eq, Array.size_map,
    Cfg.Rc.ArrayInline.finishProgram_funcs_size, Cfg.Rc.ArrayNative.rawProgram,
    Cfg.Rc.ArrayNative.wrappers, Cfg.Rc.ArrayNative.procedures, Cfg.Rc.ArrayNative.arrayProcs,
    Cfg.Rc.Native.Layout.init, Cfg.Rc.Native.Layout.incProc, List.size_toArray,
    List.length_append, List.length_cons, List.length_nil, List.length_map,
    List.length_zipIdx, hlen]
  omega

/-- `NatCells.cellsReps` assigns `[.word, .word]` to `cx_init` for any accepted cells lowering. -/
theorem cellsReplay_reps_init {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Cfg.Rc.Public.Lowered}
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered) :
    NatCells.cellsReps lowered lowered.runtime.init = some [.word, .word] := by
  obtain ⟨main, pairs, functions, adm⟩ := CellsAdmission.of_lowerPublic accepted
  obtain ⟨-, -, hroots, hinit, hdrop⟩ := cells_lowerPublic_exact adm accepted
  have hlt := init_lt_cellsBase_size adm
  have hany : lowered.runtime.roots.any (·.1 ≤ lowered.runtime.init) = false := by
    rw [hroots, hinit]
    apply List.any_eq_false.mpr
    intro p hp
    simp only [Cfg.Rc.NatCells.wrappedRoots, List.mem_map] at hp
    obtain ⟨⟨⟨_, _⟩, idx⟩, -, rfl⟩ := hp
    simp only [decide_eq_true_eq]
    intro hle
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)) hle)
  have hneDrop : lowered.runtime.init ≠ lowered.drop := by
    rw [hinit, hdrop]
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _))
  unfold NatCells.cellsReps
  simp only [hany, Bool.false_eq_true, ↓reduceIte, Cfg.Rc.Public.Lowered.reps,
    Rt.Lowered.reps, beq_iff_eq, hneDrop, ↓reduceIte]

/-- For any accepted cells lowering with at least one wrapped user root, `NatCells.cellsReps`
assigns all-`.word` representations to every function at or above `cellsBase.funcs.size` (all
root wrappers, all `placedExport`s, and `cx_drop`). -/
theorem cellsReplay_reps_ge_base {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Cfg.Rc.Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow}
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    {lowered : Cfg.Rc.Public.Lowered}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (accepted : Cfg.Rc.ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow =
      .ok lowered)
    (hne : Cfg.Rc.ArrayInline.cellsUserRoots slow (Cfg.Rc.Native.Spec.rootsOf config P) ≠ [])
    {idx : Lir.FunId} (hge : (cellsBase P functions main ll).funcs.size ≤ idx)
    {fn : Lir.Func} (hfn : lowered.runtime.program.funcs[idx]? = some fn) :
    NatCells.cellsReps lowered idx = some (fn.params.map fun _ => .word) := by
  obtain ⟨-, -, hroots, -, -⟩ := cells_lowerPublic_exact adm accepted
  have hany : lowered.runtime.roots.any (·.1 ≤ idx) = true := by
    rw [hroots]
    cases hrs : Cfg.Rc.ArrayInline.cellsUserRoots slow (Cfg.Rc.Native.Spec.rootsOf config P) with
    | nil => exact absurd hrs hne
    | cons r rest =>
      apply List.any_eq_true.mpr
      refine ⟨((cellsBase P functions main ll).funcs.size + 0, r.2), ?_, ?_⟩
      · simp only [Cfg.Rc.NatCells.wrappedRoots, List.zipIdx_cons, List.map_cons]
        exact List.mem_cons_self ..
      · simp only [Nat.add_zero, decide_eq_true_eq]
        exact hge
  unfold NatCells.cellsReps
  simp only [hany, ↓reduceIte, hfn, Option.map_some]

/-- `cx_init` interface in an unoptimized `runCells` artifact. -/
theorem runCells_init_func {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runCells cfg P c E nUser diags ll = .ok a) :
    ∃ xf,
      a.xl.funcs[a.lowered.runtime.init]? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧
      xf.params.length = 2 ∧
      (cellsBackendConfig cfg a.front c.base).reps a.lowered.runtime.init =
        some [.word, .word] := by
  have hp := runCells_parts h
  have hinit := cells_accepted_init hp.frontParts.lowerPublic
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_funcFor hp.select hp.validate hinit
  refine ⟨xf, hxf, hxc, by rw [hxp]; rfl, ?_⟩
  exact cellsReplay_reps_init hp.frontParts.lowerPublic

/-- `i`-th `rootWrapper` interface in an unoptimized `runCells` artifact. -/
theorem runCells_rootWrapper_func {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    (adm : CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows
      a.admittedOwn.uniqs ll a.slow main pairs functions)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym)) :
    let idx := (cellsBase a.cfg functions main ll).funcs.size + i
    let ar := rootArity (consumed a.cfg pairs) root
    ∃ xf,
      a.xl.funcs[idx]? = some xf ∧
      xf.conv = .sysvExport sym ∧
      xf.params.length = ar ∧
      (cellsBackendConfig cfg a.front c.base).reps idx = some (List.replicate ar .word) := by
  have hp := runCells_parts h
  obtain ⟨hprog, -, -, -, -⟩ := cells_lowerPublic_exact adm hp.frontParts.lowerPublic
  have hfn := Cfg.Rc.Proof.Array.Cells.cellsLowered_rootWrapper hprog hi
  rw [Cfg.Rc.Proof.Array.Cells.cellsBase_inst_size] at hfn
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_funcFor hp.select hp.validate hfn
  have hne : Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg) ≠ [] := by
    intro hnil; rw [hnil] at hi; cases hi
  have hreps := cellsReplay_reps_ge_base adm hp.frontParts.lowerPublic hne
    (Nat.le_add_right _ _) hfn
  refine ⟨xf, hxf, ?_, ?_, ?_⟩
  · simpa [Rt.NatCells.rootWrapper] using hxc
  · simp [hxp, Rt.NatCells.rootWrapper]
  · simpa [cellsBackendConfig, CellsFront.reps, Rt.NatCells.rootWrapper, List.map_const',
      List.length_range] using hreps

/-- `i`-th `placedExport` interface in an unoptimized `runCells` artifact. -/
theorem runCells_placedExport_func {cfg : Config} {P : Src.Program} {c : CellsCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (h : runCells cfg P c E nUser diags ll = .ok a)
    (adm : CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows
      a.admittedOwn.uniqs ll a.slow main pairs functions)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym)) :
    let rs := Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg)
    let idx := (cellsBase a.cfg functions main ll).funcs.size + rs.length + i
    let ar := rootArity (consumed a.cfg pairs) root
    ∃ xf,
      a.xl.funcs[idx]? = some xf ∧
      xf.conv = .sysvExport (Cfg.Rc.NatCells.placedSymbol sym) ∧
      xf.params.length = ar ∧
      (cellsBackendConfig cfg a.front c.base).reps idx = some (List.replicate ar .word) := by
  have hp := runCells_parts h
  obtain ⟨hprog, -, -, -, -⟩ := cells_lowerPublic_exact adm hp.frontParts.lowerPublic
  have hfn := Cfg.Rc.Proof.Array.Cells.cellsLowered_placed hprog hi
  rw [Cfg.Rc.Proof.Array.Cells.cellsBase_inst_size] at hfn
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_funcFor hp.select hp.validate hfn
  have hne : Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg) ≠ [] := by
    intro hnil; rw [hnil] at hi; cases hi
  have hreps := cellsReplay_reps_ge_base adm hp.frontParts.lowerPublic hne (by omega) hfn
  refine ⟨xf, hxf, ?_, ?_, ?_⟩
  · simpa [Cfg.Rc.NatCells.placedExport] using hxc
  · simp [hxp, Cfg.Rc.NatCells.placedExport]
  · simpa [cellsBackendConfig, CellsFront.reps, Cfg.Rc.NatCells.placedExport, List.map_const',
      List.length_range] using hreps

/-- `cx_init` interface after LIR optimization and GC compaction in `runOptCells`. -/
theorem runOptCells_init_func {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    (h : runOptCells cfg P c E nUser diags ll = .ok a) :
    ∃ init' G xf,
      a.optLir.funcs[a.lowered.runtime.init]? = some G ∧
      G.conv = .sysvExport Rt.Procs.initSymbol ∧
      a.gcMap[a.lowered.runtime.init]? = some (some init') ∧
      a.xl.funcs[init']? = some xf ∧
      xf.conv = .sysvExport Rt.Procs.initSymbol ∧
      xf.params.length = 2 ∧
      (cellsOptBackendConfig cfg a.front c.cells.base a.gcMap).reps init' =
        some [.word, .word] := by
  have hp := runOptCells_parts h
  have hinit := cells_accepted_init hp.frontParts.lowerPublic
  obtain ⟨G, hG, hGconv, hGpar, -⟩ :=
    OptReplay.optStage_func hp.optStage (stubCellsProgram_get_sysvExport hinit rfl)
  have hGconv' : G.conv = .sysvExport Rt.Procs.initSymbol := hGconv
  obtain ⟨init', G', hmap, hG', hG'conv, -, hG'par, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hG hGconv'
  have hcompact1 : (Lir.Gc.compactExports a.optLir).1 = a.compactLir := by rw [hp.compact]
  have hcompact2 : (Lir.Gc.compactExports a.optLir).2 = a.gcMap := by rw [hp.compact]
  have hG'c : a.compactLir.funcs[init']? = some G' := by rw [← hcompact1]; exact hG'
  have hmapC : a.gcMap[a.lowered.runtime.init]? = some (some init') := by
    rw [← hcompact2]; exact hmap
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_funcFor hp.select hp.validate hG'c
  refine ⟨init', G, xf, hG, hGconv', hmapC, hxf, hxc.trans hG'conv,
    by rw [hxp, hG'par, hGpar]; rfl, ?_⟩
  show Lir.Gc.remapReps a.gcMap (NatCells.cellsReps a.lowered) init' = some [.word, .word]
  rw [← hcompact2]
  dsimp only [Lir.Gc.compactExports]
  rw [Lir.Gc.remapReps_at hmap]
  exact cellsReplay_reps_init hp.frontParts.lowerPublic

/-- `i`-th `rootWrapper` interface after LIR optimization and GC compaction in `runOptCells`. -/
theorem runOptCells_rootWrapper_func {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    (adm : CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows
      a.admittedOwn.uniqs ll a.slow main pairs functions)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym)) :
    let idx := (cellsBase a.cfg functions main ll).funcs.size + i
    let ar := rootArity (consumed a.cfg pairs) root
    ∃ fn' G xf,
      a.optLir.funcs[idx]? = some G ∧
      G.conv = .sysvExport sym ∧
      a.gcMap[idx]? = some (some fn') ∧
      a.xl.funcs[fn']? = some xf ∧
      xf.conv = .sysvExport sym ∧
      xf.params.length = ar ∧
      (cellsOptBackendConfig cfg a.front c.cells.base a.gcMap).reps fn' =
        some (List.replicate ar .word) := by
  have hp := runOptCells_parts h
  obtain ⟨hprog, -, -, -, -⟩ := cells_lowerPublic_exact adm hp.frontParts.lowerPublic
  have hfn := Cfg.Rc.Proof.Array.Cells.cellsLowered_rootWrapper hprog hi
  rw [Cfg.Rc.Proof.Array.Cells.cellsBase_inst_size] at hfn
  obtain ⟨G, hG, hGconv, hGpar, -⟩ :=
    OptReplay.optStage_func hp.optStage (stubCellsProgram_get_sysvExport hfn rfl)
  have hGconv' : G.conv = .sysvExport sym := by simpa [Rt.NatCells.rootWrapper] using hGconv
  obtain ⟨fn', G', hmap, hG', hG'conv, -, hG'par, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hG hGconv'
  have hcompact1 : (Lir.Gc.compactExports a.optLir).1 = a.compactLir := by rw [hp.compact]
  have hcompact2 : (Lir.Gc.compactExports a.optLir).2 = a.gcMap := by rw [hp.compact]
  have hG'c : a.compactLir.funcs[fn']? = some G' := by rw [← hcompact1]; exact hG'
  have hmapC : a.gcMap[(cellsBase a.cfg functions main ll).funcs.size + i]? = some (some fn') := by
    rw [← hcompact2]; exact hmap
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_funcFor hp.select hp.validate hG'c
  have hne : Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg) ≠ [] := by
    intro hnil; rw [hnil] at hi; cases hi
  have hreps := cellsReplay_reps_ge_base adm hp.frontParts.lowerPublic hne
    (Nat.le_add_right _ _) hfn
  refine ⟨fn', G, xf, hG, hGconv', hmapC, hxf, hxc.trans hG'conv, ?_, ?_⟩
  · simp [hxp, hG'par, hGpar, Rt.NatCells.rootWrapper]
  · show Lir.Gc.remapReps a.gcMap (NatCells.cellsReps a.front.lowered) fn' = _
    rw [← hcompact2]
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmap]
    simpa [Rt.NatCells.rootWrapper, List.map_const', List.length_range] using hreps

/-- `i`-th `placedExport` interface after LIR optimization and GC compaction in `runOptCells`. -/
theorem runOptCells_placedExport_func {cfg : Config} {P : Src.Program} {c : CellsOptCert}
    {E : List NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : Rt.Rc.Array.ListLayout} {a : CellsArtifact}
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (h : runOptCells cfg P c E nUser diags ll = .ok a)
    (adm : CellsAdmission a.fir a.admittedOwn.bodies a.cfg a.admittedOwn.borrows
      a.admittedOwn.uniqs ll a.slow main pairs functions)
    {i : Nat} {root : Fir.FunId} {sym : String}
    (hi : (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg))[i]? = some (root, sym)) :
    let rs := Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg)
    let idx := (cellsBase a.cfg functions main ll).funcs.size + rs.length + i
    let ar := rootArity (consumed a.cfg pairs) root
    ∃ fn' G xf,
      a.optLir.funcs[idx]? = some G ∧
      G.conv = .sysvExport (Cfg.Rc.NatCells.placedSymbol sym) ∧
      a.gcMap[idx]? = some (some fn') ∧
      a.xl.funcs[fn']? = some xf ∧
      xf.conv = .sysvExport (Cfg.Rc.NatCells.placedSymbol sym) ∧
      xf.params.length = ar ∧
      (cellsOptBackendConfig cfg a.front c.cells.base a.gcMap).reps fn' =
        some (List.replicate ar .word) := by
  have hp := runOptCells_parts h
  obtain ⟨hprog, -, -, -, -⟩ := cells_lowerPublic_exact adm hp.frontParts.lowerPublic
  have hfn := Cfg.Rc.Proof.Array.Cells.cellsLowered_placed hprog hi
  rw [Cfg.Rc.Proof.Array.Cells.cellsBase_inst_size] at hfn
  obtain ⟨G, hG, hGconv, hGpar, -⟩ :=
    OptReplay.optStage_func hp.optStage (stubCellsProgram_get_sysvExport hfn rfl)
  have hGconv' : G.conv = .sysvExport (Cfg.Rc.NatCells.placedSymbol sym) := by
    simpa [Cfg.Rc.NatCells.placedExport] using hGconv
  obtain ⟨fn', G', hmap, hG', hG'conv, -, hG'par, -⟩ :=
    Lir.Gc.compactExports_preserves_sysvExport hG hGconv'
  have hcompact1 : (Lir.Gc.compactExports a.optLir).1 = a.compactLir := by rw [hp.compact]
  have hcompact2 : (Lir.Gc.compactExports a.optLir).2 = a.gcMap := by rw [hp.compact]
  have hG'c : a.compactLir.funcs[fn']? = some G' := by rw [← hcompact1]; exact hG'
  have hmapC : a.gcMap[(cellsBase a.cfg functions main ll).funcs.size +
      (Cfg.Rc.ArrayInline.cellsUserRoots a.slow
        (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg)).length +
      i]? = some (some fn') := by
    rw [← hcompact2]; exact hmap
  obtain ⟨xf, hxf, hxc, hxp⟩ := Backend.xl_funcFor hp.select hp.validate hG'c
  have hne : Cfg.Rc.ArrayInline.cellsUserRoots a.slow
      (Cfg.Rc.Native.Spec.rootsOf { names := cfg.names } a.cfg) ≠ [] := by
    intro hnil; rw [hnil] at hi; cases hi
  have hreps := cellsReplay_reps_ge_base adm hp.frontParts.lowerPublic hne (by omega) hfn
  refine ⟨fn', G, xf, hG, hGconv', hmapC, hxf, hxc.trans hG'conv, ?_, ?_⟩
  · simp [hxp, hG'par, hGpar, Cfg.Rc.NatCells.placedExport]
  · show Lir.Gc.remapReps a.gcMap (NatCells.cellsReps a.front.lowered) fn' = _
    rw [← hcompact2]
    dsimp only [Lir.Gc.compactExports]
    rw [Lir.Gc.remapReps_at hmap]
    simpa [Cfg.Rc.NatCells.placedExport, List.map_const', List.length_range] using hreps

end IxCC.Recheck.RcReplay
