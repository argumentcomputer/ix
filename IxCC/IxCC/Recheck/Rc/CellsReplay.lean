import IxCC.Recheck.NatCells
import IxCC.Xv.ExternLower

/-! # Certified Counted-Cells Replay (`IxCC.Recheck.Rc.CellsReplay`)

Algebraic certificate containers (`CellsCert`, `CellsOptCert`), checked replay artifacts
(`CellsFront`, `CellsArtifact`), and pure total replay checkers (`runCellsFront`, `runCells`,
`runOptCells`) for the counted-cells (`natCells := true`) pipeline:

* Front: `Recheck.front` → `Lam.erase` → `Recheck.anfOf` → `Fir.lowerArr` →
  `Own.Plain.FirOpt.runRaw` → `Cfg.Rc.NatCells.Box.run` → `Own.Plain.plainLowerFir`.
* Ownership & `Nat` library: `Own.Plain.Certificate.admitNatCells`, `Cfg.Rc.generate`,
  `Cfg.Rc.checkScopedProgramN true`, `Recheck.NatLib.slowChecked`, and
  `Cfg.Rc.ArrayInline.lowerPublic … (natCells := true) (slow := slow)`.
* Optional LIR optimisation + compaction (`runOptCells`): `OptReplay.optStage`
  (`Lir.Opt.replayTrace`) and `Lir.Gc.compactExports`.
* Backend: `Xv.Select.select` (`selectFor cfg.isa` in `runOptCells`), `Xv.Validate.program`,
  `Xv.Alloc.applyProgram`, `Backend.lay`, `Recheck.checkSymbols`, and `Backend.finish` with
  `NatCells.cellsReps` (remapped through `Lir.Gc.remapReps` in `runOptCells`).

Separated from proof modules (`IxCC.Recheck.Rc.Proof.CellsReplayParts`) so production code can
import it without pulling in proof dependencies. All definitions are total and algebraic. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

/-! ## Algebraic certificates -/

/-- Pure algebraic certificate for unoptimized counted-cells replay: the front-half and backend
certificate (`base`) and the typed `natCells`-mode ownership proposal (`own`). -/
structure CellsCert where
  base : Recheck.Cert
  own : Own.Plain.Certificate.Proposal
  deriving Inhabited

/-- Pure algebraic certificate for optimized counted-cells replay: `CellsCert` together with the
checked LIR optimization trace (`trace`) replayed by `Lir.Opt.replayTrace`. -/
structure CellsOptCert where
  cells : CellsCert
  trace : Lir.Opt.Trace
  deriving Inhabited

/-! ## Replay artifacts -/

/-- Checked front-half artifact of a counted-cells replay, shared by `runCells` and
`runOptCells`. -/
structure CellsFront where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  rawFir : Fir.Program
  optFir : Fir.Program
  boxedFir : Fir.Program
  fir : Fir.Program
  admittedOwn : Own.Plain.Program
  cfg : Cfg.Rc.Program
  slow : Rt.NatCells.NatSlow
  lowered : Cfg.Rc.Public.Lowered
  natLibEntries : List NatLib.Entry
  nUser : Nat

/-- Native RC layout of a counted-cells front half (constructor table restricted to non-nullary
constructors). -/
def CellsFront.layout (f : CellsFront) : Cfg.Rc.Native.Layout :=
  ⟨f.cfg.base.size, f.cfg.base.ctors.filter (fun c => c.arity > 0)⟩

/-- Argument representations for exports of a counted-cells front half (`NatCells.cellsReps`). -/
def CellsFront.reps (f : CellsFront) : Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
  NatCells.cellsReps f.lowered

/-- Tight per-procedure clobber environment for a counted-cells front half. -/
def CellsFront.env (f : CellsFront) (base : Xv.Xl.Env) : Xv.Xl.Env :=
  f.layout.arrEnv base

/-- Inputs covered at middle-end work cap `cap` (`Recheck.CoveredAt`). -/
def CellsFront.CoveredAt (f : CellsFront) (c : CellsCert) (cap : Nat) : Nat × List Nat → Prop :=
  Recheck.CoveredAt c.base.mid f.src f.lam f.anf cap

/-- Inputs covered at the default middle-end work budget (`Recheck.Covered`). -/
def CellsFront.Covered (f : CellsFront) (c : CellsCert) : Nat × List Nat → Prop :=
  Recheck.Covered c.base.mid f.src f.lam f.anf

/-- Checked end-to-end artifact produced by `runCells` or `runOptCells`. -/
structure CellsArtifact where
  src : Src.Program
  checked : Src.Relevance.Checked
  lam : Lam.Program
  anf : Anf.Program
  rawFir : Fir.Program
  optFir : Fir.Program
  boxedFir : Fir.Program
  fir : Fir.Program
  admittedOwn : Own.Plain.Program
  cfg : Cfg.Rc.Program
  slow : Rt.NatCells.NatSlow
  lowered : Cfg.Rc.Public.Lowered
  optLir : Lir.Program
  compactLir : Lir.Program
  gcMap : Array (Option Lir.FunId)
  xv : Xv.VProgram
  xl : Xv.LProgram
  backend : Backend.Artifact
  roots : List Root
  natLibEntries : List NatLib.Entry
  nUser : Nat

/-- Recover the `CellsFront` projection of a `CellsArtifact`. -/
def CellsArtifact.front (a : CellsArtifact) : CellsFront :=
  { src := a.src, checked := a.checked, lam := a.lam, anf := a.anf,
    rawFir := a.rawFir, optFir := a.optFir, boxedFir := a.boxedFir, fir := a.fir,
    admittedOwn := a.admittedOwn, cfg := a.cfg, slow := a.slow, lowered := a.lowered,
    natLibEntries := a.natLibEntries, nUser := a.nUser }

def CellsArtifact.object (a : CellsArtifact) : ByteArray := a.backend.object
def CellsArtifact.bytes (a : CellsArtifact) : List UInt8 := a.object.data.toList
abbrev CellsArtifact.blocks (a : CellsArtifact) : Nat := a.backend.stacked.program.blocks.size

/-- View a `CellsArtifact` as `NatCells.Produced` for executable input construction. -/
def CellsArtifact.toProduced (a : CellsArtifact) : NatCells.Produced :=
  { backend := a.backend, src := a.src, roots := a.roots }

/-- Build the `X86.Exe.Input` targeting the first root's `placedExport` symbol. -/
def CellsArtifact.exeInput (a : CellsArtifact) (layout : X86.Exe.Layout) :
    Except Err X86.Exe.Input :=
  NatCells.exeInput a.toProduced layout

/-- Build the checked counted-cells ELF executable of the first root. -/
def CellsArtifact.buildExe (a : CellsArtifact) (layout : X86.Exe.Layout) : Except Err ByteArray :=
  NatCells.buildExe a.toProduced layout

/-! ## Backend configurations -/

/-- Provenance for unoptimized counted-cells replay (lowering 3, pass policy 1). -/
def cellsProvenance (cfg : Config) (f : CellsFront) : X86.ELF.Provenance :=
  cfg.provenance.getD (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 1)

/-- Provenance for optimized counted-cells replay (lowering 3, pass policy `optPassPolicy`). -/
def cellsOptProvenance (cfg : Config) (f : CellsFront) : X86.ELF.Provenance :=
  cfg.provenance.getD
    (.ixir1Policy ((f.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)

/-- Clobber and `allowRbp` environment for counted-cells replay before GC remapping. -/
def cellsEnv (cfg : Config) (f : CellsFront) (c : Recheck.Cert) : Xv.Xl.Env :=
  f.env (Recheck.replayEnv cfg c)

/-- Backend configuration for unoptimized counted-cells replay (`runCells`). -/
def cellsBackendConfig (cfg : Config) (f : CellsFront) (c : Recheck.Cert) : Backend.Config :=
  { f.lowered.runtime.config (cellsProvenance cfg f) with
    layouts := some c.frames
    order := some c.order
    reps := f.reps
    env := cellsEnv cfg f c }

/-- Backend configuration for optimized counted-cells replay (`runOptCells`) after
`Lir.Gc.compactExports`. -/
def cellsOptBackendConfig (cfg : Config) (f : CellsFront) (c : Recheck.Cert)
    (gcMap : Array (Option Lir.FunId)) : Backend.Config :=
  { f.lowered.runtime.config (cellsOptProvenance cfg f) with
    layouts := some c.frames
    order := some c.order
    reps := Lir.Gc.remapReps gcMap f.reps
    env := OptReplay.remapXlEnv gcMap (cellsEnv cfg f c) }

/-! ## Certified replay checkers (`runCellsFront`, `runCells`, `runOptCells`) -/

/-- Replay the front half of the counted-cells pipeline through
`Cfg.Rc.ArrayInline.lowerPublic … (natCells := true) (slow := slow)`. -/
def runCellsFront (cfg : Config) (P : Src.Program) (c : CellsCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err CellsFront := do
  let (src, checked) ← Recheck.front cfg P c.base
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← Recheck.anfOf c.base src lam Recheck.NatCells.cellsMaxBackWork
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let optFir := Own.Plain.FirOpt.runRaw cfg.copyGate rawFir
  let boxedFir := Cfg.Rc.NatCells.Box.run optFir
  let fir := Own.Plain.plainLowerFir boxedFir
  let admittedOwn ← (Own.Plain.Certificate.admitNatCells fir c.own).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate := Cfg.Rc.generate fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  unless Cfg.Rc.checkScopedProgramN true fir admittedOwn.bodies candidate
      admittedOwn.borrows admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  let slow ← NatLib.slowChecked fir natLibEntries nUser diags
  let lowered ← (Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } fir admittedOwn.bodies
      candidate admittedOwn.borrows admittedOwn.uniqs ll (natCells := true)
      (slow := slow)).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  pure
    { src, checked, lam, anf, rawFir, optFir, boxedFir, fir, admittedOwn,
      cfg := candidate, slow, lowered, natLibEntries, nUser }

/-- **Certified unoptimized counted-cells replay**: replays `runCellsFront`, selects Xv via
`Xv.Select.select`, validates and applies the register allocation certificate under `cellsEnv`,
checks distinct export symbols, and emits the checked ELF64 object. -/
def runCells (cfg : Config) (P : Src.Program) (c : CellsCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err CellsArtifact := do
  let f ← runCellsFront cfg P c natLibEntries nUser diags ll
  let bcfg := cellsBackendConfig cfg f c.base
  let xv ← (Xv.Select.selectFor cfg.isa f.lowered.runtime.program).mapError Err.ofSelect
  (Xv.Validate.program bcfg.env xv c.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.base.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ←
    (Backend.finish xl.main stacked program exports (cellsProvenance cfg f)).mapError
      Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.runtime.roots))
  let gcMap := ((List.range f.lowered.runtime.program.funcs.size).map some).toArray
  pure
    { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf,
      rawFir := f.rawFir, optFir := f.optFir, boxedFir := f.boxedFir, fir := f.fir,
      admittedOwn := f.admittedOwn, cfg := f.cfg, slow := f.slow, lowered := f.lowered,
      optLir := f.lowered.runtime.program, compactLir := f.lowered.runtime.program, gcMap,
      xv, xl, backend,
      roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered.runtime rows,
      natLibEntries := f.natLibEntries, nUser := f.nUser }

/-- Replace functions unreachable from `p.main` and `.sysvExport` entries with one-block `trap`
stubs while preserving every `FunId` and export interface (`NatCells.stubCellsProgram`). -/
abbrev stubCellsProgram : Lir.Program → Lir.Program := NatCells.stubCellsProgram

/-- **Certified optimized counted-cells replay**: replays `runCellsFront`, stubs unreachable
functions (`stubCellsProgram`), validates the shipped LIR optimization trace
(`OptReplay.optStage` / `Lir.Opt.replayTrace`), compacts unreachable functions
(`Lir.Gc.compactExports`), selects Xv, validates and applies the post-opt allocation certificate
under the GC-remapped `cellsOptBackendConfig`, checks distinct export symbols, and emits the
checked ELF64 object. -/
def runOptCells (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err CellsArtifact := do
  let f ← runCellsFront cfg P c.cells natLibEntries nUser diags ll
  let preLir := stubCellsProgram f.lowered.runtime.program
  let optLir ← OptReplay.optStage
    (OptReplay.optDeny cfg f.cfg.base preLir)
    preLir c.trace
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let bcfg := cellsOptBackendConfig cfg f c.cells.base gcMap
  let xv ← (Xv.Select.selectFor cfg.isa compactLir).mapError Err.ofSelect
  (Xv.Validate.program bcfg.env xv c.cells.base.alloc).mapError Err.ofValidate
  let xl ← (Xv.Alloc.applyProgram xv c.cells.base.alloc).mapError fun message =>
    { stage := .alloc, code := "alloc.apply", message }
  let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked.exports
  let backend ←
    (Backend.finish xl.main stacked program exports (cellsOptProvenance cfg f)).mapError
      Err.ofBackend
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.runtime.roots))
  pure
    { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf,
      rawFir := f.rawFir, optFir := f.optFir, boxedFir := f.boxedFir, fir := f.fir,
      admittedOwn := f.admittedOwn, cfg := f.cfg, slow := f.slow, lowered := f.lowered,
      optLir, compactLir, gcMap, xv, xl, backend,
      roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered.runtime rows,
      natLibEntries := f.natLibEntries, nUser := f.nUser }

/-- Convenience wrapper running `runCells` directly on a `NatLib.Prepared` input. -/
def runCellsPrepared (cfg : Config) (lib : NatLib.Prepared) (c : CellsCert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err CellsArtifact :=
  runCells cfg lib.input.program c lib.entries lib.nUser lib.diags ll

/-- Convenience wrapper running `runOptCells` directly on a `NatLib.Prepared` input. -/
def runOptCellsPrepared (cfg : Config) (lib : NatLib.Prepared) (c : CellsOptCert)
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err CellsArtifact :=
  runOptCells cfg lib.input.program c lib.entries lib.nUser lib.diags ll

/-! ## Argument-Carrying FFI (`@[extern_certified]`) Replay Checkers -/

/-- Certified unoptimized counted-cells replay with open `@[extern_certified]` lowering
(`Xv.ExternLower.run`). Reduces identically to `runCells` when `externTable.isEmpty`. -/
def runCellsWithExterns (externTable : X86.ExternTable)
    (addrNames : Std.HashMap Ixon.Address (List String))
    (cfg : Config) (P : Src.Program) (c : CellsCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err CellsArtifact := do
  if externTable.isEmpty then
    runCells cfg P c natLibEntries nUser diags ll
  else
    let f ← runCellsFront cfg P c natLibEntries nUser diags ll
    let bcfg := cellsBackendConfig cfg f c.base
    let gcMap := ((List.range f.lowered.runtime.program.funcs.size).map some).toArray
    let xv0 ← (Xv.Select.selectFor cfg.isa f.lowered.runtime.program).mapError Err.ofSelect
    let xv := Xv.ExternLower.run cfg.isa externTable f.src f.fir gcMap addrNames xv0
    (Xv.Validate.program bcfg.env xv c.base.alloc).mapError Err.ofValidate
    let xl ← (Xv.Alloc.applyProgram xv c.base.alloc).mapError fun message =>
      { stage := .alloc, code := "alloc.apply", message }
    let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
    Recheck.checkSymbols stacked.exports
    let backend ←
      (Backend.finish xl.main stacked program exports (cellsProvenance cfg f)).mapError
        Err.ofBackend
    let rows := (List.range f.src.roots.length).zip
      (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.runtime.roots))
    pure
      { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf,
        rawFir := f.rawFir, optFir := f.optFir, boxedFir := f.boxedFir, fir := f.fir,
        admittedOwn := f.admittedOwn, cfg := f.cfg, slow := f.slow, lowered := f.lowered,
        optLir := f.lowered.runtime.program, compactLir := f.lowered.runtime.program, gcMap,
        xv, xl, backend,
        roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered.runtime rows,
        natLibEntries := f.natLibEntries, nUser := f.nUser }

/-- Certified optimized counted-cells replay with open `@[extern_certified]` lowering
(`Xv.ExternLower.run`). Reduces identically to `runOptCells` when `externTable.isEmpty`. -/
def runOptCellsWithExterns (externTable : X86.ExternTable)
    (addrNames : Std.HashMap Ixon.Address (List String))
    (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {}) : Except Err CellsArtifact := do
  if externTable.isEmpty then
    runOptCells cfg P c natLibEntries nUser diags ll
  else
    let f ← runCellsFront cfg P c.cells natLibEntries nUser diags ll
    let preLir := stubCellsProgram f.lowered.runtime.program
    let optLir ← OptReplay.optStage
      (OptReplay.optDeny cfg f.cfg.base preLir)
      preLir c.trace
    let (compactLir, gcMap) := Lir.Gc.compactExports optLir
    let bcfg := cellsOptBackendConfig cfg f c.cells.base gcMap
    let xv0 ← (Xv.Select.selectFor cfg.isa compactLir).mapError Err.ofSelect
    let xv := Xv.ExternLower.run cfg.isa externTable f.src f.fir gcMap addrNames xv0
    (Xv.Validate.program bcfg.env xv c.cells.base.alloc).mapError Err.ofValidate
    let xl ← (Xv.Alloc.applyProgram xv c.cells.base.alloc).mapError fun message =>
      { stage := .alloc, code := "alloc.apply", message }
    let (stacked, program, exports) ← (Backend.lay xl bcfg).mapError Err.ofBackend
    Recheck.checkSymbols stacked.exports
    let backend ←
      (Backend.finish xl.main stacked program exports (cellsOptProvenance cfg f)).mapError
        Err.ofBackend
    let rows := (List.range f.src.roots.length).zip
      (f.src.roots.zip (f.cfg.base.exports.zip f.lowered.runtime.roots))
    pure
      { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf,
        rawFir := f.rawFir, optFir := f.optFir, boxedFir := f.boxedFir, fir := f.fir,
        admittedOwn := f.admittedOwn, cfg := f.cfg, slow := f.slow, lowered := f.lowered,
        optLir, compactLir, gcMap, xv, xl, backend,
        roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered.runtime rows,
        natLibEntries := f.natLibEntries, nUser := f.nUser }

end IxCC.Recheck.RcReplay
