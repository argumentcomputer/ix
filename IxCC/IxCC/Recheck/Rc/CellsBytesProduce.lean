import IxCC.Recheck.Rc.CellsBytesReplay
import IxCC.Recheck.Rc.CellsProduce

/-! # Certified Counted-Cells Standard-Input (`--stdin`) Producer (`IxCC.Recheck.Rc.CellsBytesProduce`)

Untrusted certificate producers (`produceCellsBytes`, `produceOptCellsBytes`,
`produceCellsBytesPrepared`, `produceOptCellsBytesPrepared`) for counted-cells (`natCells := true`)
standard-input (`ByteArray → Nat | Enum`) executables. Every produced certificate is re-verified
through `runCellsBytes` or `runOptCellsBytes` before returning `(cert, art)`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Rt.Rc.Array (ListLayout)

private def cellsFrontOfProduced (front : ProducedFir) (pl : ProducedCellsLowered)
    (natLibEntries : List NatLib.Entry) (nUser : Nat) : CellsFront :=
  let boxedFir := Cfg.Rc.NatCells.Box.run front.firRawOpt
  let fir := Own.Plain.plainLowerFir boxedFir
  { src := front.src, checked := front.checked, lam := front.lam, anf := front.anf,
    rawFir := front.rawFir, optFir := front.firRawOpt, boxedFir, fir,
    admittedOwn := { source := fir, bodies := .leaf, borrows := .leaf, uniqs := .leaf },
    cfg := pl.cfg, slow := pl.slow, lowered := pl.lowered, natLibEntries, nUser }

/-- Produce an unoptimized `CellsCert` for `--stdin` from `front` and re-verify it via
`runCellsBytes`. -/
def finishCellsBytesWith (cfg : Config) (P : Src.Program) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err (CellsCert × CellsArtifact) := do
  let pl ← produceCellsLowered cfg front natLibEntries nUser diags ll
  let f := cellsFrontOfProduced front pl natLibEntries nUser
  let some (prog', entryFn) := wrapCellsBytesProgram f |
    throw { stage := .rt, code := "rc.stdin",
            message := "counted-cells stdin entry wrapper declined (root 0 must have 1 internal param and 1 result)" }
  let reps := f.repsBytes entryFn
  let rcEnv := f.layout.arrEnv cfg.env
  let (xv, _) ← (Xv.Select.runFor cfg.isa prog').mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let cert : CellsCert := { base, own := pl.ownP }
  let art ← runCellsBytes cfg P cert natLibEntries nUser diags ll
  pure (cert, art)

/-- Produce an optimized `CellsOptCert` (with `stubCellsProgram`, `Lir.Opt.runTraced`, and
`Lir.Gc.compactExports`) for `--stdin` from `front` and re-verify it via `runOptCellsBytes`. -/
def finishOptCellsBytesWith (cfg : Config) (P : Src.Program) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err (CellsOptCert × CellsArtifact) := do
  let pl ← produceCellsLowered cfg front natLibEntries nUser diags ll
  let f := cellsFrontOfProduced front pl natLibEntries nUser
  let some (prog', entryFn) := wrapCellsBytesProgram f |
    throw { stage := .rt, code := "rc.stdin",
            message := "counted-cells stdin entry wrapper declined (root 0 must have 1 internal param and 1 result)" }
  let preLir := stubCellsProgram prog'
  let (optLir, optTrace) := Lir.Opt.runTraced preLir
    (OptReplay.optDeny cfg pl.cfg.base preLir)
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let reps := Lir.Gc.remapReps gcMap (f.repsBytes entryFn)
  let rcEnv := OptReplay.remapXlEnv gcMap (f.layout.arrEnv cfg.env)
  let (xv, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let base : Recheck.Cert :=
    { table := front.tableCert, relevance := front.relevance, mid := front.mid,
      alloc := allocated.outs, frames, order, allowRbp := cfg.env.allowRbp }
  let cert : CellsOptCert := { cells := { base, own := pl.ownP }, trace := optTrace }
  let art ← runOptCellsBytes cfg P cert natLibEntries nUser diags ll
  pure (cert, art)

/-- Unoptimized counted-cells `--stdin` producer on a `Src.Program`. -/
def produceCellsBytes (cfg : Config) (P : Src.Program)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {})
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none) : Except Err (CellsCert × CellsArtifact) := do
  let front ← produceCellsFirFromProgram cfg P tableCert? ann?
  finishCellsBytesWith cfg P front natLibEntries nUser diags ll

/-- Optimized counted-cells `--stdin` producer on a `Src.Program`. -/
def produceOptCellsBytes (cfg : Config) (P : Src.Program)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {})
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none) : Except Err (CellsOptCert × CellsArtifact) := do
  let front ← produceCellsFirFromProgram cfg P tableCert? ann?
  finishOptCellsBytesWith cfg P front natLibEntries nUser diags ll

/-- Unoptimized counted-cells `--stdin` producer from `Recheck.Input`. -/
def produceCellsBytesPrepared (cfg : Config) (inp : Recheck.Input)
    (ll : ListLayout := {}) :
    Except Err (NatLib.Prepared × CellsCert × CellsArtifact) := do
  let (lib, cfg', front) ← NatCells.cellsFront cfg inp
  let (cert, art) ← finishCellsBytesWith cfg' lib.input.program front lib.entries lib.nUser lib.diags ll
  pure (lib, cert, art)

/-- Optimized counted-cells `--stdin` producer from `Recheck.Input`. -/
def produceOptCellsBytesPrepared (cfg : Config) (inp : Recheck.Input)
    (ll : ListLayout := {}) :
    Except Err (NatLib.Prepared × CellsOptCert × CellsArtifact) := do
  let (lib, cfg', front) ← NatCells.cellsFront cfg inp
  let (cert, art) ←
    finishOptCellsBytesWith cfg' lib.input.program front lib.entries lib.nUser lib.diags ll
  pure (lib, cert, art)

end IxCC.Recheck.RcReplay
