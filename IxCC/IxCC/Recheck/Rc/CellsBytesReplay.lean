import IxCC.Recheck.Rc.CellsProduce
import IxCC.Recheck.Rc.BytesReplay
import IxCC.Exe

/-! # Certified Counted-Cells Standard-Input (`--stdin`) Replay & Producers

Extends the counted-cells (`natCells := true`) replay and producer pipeline to standard-input
(`--stdin`, `X86.Exe.Bytes` shell) executables without duplicating or re-proving the stdin shell:

* `wrapCellsBytesProgram`: appends one SysV export (`bytesSymbol sym := sym ++ ".bytes"`) at
  `entryFn := f.lowered.runtime.program.funcs.size` dispatching on
  `cellsUsesNativeBytes f.src f.checked` (`(Lam.Erase.Input.ofProgram f.src f.checked).hasArray`):
  - `true`: `bytesArrEntry` calls `Rt.Rc.Array.wrapOfList` (`arrOpWrapperId f.layout 10`) on the
    `List UInt8` laid out by `X86.Exe.Bytes.layList` to materialize a fresh dynamic `.boxed`
    `ArrCell` (`refs = 1`), then tail-calls the raw counted-cells root `rootFn`.
  - `false`: `bytesListEntry` re-stamps each `List.cons` header in-place to
    `Rt.Rc.dynamicHeader 2 3 1 1`, then tail-calls `rootFn`.
  Because `NatCells.lowerFunctions` already lowers user functions as `.internal` (with
  `rootWrapper` and `placedExport` appended afterward), `wrapCellsBytesProgram` is a pure `.push`
  leaving every existing function untouched.
* `runCellsBytes` & `runOptCellsBytes`: certified unoptimized and `--opt` (`OptReplay.optStage` +
  `Lir.Gc.compactExports`) counted-cells `--stdin` replay checkers.
* `CellsArtifact.exeInputBytes` & `buildCellsBytesExe`: target `X86.Exe.Bytes.writeChecked` on
  `bytesSymbol root.symbol` for field-less enumeration results (covering `Bool` — including all
  EP1 verifiers).
* `produceCellsBytes`, `produceOptCellsBytes`, `produceCellsBytesPrepared`,
  `produceOptCellsBytesPrepared`: untrusted producers self-checked through `runCellsBytes` /
  `runOptCellsBytes`.

Production module: imports no proof modules beyond `CellsProduce`/`BytesReplay`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Rt.Rc.Array (ListLayout)

/-! ## Entry wrapper bridging `X86.Exe.Bytes.layList` to counted-cells roots -/

/-- The export symbol of a counted-cells root's `--stdin` entry wrapper (`<sym>.bytes`), disjoint
from `<sym>`, `<sym>.placed`, `cx_init`, and `cx_drop`. -/
def bytesSymbol (sym : String) : String := sym ++ ".bytes"

/-- Whether `Lam.erase` represents `ByteArray` via native arrays (`Lam.Val.con .arr`) or via
`List UInt8` constructors on `(src, checked)`. -/
def cellsUsesNativeBytes (src : Src.Program) (checked : Src.Relevance.Checked) : Bool :=
  (Lam.Erase.Input.ofProgram src checked).hasArray

/-- Append the counted-cells `--stdin` entry wrapper (`bytesArrEntry` when
`cellsUsesNativeBytes f.src f.checked`, else `bytesListEntry`) to `f.lowered.runtime.program` at
`entryFn = funcs.size`, targeting the raw internal counted-cells root `rootFn = f.cfg.base.exports[0]?`,
and verifying `Lir.Program.check`. -/
def wrapCellsBytesProgram (f : CellsFront) : Option (Lir.Program × Lir.FunId × String) :=
  match f.cfg.base.exports[0]?, f.lowered.runtime.roots[0]? with
  | some rootFn, some (_, sym) =>
    if rootFn == f.lowered.runtime.init || rootFn == f.lowered.drop ||
        f.fir.exports[0]? != some rootFn ||
        Rt.NatCells.natPrims.any (fun op => f.slow.entry op == some rootFn) then
      none
    else
      match f.lowered.runtime.program.funcs[rootFn]? with
      | none => none
      | some rf =>
        if rf.params.length == 1 && rf.results == 1 then
          let entrySym := bytesSymbol sym
          let entryFn := f.lowered.runtime.program.funcs.size
          let entryFunc :=
            if cellsUsesNativeBytes f.src f.checked then
              bytesArrEntry entrySym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
            else
              bytesListEntry entrySym rootFn
          let funcs' := f.lowered.runtime.program.funcs.push entryFunc
          let prog' : Lir.Program := { f.lowered.runtime.program with main := entryFn, funcs := funcs' }
          match prog'.check with
          | .ok () => some (prog', entryFn, entrySym)
          | .error _ => none
        else none
  | _, _ => none

/-- Export argument representations for a wrapped counted-cells `--stdin` program: `entryFn` takes
one raw word (`ArgRep.word`), while all pre-existing exports keep `f.reps`. -/
def CellsFront.repsBytes (f : CellsFront) (entryFn : Lir.FunId) :
    Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
  fun fn => if fn == entryFn then some [.word] else f.reps fn

/-- Backend configuration for unoptimized counted-cells `--stdin` replay (`runCellsBytes`). -/
def cellsBackendConfigBytes (cfg : Config) (f : CellsFront) (entryFn : Lir.FunId)
    (c : Recheck.Cert) : Backend.Config :=
  { cellsBackendConfig cfg f c with reps := f.repsBytes entryFn }

/-- Backend configuration for optimized counted-cells `--stdin` replay (`runOptCellsBytes`) after
`Lir.Gc.compactExports`. -/
def cellsOptBackendConfigBytes (cfg : Config) (f : CellsFront) (entryFn : Lir.FunId)
    (c : Recheck.Cert) (gcMap : Array (Option Lir.FunId)) : Backend.Config :=
  { cellsOptBackendConfig cfg f c gcMap with
    reps := Lir.Gc.remapReps gcMap (f.repsBytes entryFn) }

/-! ## Certified `--stdin` counted-cells replay checkers (`runCellsBytes`, `runOptCellsBytes`) -/

/-- **Certified unoptimized counted-cells `--stdin` replay**: replays `runCellsFront`, wraps root 0
with `wrapCellsBytesProgram`, selects/validates/applies allocation under `cellsEnv`, checks distinct
export symbols, and emits the checked ELF64 object exporting `bytesSymbol root.symbol`. -/
def runCellsBytes (cfg : Config) (P : Src.Program) (c : CellsCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err CellsArtifact := do
  let f ← runCellsFront cfg P c natLibEntries nUser diags ll
  let some (prog', entryFn, _) := wrapCellsBytesProgram f |
    throw { stage := .rt, code := "cells.stdin",
            message := "counted-cells stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
  let bcfg := cellsBackendConfigBytes cfg f entryFn c.base
  let xv ← (Xv.Select.selectFor cfg.isa prog').mapError Err.ofSelect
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
  let gcMap := ((List.range prog'.funcs.size).map some).toArray
  pure
    { src := f.src, checked := f.checked, lam := f.lam, anf := f.anf,
      rawFir := f.rawFir, optFir := f.optFir, boxedFir := f.boxedFir, fir := f.fir,
      admittedOwn := f.admittedOwn, cfg := f.cfg, slow := f.slow, lowered := f.lowered,
      optLir := prog', compactLir := prog', gcMap,
      xv, xl, backend,
      roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered.runtime rows,
      natLibEntries := f.natLibEntries, nUser := f.nUser }

/-- **Certified optimized counted-cells `--stdin` replay**: replays `runCellsFront`, wraps root 0
with `wrapCellsBytesProgram`, stubs unreachable functions (`stubCellsProgram`), validates the
shipped LIR optimization trace (`OptReplay.optStage`), compacts unreachable functions
(`Lir.Gc.compactExports`), validates and applies the post-opt allocation certificate under
`cellsOptBackendConfigBytes`, checks distinct export symbols, and emits the checked ELF64 object
exporting `bytesSymbol root.symbol`. -/
def runOptCellsBytes (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err CellsArtifact := do
  let f ← runCellsFront cfg P c.cells natLibEntries nUser diags ll
  let some (prog', entryFn, _) := wrapCellsBytesProgram f |
    throw { stage := .rt, code := "cells.stdin",
            message := "counted-cells stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
  let preLir := stubCellsProgram prog'
  let optLir ← OptReplay.optStage
    (OptReplay.optDeny cfg f.cfg.base preLir)
    preLir c.trace
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let bcfg := cellsOptBackendConfigBytes cfg f entryFn c.cells.base gcMap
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

/-- Convenience wrapper running `runCellsBytes` directly on a `NatLib.Prepared` input. -/
def runCellsBytesPrepared (cfg : Config) (lib : NatLib.Prepared) (c : CellsCert)
    (ll : ListLayout := {}) : Except Err CellsArtifact :=
  runCellsBytes cfg lib.input.program c lib.entries lib.nUser lib.diags ll

/-- Convenience wrapper running `runOptCellsBytes` directly on a `NatLib.Prepared` input. -/
def runOptCellsBytesPrepared (cfg : Config) (lib : NatLib.Prepared) (c : CellsOptCert)
    (ll : ListLayout := {}) : Except Err CellsArtifact :=
  runOptCellsBytes cfg lib.input.program c lib.entries lib.nUser lib.diags ll

/-- Certified unoptimized counted-cells `--stdin` replay with open `@[extern_certified]` lowering. -/
def runCellsBytesWithExterns (externTable : X86.ExternTable)
    (addrNames : Std.HashMap Ixon.Address (List String))
    (cfg : Config) (P : Src.Program) (c : CellsCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err CellsArtifact := do
  if externTable.isEmpty then
    runCellsBytes cfg P c natLibEntries nUser diags ll
  else
    let f ← runCellsFront cfg P c natLibEntries nUser diags ll
    let some (prog', entryFn, _) := wrapCellsBytesProgram f |
      throw { stage := .rt, code := "cells.stdin",
              message := "counted-cells stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
    let bcfg := cellsBackendConfigBytes cfg f entryFn c.base
    let gcMap := ((List.range prog'.funcs.size).map some).toArray
    let xv0 ← (Xv.Select.selectFor cfg.isa prog').mapError Err.ofSelect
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
        optLir := prog', compactLir := prog', gcMap,
        xv, xl, backend,
        roots := Recheck.rootsOf cfg f.src f.cfg.base f.lowered.runtime rows,
        natLibEntries := f.natLibEntries, nUser := f.nUser }

/-- Certified optimized counted-cells `--stdin` replay with open `@[extern_certified]` lowering. -/
def runOptCellsBytesWithExterns (externTable : X86.ExternTable)
    (addrNames : Std.HashMap Ixon.Address (List String))
    (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err CellsArtifact := do
  if externTable.isEmpty then
    runOptCellsBytes cfg P c natLibEntries nUser diags ll
  else
    let f ← runCellsFront cfg P c.cells natLibEntries nUser diags ll
    let some (prog', entryFn, _) := wrapCellsBytesProgram f |
      throw { stage := .rt, code := "cells.stdin",
              message := "counted-cells stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
    let preLir := stubCellsProgram prog'
    let optLir ← OptReplay.optStage
      (OptReplay.optDeny cfg f.cfg.base preLir)
      preLir c.trace
    let (compactLir, gcMap) := Lir.Gc.compactExports optLir
    let bcfg := cellsOptBackendConfigBytes cfg f entryFn c.cells.base gcMap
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

/-! ## Counted-cells `--stdin` layout predicates & executable builders -/

/-- Native-array `ByteArray` representation check for a counted-cells artifact (`Exe.byteArrLayoutOk`
mirror over `(a.src, a.checked)`). -/
def byteArrLayoutOkCells (a : CellsArtifact) (ids : Exe.ByteArrayIds) : Bool :=
  let I := Lam.Erase.Input.ofProgram a.src a.checked
  I.hasArray &&
  I.arrayPinsOkB &&
  I.wordUnboxAtB .w8 &&
  I.unboxesAt0B ids.baMk 1 &&
  I.known.arrayMk == some ids.arrMk &&
  I.known.listNil == some ids.listNil &&
  I.known.listCons == some ids.listCons

/-- List-backed `ByteArray` representation check for an array-free counted-cells artifact
(`Exe.byteListLayoutOk` mirror over `(a.src, a.checked, a.cfg.base)`). -/
def byteListLayoutOkCells (a : CellsArtifact) (ids : Exe.ByteArrayIds) : Bool :=
  let I := Lam.Erase.Input.ofProgram a.src a.checked
  let T := Rt.Lower.tables a.cfg.base
  !I.hasArray &&
  I.wordUnboxAtB .w8 &&
  I.unboxesAt0B ids.baMk 1 &&
  I.unboxesAt0B ids.arrMk 1 &&
  (I.unbox? ids.listInd []).isNone &&
  I.alias ids.listNil == ids.listNil &&
  I.alias ids.listCons == ids.listCons &&
  I.kept ids.listCons [] 0 &&
  I.kept ids.listCons [] 1 &&
  (I.known.arrayMk != some ids.listNil) &&
  (I.known.arrayMk != some ids.listCons) &&
  match a.src.decl? ids.listNil, a.src.decl? ids.listCons with
  | some (.ctor _ _ indN _ _ 0 _), some (.ctor _ _ indC _ _ 2 _) =>
    indN == ids.listInd && indC == ids.listInd &&
    match Fir.CtorInfo.ofKey a.cfg.base.ctors (.src ids.listNil),
          Fir.CtorInfo.ofKey a.cfg.base.ctors (.src ids.listCons) with
    | some nilInfo, some consInfo =>
      nilInfo.tag == 0 && nilInfo.arity == 0 && nilInfo.fieldless &&
      !Rt.Lower.isNatKey T (.src ids.listNil) &&
      consInfo.tag == 1 && consInfo.arity == 2 && !consInfo.fieldless &&
      !Rt.Lower.isNatKey T (.src ids.listCons)
    | _, _ => false
  | _, _ => false

/-- Combined `ByteArray` layout check for counted-cells `--stdin` executables, matching
`cellsUsesNativeBytes a.src a.checked`. -/
def byteLayoutOkCells (a : CellsArtifact) (ids : Exe.ByteArrayIds) : Bool :=
  if cellsUsesNativeBytes a.src a.checked then
    byteArrLayoutOkCells a ids
  else
    byteListLayoutOkCells a ids

/-- Build the `X86.Exe.Input` for a counted-cells `--stdin` executable targeting
`bytesSymbol root.symbol` through the certified `X86.Exe.Bytes` shell. Accepts field-less
enumeration results (including `Bool`), where `X86.Exe.Bytes` renders every answer without needing
big-`Nat` cell rendering. -/
def CellsArtifact.exeInputBytes (a : CellsArtifact) (layout : X86.Exe.Layout) :
    Except Err X86.Exe.Input := do
  let err := fun (code message : String) => ({ stage := .exe, code, message } : Err)
  let some root := a.roots.head? | throw (err "exe.root" "the program has no root")
  let some ids := Exe.rootByteArrayIds? a.src root |
    throw (err "exe.params" s!"root {root.name} does not take exactly one ByteArray; \
      a standard-input executable passes standard input as one ByteArray")
  unless byteLayoutOkCells a ids do
    throw (err "exe.params" s!"root {root.name}'s ByteArray representation does not match \
      the counted-cells standard-input layout")
  let result ← match root.ty with
    | some (sig, .ind i) =>
      if CompileClaim.isImmortalViewType sig (.ind i) then
        pure (X86.Exe.ResultKind.enum ((sig.inds[i]?.map List.length).getD 0))
      else throw (err "exe.result" s!"root {root.name} returns constructors with fields")
    | some (_, .nat) =>
      throw (err "exe.result" s!"root {root.name}: counted-cells --stdin currently supports \
        field-less enumeration results (e.g. Bool); Nat results use argv mode")
    | some (_, .arr _) => throw (err "exe.result" s!"root {root.name} returns an array")
    | none => throw (err "exe.result" s!"root {root.name} has no readback type")
  unless layout.check do throw (err "exe.layout" X86.Exe.Error.layout.render)
  pure { object := a.backend.object, root := bytesSymbol root.symbol, arity := 1, result, layout }

/-- Build and validate the counted-cells `--stdin` ELF executable for the first root of `art`,
returning the exact `X86.Exe.Input` paired with its `X86.Exe.Bytes.Certified` witness. -/
def buildCellsBytesExe (art : CellsArtifact) (layout : X86.Exe.Layout) :
    Except Err (Σ i : X86.Exe.Input, X86.Exe.Bytes.Certified i) := do
  let i ← art.exeInputBytes layout
  match X86.Exe.Bytes.writeChecked i with
  | .ok c => pure ⟨i, c⟩
  | .error e => throw { stage := .exe, code := "exe.write", message := e.render }

/-- Build and validate the counted-cells `--stdin` ELF executable bytes for the first root of `art`. -/
def buildCellsBytesExeBytes (art : CellsArtifact) (layout : X86.Exe.Layout) : Except Err ByteArray := do
  let ⟨_, c⟩ ← buildCellsBytesExe art layout
  pure c.checked.bytes

/-! ## Untrusted counted-cells `--stdin` producers -/

/-- Produce an unoptimized counted-cells `--stdin` `CellsCert` from an already-produced
`ProducedFir` and re-verify it via `runCellsBytes`. -/
def finishCellsBytesWith (cfg : Config) (P : Src.Program) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {})
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (CellsCert × CellsArtifact) := do
  let pl ← produceCellsLowered cfg front natLibEntries nUser diags ll
  let boxed := Cfg.Rc.NatCells.Box.run front.firRawOpt
  let fir := pl.fir
  let f : CellsFront := {
    src := front.src, checked := front.checked, lam := front.lam, anf := front.anf,
    rawFir := front.rawFir, optFir := front.firRawOpt, boxedFir := boxed, fir,
    admittedOwn := pl.admittedOwn,
    cfg := pl.cfg, slow := pl.slow, lowered := pl.lowered,
    natLibEntries, nUser }
  let some (prog', entryFn, _) := wrapCellsBytesProgram f |
    throw { stage := .rt, code := "cells.stdin",
            message := "counted-cells stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
  let reps := f.repsBytes entryFn
  let layout : Cfg.Rc.Native.Layout :=
    ⟨pl.cfg.base.size, pl.cfg.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := layout.arrEnv cfg.env
  let gcMap := ((List.range prog'.funcs.size).map some).toArray
  let (xv0, _) ← (Xv.Select.runFor cfg.isa prog').mapError Err.ofSelect
  let xv := Xv.ExternLower.run cfg.isa externTable front.src fir gcMap addrNames xv0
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
  let art ← runCellsBytesWithExterns externTable addrNames cfg P cert natLibEntries nUser diags ll
  pure (cert, art)

/-- Produce an optimized counted-cells `--stdin` `CellsOptCert` (with `Lir.Opt.runTraced` and
`Lir.Gc.compactExports`) from an already-produced `ProducedFir` and re-verify it via
`runOptCellsBytesWithExterns`. -/
def finishOptCellsBytesWith (cfg : Config) (P : Src.Program) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {})
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (CellsOptCert × CellsArtifact) := do
  let pl ← produceCellsLowered cfg front natLibEntries nUser diags ll
  let boxed := Cfg.Rc.NatCells.Box.run front.firRawOpt
  let fir := pl.fir
  let f : CellsFront := {
    src := front.src, checked := front.checked, lam := front.lam, anf := front.anf,
    rawFir := front.rawFir, optFir := front.firRawOpt, boxedFir := boxed, fir,
    admittedOwn := pl.admittedOwn,
    cfg := pl.cfg, slow := pl.slow, lowered := pl.lowered,
    natLibEntries, nUser }
  let some (prog', entryFn, _) := wrapCellsBytesProgram f |
    throw { stage := .rt, code := "cells.stdin",
            message := "counted-cells stdin entry wrapper declined (root 0 must have 1 param and 1 result)" }
  let preLir := stubCellsProgram prog'
  let (optLir, optTrace) := Lir.Opt.runTraced preLir
    (OptReplay.optDeny cfg pl.cfg.base preLir)
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let reps := Lir.Gc.remapReps gcMap (f.repsBytes entryFn)
  let layout : Cfg.Rc.Native.Layout :=
    ⟨pl.cfg.base.size, pl.cfg.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := OptReplay.remapXlEnv gcMap (layout.arrEnv cfg.env)
  let (xv0, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let xv := Xv.ExternLower.run cfg.isa externTable front.src fir gcMap addrNames xv0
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
  let art ← runOptCellsBytesWithExterns externTable addrNames cfg P cert natLibEntries nUser diags ll
  pure (cert, art)

/-- **Unoptimized counted-cells `--stdin` producer** on a `Src.Program`. -/
def produceCellsBytes (cfg : Config) (P : Src.Program)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {})
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (CellsCert × CellsArtifact) := do
  let front ← produceCellsFirFromProgram cfg P tableCert? ann? (splitUserRoots? := some nUser)
  finishCellsBytesWith cfg P front natLibEntries nUser diags ll externTable addrNames

/-- **Optimized counted-cells `--stdin` producer** on a `Src.Program`. -/
def produceOptCellsBytes (cfg : Config) (P : Src.Program)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {})
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (CellsOptCert × CellsArtifact) := do
  let front ← produceCellsFirFromProgram cfg P tableCert? ann? (splitUserRoots? := some nUser)
  finishOptCellsBytesWith cfg P front natLibEntries nUser diags ll externTable addrNames

/-- Front-end production for counted-cells `--stdin`: mirrors `NatCells.cellsFront` with
`nativeArrays := false` (matching `OptReplay.produceOptRcWithBytes`), so array-using programs
(including closures with `Array.*` ops or `NatLib` limb ops) still auto-enable `Array.mk`, while
array-free `ByteArray` programs keep `Array` unboxed for `bytesListEntry` and do not require
`Array` auxiliary grounding lemmas. -/
def cellsBytesFront (cfg : Config) (inp : Recheck.Input) :
    Except Err (NatLib.Prepared × Config × ProducedFir) := do
  let lib ← NatLib.prepare inp
  let cfg := Recheck.NatCells.cellsConfig cfg lib.input
  let front ← produceFir cfg lib.input (nativeArrays := false) (splitUserRoots? := some lib.nUser)
  NatLib.repChecked lib.input lib.entries front.src
  pure (lib, cfg, front)

/-- **Unoptimized counted-cells `--stdin` producer from `Recheck.Input`**. -/
def produceCellsBytesPrepared (cfg : Config) (inp : Recheck.Input)
    (ll : ListLayout := {})
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (NatLib.Prepared × CellsCert × CellsArtifact) := do
  let (lib, cfg', front) ← cellsBytesFront cfg inp
  let (cert, art) ←
    finishCellsBytesWith cfg' lib.input.program front lib.entries lib.nUser lib.diags ll
      externTable addrNames
  pure (lib, cert, art)

/-- **Optimized counted-cells `--stdin` producer from `Recheck.Input`**. -/
def produceOptCellsBytesPrepared (cfg : Config) (inp : Recheck.Input)
    (ll : ListLayout := {})
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (NatLib.Prepared × CellsOptCert × CellsArtifact) := do
  let (lib, cfg', front) ← cellsBytesFront cfg inp
  let (cert, art) ←
    finishOptCellsBytesWith cfg' lib.input.program front lib.entries lib.nUser lib.diags ll
      externTable addrNames
  pure (lib, cert, art)

end IxCC.Recheck.RcReplay
