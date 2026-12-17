import IxCC.Recheck.Rc.CellsReplay
import IxCC.X86.Exe.CellsBytes
import IxCC.Exe

/-! # Certified Counted-Cells Standard-Input (`--stdin`) Replay (`IxCC.Recheck.Rc.CellsBytesReplay`)

Pure, total, D17-compliant replay checkers and executable builders for counted-cells
(`natCells := true`) standard-input (`ByteArray → Nat | Enum`) executables backed by
`X86.Exe.CellsBytes`:

* `wrapCellsBytesProgram`: demotes root 0's `NatCells` wrapper (`f.lowered.runtime.roots[0]?`) to
  `.internal` and appends a SysV export entry (`entryFn = funcs.size`) calling root 0's internal
  FIR function (`f.cfg.base.exports[0]?`) directly after converting `X86.Exe.Bytes.layList`'s
  `List UInt8` argument:
  - when `(Lam.Erase.Input.ofProgram f.src f.checked).hasArray = true`: `cellsBytesArrEntry`
    invokes `Rt.Rc.Array.wrapOfList` (`Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10`) to build a
    fresh dynamic `.boxed` array (`refs = 1`);
  - when `hasArray = false`: `cellsBytesListEntry` re-stamps each `List.cons` header from
    `Rt.immortalHeader 2 1` to `Rt.Rc.dynamicHeader 2 3 1 1`.
* `runCellsBytes` / `runOptCellsBytes`: reuse `runCellsFront`, `stubCellsProgram`,
  `OptReplay.optStage`, and `Lir.Gc.compactExports`, preserving `natLibEntries`, `nUser`, and
  `gcMap`.
* `CellsArtifact.exeBytesInput`, `buildCellsBytesExe`, `buildCellsBytesExeBytes`: validate the
  `ByteArray` ABI layout (`Exe.rootByteArrayIds?` + `cellsByteArrLayoutOk` /
  `cellsByteListLayoutOk`) and build the checked `X86.Exe.CellsBytes.Certified` executable. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Rt.Rc.Array (ListLayout)

/-! ## Entry wrappers bridging `X86.Exe.Bytes.layList` to counted-cells roots -/

/-- Counted-cells `--stdin` entry wrapper when `hasArray = true`: converts the `List UInt8` laid out
by `X86.Exe.Bytes.layList` into a fresh dynamic `.boxed` array via `Rt.Rc.Array.wrapOfList`
(`wrapOfListFn`), then tail-calls the internal root function `rootFn`. -/
def cellsBytesArrEntry (sym : String) (wrapOfListFn rootFn : Lir.FunId) : Lir.Func where
  name := sym
  params := [0]
  results := 1
  conv := .sysvExport sym
  blocks := #[{
    body := #[.call [1] wrapOfListFn [.v 0]]
    term := .tail rootFn [.v 1]
  }]

/-- Counted-cells `--stdin` entry wrapper when `hasArray = false`: walks the `List.cons` chain laid
out by `X86.Exe.Bytes.layList`, re-stamping each cell's 64-bit header in place from
`Rt.immortalHeader 2 1` to `Rt.Rc.dynamicHeader 2 3 1 1`, then tail-calls `rootFn`. -/
def cellsBytesListEntry (sym : String) (rootFn : Lir.FunId) : Lir.Func where
  name := sym
  params := [0]
  results := 1
  conv := .sysvExport sym
  blocks := #[
    { term := .jump { target := 1, args := [.v 0] } },
    { params := [1]
      term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } },
    { body := #[
        .store .w64 { base := some (.v 1), disp := 0 } (.imm (Rt.Rc.dynamicHeader 2 3 1 1)),
        .assign 2 (.load .w64 .zero { base := some (.v 1), disp := 16 })
      ]
      term := .jump { target := 1, args := [.v 2] } },
    { term := .tail rootFn [.v 0] }]

/-- Whether `Lam.Erase` erases `Array` to `Lam.Val.con .arr` for a counted-cells front half. -/
def cellsHasArray (src : Src.Program) (checked : Src.Relevance.Checked) : Bool :=
  (Lam.Erase.Input.ofProgram src checked).hasArray

/-- Wrap `f.lowered.runtime.program` for `--stdin`: demotes root 0's `NatCells` wrapper `wrapFn` to
`.internal` and appends `cellsBytesArrEntry` or `cellsBytesListEntry` at `entryFn = funcs.size`
targeting root 0's internal function `rootFn` (`f.cfg.base.exports[0]?`), checking
`Lir.Program.check`. -/
def wrapCellsBytesProgram (f : CellsFront) : Option (Lir.Program × Lir.FunId) :=
  match f.cfg.base.exports[0]?, f.lowered.runtime.roots[0]? with
  | some rootFn, some (wrapFn, sym) =>
    if wrapFn == f.lowered.runtime.init || wrapFn == f.lowered.drop || wrapFn == rootFn then none
    else
      match f.lowered.runtime.program.funcs[wrapFn]?, f.lowered.runtime.program.funcs[rootFn]? with
      | some wf, some rf =>
        if rf.params.length == 1 && rf.results == 1 && rf.conv == .internal then
          let entryFn := f.lowered.runtime.program.funcs.size
          let entryFunc :=
            if cellsHasArray f.src f.checked then
              cellsBytesArrEntry sym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
            else
              cellsBytesListEntry sym rootFn
          let funcs' :=
            (f.lowered.runtime.program.funcs.set! wrapFn { wf with conv := .internal }).push entryFunc
          let prog' : Lir.Program :=
            { f.lowered.runtime.program with main := entryFn, funcs := funcs' }
          match prog'.check with
          | .ok () => some (prog', entryFn)
          | .error _ => none
        else none
      | _, _ => none
  | _, _ => none

/-! ## Backend configurations -/

/-- Argument representations for a wrapped counted-cells `--stdin` program: `entryFn` receives one
untagged word (`ArgRep.word`), while all other exports keep `f.reps`. -/
def CellsFront.repsBytes (f : CellsFront) (entryFn : Lir.FunId) :
    Lir.FunId → Option (List Xv.Stacking.ArgRep) :=
  fun fn => if fn == entryFn then some [.word] else f.reps fn

/-- Backend configuration for unoptimized counted-cells `--stdin` replay (`runCellsBytes`). -/
def cellsBytesBackendConfig (cfg : Config) (f : CellsFront) (entryFn : Lir.FunId)
    (c : Recheck.Cert) : Backend.Config :=
  { cellsBackendConfig cfg f c with reps := f.repsBytes entryFn }

/-- Backend configuration for optimized counted-cells `--stdin` replay (`runOptCellsBytes`) after
`Lir.Gc.compactExports`. -/
def cellsOptBytesBackendConfig (cfg : Config) (f : CellsFront) (entryFn : Lir.FunId)
    (c : Recheck.Cert) (gcMap : Array (Option Lir.FunId)) : Backend.Config :=
  { cellsOptBackendConfig cfg f c gcMap with reps := Lir.Gc.remapReps gcMap (f.repsBytes entryFn) }

/-! ## Certified replay checkers (`runCellsBytes`, `runOptCellsBytes`) -/

/-- Certified unoptimized counted-cells `--stdin` replay: runs `runCellsFront`, wraps root 0 via
`wrapCellsBytesProgram`, selects Xv, validates and applies the allocation certificate, checks
distinct export symbols, and emits the checked ELF64 object. -/
def runCellsBytes (cfg : Config) (P : Src.Program) (c : CellsCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err CellsArtifact := do
  let f ← runCellsFront cfg P c natLibEntries nUser diags ll
  let some (prog', entryFn) := wrapCellsBytesProgram f |
    throw { stage := .rt, code := "rc.stdin",
            message := "counted-cells stdin entry wrapper declined (root 0 must have 1 internal param and 1 result)" }
  let bcfg := cellsBytesBackendConfig cfg f entryFn c.base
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

/-- Certified optimized counted-cells `--stdin` replay: runs `runCellsFront`, wraps root 0 via
`wrapCellsBytesProgram`, stubs unreachable functions (`stubCellsProgram`), replays the shipped LIR
optimization trace (`OptReplay.optStage`), compacts unreachable functions
(`Lir.Gc.compactExports`), validates and applies the allocation certificate under the GC-remapped
`cellsOptBytesBackendConfig`, checks distinct export symbols, and emits the checked ELF64 object. -/
def runOptCellsBytes (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err CellsArtifact := do
  let f ← runCellsFront cfg P c.cells natLibEntries nUser diags ll
  let some (prog', entryFn) := wrapCellsBytesProgram f |
    throw { stage := .rt, code := "rc.stdin",
            message := "counted-cells stdin entry wrapper declined (root 0 must have 1 internal param and 1 result)" }
  let preLir := stubCellsProgram prog'
  let optLir ← OptReplay.optStage
    (OptReplay.optDeny cfg f.cfg.base preLir)
    preLir c.trace
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let bcfg := cellsOptBytesBackendConfig cfg f entryFn c.cells.base gcMap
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
      optLir, compactLir, gcMap,
      xv, xl, backend,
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

/-! ## `ByteArray` ABI validation and executable builders -/

/-- Native-array `ByteArray` layout check for a counted-cells artifact (`I.hasArray = true`). -/
def cellsByteArrLayoutOk (a : CellsArtifact) (ids : Exe.ByteArrayIds) : Bool :=
  let I := Lam.Erase.Input.ofProgram a.src a.checked
  I.hasArray &&
  I.arrayPinsOkB &&
  I.wordUnboxAtB .w8 &&
  I.unboxesAt0B ids.baMk 1 &&
  I.known.arrayMk == some ids.arrMk &&
  I.known.listNil == some ids.listNil &&
  I.known.listCons == some ids.listCons

/-- Cons-list `ByteArray` layout check for a counted-cells artifact (`I.hasArray = false`). -/
def cellsByteListLayoutOk (a : CellsArtifact) (ids : Exe.ByteArrayIds) : Bool :=
  let I := Lam.Erase.Input.ofProgram a.src a.checked
  let T := Rt.Lower.tables a.cfg.base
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

/-- Standard-input fragment check on a `CellsArtifact`: root 0 takes a single `ByteArray` whose
runtime layout matches `cellsByteArrLayoutOk` (when `cellsHasArray`) or `cellsByteListLayoutOk`
(otherwise), and returns a `Nat` or a field-less constructor of an all-field-less inductive. -/
def CellsArtifact.fragmentBytes (a : CellsArtifact) : Except Err (Root × X86.Exe.ResultKind) := do
  let err := fun (code message : String) => ({ stage := .exe, code, message } : Err)
  let some root := a.roots.head? | throw (err "exe.root" "the program has no root")
  let some ids := Exe.rootByteArrayIds? a.src root |
    throw (err "exe.params" s!"root {root.name} does not take exactly one ByteArray; \
      a standard-input executable passes standard input as one ByteArray")
  if cellsHasArray a.src a.checked then
    unless cellsByteArrLayoutOk a ids do
      throw (err "exe.params" s!"root {root.name}'s ByteArray representation does not match \
        the native-array standard-input layout")
  else
    unless cellsByteListLayoutOk a ids do
      throw (err "exe.params" s!"root {root.name}'s ByteArray representation does not match \
        the standard-input list layout")
  match root.ty with
  | some (_, .nat) => pure (root, .nat)
  | some (sig, .ind i) =>
    if CompileClaim.isImmortalViewType sig (.ind i) then
      pure (root, .enum ((sig.inds[i]?.map List.length).getD 0))
    else throw (err "exe.result" s!"root {root.name} returns constructors with fields")
  | some (_, .arr _) => throw (err "exe.result" s!"root {root.name} returns an array")
  | none => throw (err "exe.result" s!"root {root.name} has no readback type")

/-- Build the `X86.Exe.Input` targeting root 0's wrapped `--stdin` entry symbol (`root.symbol`). -/
def CellsArtifact.exeBytesInput (a : CellsArtifact) (layout : X86.Exe.Layout) :
    Except Err X86.Exe.Input := do
  let (root, result) ← a.fragmentBytes
  unless layout.check do
    throw { stage := .exe, code := "exe.layout", message := X86.Exe.Error.layout.render }
  pure { object := a.object, root := root.symbol, arity := 1, result, layout }

/-- Build and validate the counted-cells `--stdin` ELF executable for root 0 of `art`. -/
def buildCellsBytesExe (art : CellsArtifact) (layout : X86.Exe.Layout) :
    Except Err (Σ i : X86.Exe.Input, X86.Exe.CellsBytes.Certified i) := do
  let i ← art.exeBytesInput layout
  match X86.Exe.CellsBytes.writeChecked i with
  | .ok c => pure ⟨i, c⟩
  | .error e => throw { stage := .exe, code := "exe.write", message := e.render }

/-- Build and validate the counted-cells `--stdin` ELF executable for root 0 of `art`, returning
its ELF bytes. -/
def buildCellsBytesExeBytes (art : CellsArtifact) (layout : X86.Exe.Layout) :
    Except Err ByteArray := do
  let ⟨_, c⟩ ← buildCellsBytesExe art layout
  pure c.checked.bytes

end IxCC.Recheck.RcReplay
