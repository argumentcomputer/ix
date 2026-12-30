import IxCC.Recheck.Rc.CellsBytesReplay
import IxCC.X86.Exe.StreamShell

/-! # Certified Counted-Cells DR3 `StreamShell` (`--stream`) Replay & Producers

Wires the DR3 streaming `ByteArray` I/O shell (`X86.Exe.StreamShell`) directly into the certified
counted-cells (`natCells := true`) pipeline, eliminating the `32 B/B` `layList` + `wrapOfList`
`List UInt8` cons-cell overhead of `--stdin` (`X86.Exe.Bytes`) and supporting BOTH
`ByteArray → ByteArray` (raw stdout emission) and `ByteArray → Bool`/enum (exit-code emission):

* `seedStreamFir`: right after `FirOpt.runRaw` (before `Box.run`), appends a 2-instruction synthetic
  export `seedFn = P.size` (`v0 := arrReplicate 1 255; v1 := call rootFn [v0]; ret v1`) in place of
  `rootFn` at `exports[0]`. This seeds `ShapeInfer.runCells` so `rootFn`'s parameter 0 receives
  shape `.arr (.natLt 256) none` (`.packed .w8`, `1 B/B`!), keeps `rootFn` reachable in `userSet`,
  preserves `NatLib` slow-entry exports in `exports.tail`, and passes `Raw.arrLayoutOk`, `Box.run`,
  `Own.Plain`, `Cfg.Rc`, and `ArrayInline.lowerPublic` completely unmodified!
* `streamByteArrEntry`: 3-block SysV export (`streamSymbol sym := sym ++ ".stream"`) taking
  `ioPtr` (the immortal DR3 `.packed .w8` `StaticArrCell` filled by `StreamShell`):
  - loads `len := [ioPtr + 8]`;
  - if `len == 0`, tail-calls `rootFn [1]` (the empty `ByteArray` immediate `.ctor0 (Fir.arrInfo 0)`);
  - if `len > 0`, calls `Ops.extract (.packed .w8)` (`(u8KindFns layout).extract`) on
    `[ioPtr, 0, len]` to copy into a fresh unique (`refs = 1`) dynamic `.packed .w8` `ArrCell` in
    standard `CellsHeapState`, then tail-calls `rootFn [arr]`.
  After `Lir.Gc.compactExports`, `seedFn` is unreachable from `.stream` and dropped completely
  (zero bytes of code overhead!).
* `runCellsStream`, `runOptCellsStream`, `produceCellsStream`, `produceOptCellsStream`,
  `buildCellsStreamExe`, `produceCellsStreamUncert`.

Production module: imports no proof modules beyond `CellsBytesReplay` and `StreamShell`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

open IxCC.Rt.Rc.Array (ListLayout)

/-! ## Synthetic `.packed .w8` seed & DR3 `StreamShell` entry wrapper -/

/-- The export symbol of a counted-cells root's DR3 `--stream` entry wrapper (`<sym>.stream`),
disjoint from `<sym>`, `<sym>.placed`, `<sym>.bytes`, `cx_init`, and `cx_drop`. -/
def streamSymbol (sym : String) : String := sym ++ ".stream"

/-- Seed `rootFn` (export 0, arity 1) as an internal function called with a `.packed .w8` byte array
(`arrReplicate 1 255` : `.arr (.natLt 256) none`) from a 0-arg synthetic export `seedFn = P.size`,
preserving all remaining exports (`P.exports.tail`, including `NatLib` slow entries) and all
pre-existing function IDs `< P.size`. -/
def seedStreamFir (rootFn : Fir.FunId) (P : Fir.Program) : Fir.Program :=
  match P.exports[0]?, P.fun? rootFn with
  | some r0, some rf =>
    if r0 == rootFn && rf.params.length == 1 && (P.fun? P.size).isNone then
      let seedFn : Fir.FunId := P.size
      let seedFun : Fir.Fun :=
        { key := rf.key
          params := []
          body :=
            .bind 0 (.prim (.arr .replicate) [.lit (.nat 1), .lit (.nat 255)])
              (.bind 1 (.call rootFn [.var 0]) (.ret (.var 1)))
          vars := 2
          joins := 0 }
      { P with
        funs := P.funs.insert seedFn seedFun
        size := P.size + 1
        exports := seedFn :: P.exports.tail }
    else P
  | _, _ => P

/-- Entry wrapper bridging `X86.Exe.StreamShell`'s immortal `.packed .w8` `StaticArrCell` at
`ioPtr` (`v0`) to the internal counted-cells root `rootFn`:
* if `len = [ioPtr + 8] == 0`, tail-calls `rootFn [1]` (empty `ByteArray` immediate);
* otherwise calls `extractU8Fn [ioPtr, 0, len]` (`Ops.extract (.packed .w8)`) to materialize a
  fresh unique (`refs = 1`) dynamic `.packed .w8` `ArrCell` in the counted heap, then tail-calls
  `rootFn [arr]`. -/
def streamByteArrEntry (symbol : String) (extractU8Fn rootFn : Lir.FunId) : Lir.Func where
  name := symbol
  conv := .sysvExport symbol
  params := [0]
  results := 1
  blocks := #[
    -- 0: load len := [ioPtr + 8]; branch on len == 0
    { body := #[.assign 1 (.load .w64 .zero { base := some (.v 0), disp := 8 })]
      term := .br .eq .w64 (.v 1) (.imm 0) { target := 1 } { target := 2 } },
    -- 1: empty input -> tail-call rootFn(1)
    { term := .tail rootFn [.imm 1] },
    -- 2: non-empty input -> extract [0, len) into fresh unique .packed .w8 ArrCell, tail-call rootFn
    { body := #[.call [2] extractU8Fn [.v 0, .imm 0, .v 1]]
      term := .tail rootFn [.v 2] }
  ]

/-- Whether `rootFn`'s parameter `p0` has a certified `.packed .w8` byte-array shape accepting
every byte `0 .. 255` under `L`. -/
def streamInputShapeOk (L : Cfg.Rc.Raw.ArrLayout) (rootFn : Fir.FunId) (p0 : Fir.Var) : Bool :=
  L.arrKind rootFn p0 == .packed .w8 &&
    match (L.cert.fn rootFn).var p0 with
    | .arr e none => e.elemKind == .packed .w8 && (Shape.Shape.natLt 256).le e
    | _ => false

/-- Append the counted-cells DR3 `--stream` entry wrapper (`streamByteArrEntry`) to
`f.lowered.runtime.program` at `entryFn = funcs.size`, targeting the internal counted-cells root
`rootFn`, after checking that `rootFn` takes 1 tagged non-word `.packed .w8` byte-array parameter,
returns a tagged value, belongs to `userSet`, and passes `Lir.Program.check`. -/
def wrapCellsStreamProgram (f : CellsFront) (rootFn : Fir.FunId) :
    Option (Lir.Program × Lir.FunId × String) :=
  match f.lowered.runtime.roots[0]?, f.fir.fun? rootFn, f.lowered.runtime.program.funcs[rootFn]? with
  | some (_, sym), some rfFir, some rf =>
    match rfFir.params with
    | [(p0, _)] =>
      let arrL := Cfg.Rc.ArrayNative.verifiedArrLayoutCells f.fir
      let W := Cfg.Rc.WordDefs.checkedWordDefs f.cfg.base f.layout arrL
      let effL := Cfg.Rc.NatCells.cellsLayout W arrL
      if rootFn >= f.cfg.base.size ||
          rootFn == f.lowered.runtime.init || rootFn == f.lowered.drop ||
          Rt.NatCells.natPrims.any (fun op => f.slow.entry op == some rootFn) ||
          rf.params.length != 1 || rf.results != 1 ||
          (effL.retWidth rootFn).isSome || (effL.varWidth rootFn p0).isSome ||
          W.mem rootFn p0 || !streamInputShapeOk arrL rootFn p0 ||
          !(Cfg.Rc.NatCells.reachFrom f.fir
              (f.fir.exports.filter fun g =>
                !(Rt.NatCells.natPrims.filterMap f.slow.entry).contains g)).contains rootFn then
        none
      else
        let entrySym := streamSymbol sym
        let entryFn := f.lowered.runtime.program.funcs.size
        let extractU8Fn := (Cfg.Rc.ArrayNative.u8KindFns f.layout).extract
        let entryFunc := streamByteArrEntry entrySym extractU8Fn rootFn
        let funcs' := f.lowered.runtime.program.funcs.push entryFunc
        let prog' : Lir.Program := { f.lowered.runtime.program with main := entryFn, funcs := funcs' }
        match prog'.check with
        | .ok () => some (prog', entryFn, entrySym)
        | .error _ => none
    | _ => none
  | _, _, _ => none

/-! ## Certified DR3 `--stream` replay checkers (`runCellsStreamFront`, `runCellsStream`,
`runOptCellsStream`) -/

/-- Replay the front half of the counted-cells DR3 `--stream` pipeline: seeds root 0 via
`seedStreamFir` right after `FirOpt.runRaw`, then runs `Box.run`, `admitNatCells`,
`Cfg.Rc.generate`, `checkScopedProgramN true`, `NatLib.slowChecked`, and
`ArrayInline.lowerPublic … (natCells := true) (slow := slow)`. -/
def runCellsStreamFront (cfg : Config) (P : Src.Program) (c : CellsCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err (CellsFront × Fir.FunId) := do
  let (src, checked) ← Recheck.front cfg P c.base
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let anf ← Recheck.anfOf c.base src lam Recheck.NatCells.cellsMaxBackWork
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let rawOptFir := Own.Plain.FirOpt.runRaw cfg.copyGate rawFir
  let some rootFn := rawOptFir.exports[0]? |
    throw { stage := .rt, code := "cells.stream", message := "stream program has no export 0" }
  unless (rawOptFir.fun? rootFn).map (·.params.length) == some 1 &&
      (rawOptFir.fun? rawOptFir.size).isNone do
    throw { stage := .rt, code := "cells.stream",
            message := "stream root 0 must have exactly 1 parameter and fresh seed slot" }
  let optFir := seedStreamFir rootFn rawOptFir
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
  pure ({ src, checked, lam, anf, rawFir, optFir, boxedFir, fir, admittedOwn,
          cfg := candidate, slow, lowered, natLibEntries, nUser }, rootFn)

/-- Build `roots` for a seeded stream artifact so root 0 records the real 1-arg `rootFn`
instead of the 0-arg synthetic `seedFn`. -/
private def streamRootsOf (cfg : Config) (f : CellsFront) (rootFn : Fir.FunId) : List Root :=
  let exps := rootFn :: f.cfg.base.exports.tail
  let rows := (List.range f.src.roots.length).zip
    (f.src.roots.zip (exps.zip f.lowered.runtime.roots))
  Recheck.rootsOf cfg f.src f.cfg.base f.lowered.runtime rows

/-- **Certified unoptimized counted-cells DR3 `--stream` replay**. -/
def runCellsStream (cfg : Config) (P : Src.Program) (c : CellsCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err (CellsArtifact × Fir.FunId) := do
  let (f, rootFn) ← runCellsStreamFront cfg P c natLibEntries nUser diags ll
  let some (prog', entryFn, _) := wrapCellsStreamProgram f rootFn |
    throw { stage := .rt, code := "cells.stream",
            message := "counted-cells stream entry wrapper declined (root 0 must take a packed ByteArray and return a tagged value)" }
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
  let gcMap := ((List.range prog'.funcs.size).map some).toArray
  pure
    ({ src := f.src, checked := f.checked, lam := f.lam, anf := f.anf,
       rawFir := f.rawFir, optFir := f.optFir, boxedFir := f.boxedFir, fir := f.fir,
       admittedOwn := f.admittedOwn, cfg := f.cfg, slow := f.slow, lowered := f.lowered,
       optLir := prog', compactLir := prog', gcMap,
       xv, xl, backend,
       roots := streamRootsOf cfg f rootFn,
       natLibEntries := f.natLibEntries, nUser := f.nUser }, rootFn)

/-- **Certified optimized counted-cells DR3 `--stream` replay** (with `Lir.Opt` trace replay and
`Lir.Gc.compactExports`, which drops the synthetic `seedFn` completely). -/
def runOptCellsStream (cfg : Config) (P : Src.Program) (c : CellsOptCert)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err (CellsArtifact × Fir.FunId) := do
  let (f, rootFn) ← runCellsStreamFront cfg P c.cells natLibEntries nUser diags ll
  let some (prog', entryFn, _) := wrapCellsStreamProgram f rootFn |
    throw { stage := .rt, code := "cells.stream",
            message := "counted-cells stream entry wrapper declined (root 0 must take a packed ByteArray and return a tagged value)" }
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
  pure
    ({ src := f.src, checked := f.checked, lam := f.lam, anf := f.anf,
       rawFir := f.rawFir, optFir := f.optFir, boxedFir := f.boxedFir, fir := f.fir,
       admittedOwn := f.admittedOwn, cfg := f.cfg, slow := f.slow, lowered := f.lowered,
       optLir, compactLir, gcMap, xv, xl, backend,
       roots := streamRootsOf cfg f rootFn,
       natLibEntries := f.natLibEntries, nUser := f.nUser }, rootFn)

/-- Convenience wrapper running `runCellsStream` on a `NatLib.Prepared` input. -/
def runCellsStreamPrepared (cfg : Config) (lib : NatLib.Prepared) (c : CellsCert)
    (ll : ListLayout := {}) : Except Err (CellsArtifact × Fir.FunId) :=
  runCellsStream cfg lib.input.program c lib.entries lib.nUser lib.diags ll

/-- Convenience wrapper running `runOptCellsStream` on a `NatLib.Prepared` input. -/
def runOptCellsStreamPrepared (cfg : Config) (lib : NatLib.Prepared) (c : CellsOptCert)
    (ll : ListLayout := {}) : Except Err (CellsArtifact × Fir.FunId) :=
  runOptCellsStream cfg lib.input.program c lib.entries lib.nUser lib.diags ll

/-! ## DR3 `StreamShell` result classification & certified executable builders -/

/-- Classify the DR3 `StreamShell` output mode (`.byteArray` or `.exitCode`) for a counted-cells
stream artifact, checking that root 0 takes a native-array `ByteArray` and either returns a
`.packed .w8` `ByteArray` or a field-less enumeration of at most 256 constructors. -/
def streamResultKindOf (art : CellsArtifact) (rootFn : Fir.FunId) :
    Except Err (Root × X86.Exe.StreamShell.StreamResult) := do
  let err := fun (code message : String) => ({ stage := .exe, code, message } : Err)
  let some root := art.roots.head? | throw (err "exe.root" "the program has no root")
  let some ids := Exe.rootByteArrayIds? art.src root |
    throw (err "exe.params" s!"root {root.name} does not take exactly one ByteArray; \
      --stream passes standard input as a packed ByteArray")
  unless byteArrLayoutOkCells art ids do
    throw (err "exe.params" s!"root {root.name}'s ByteArray representation does not match \
      the native-array counted-cells layout")
  let retIsByteArray : Bool :=
    match art.src.decl? root.const with
    | some d => d.lvls == 0 && Exe.isByteArrayType art.src d.type.pis.2
    | none => false
  if retIsByteArray then
    let arrL := Cfg.Rc.ArrayNative.verifiedArrLayoutCells art.fir
    unless arrL.arrRetKind rootFn == .packed .w8 do
      throw (err "exe.result" s!"root {root.name} returns ByteArray, but its certified layout \
        is not .packed .w8")
    pure (root, .byteArray)
  else
    match root.ty with
    | some (sig, .ind i) =>
      if CompileClaim.isImmortalViewType sig (.ind i) &&
          (sig.inds[i]?.map List.length).getD 0 ≤ 256 then
        pure (root, .exitCode)
      else throw (err "exe.result" s!"root {root.name} returns a constructor type unsupported by --stream")
    | _ =>
      throw (err "exe.result" s!"root {root.name}: --stream supports ByteArray or field-less \
        enumeration (≤ 256 ctors, e.g. Bool) results")

/-- Build and validate the DR3 `StreamShell` ELF executable for root 0 of `art`. -/
def buildCellsStreamExe (art : CellsArtifact) (rootFn : Fir.FunId)
    (layout : X86.Exe.StreamShell.StreamLayout) :
    Except Err (Σ res : X86.Exe.StreamShell.StreamResult, Σ sym : String,
      X86.Exe.StreamShell.Certified layout res sym art.backend.object) := do
  let (root, res) ← streamResultKindOf art rootFn
  unless layout.check do
    throw { stage := .exe, code := "exe.layout", message := "invalid StreamLayout" }
  let sym := streamSymbol root.symbol
  match X86.Exe.StreamShell.writeChecked layout res sym art.backend.object with
  | .ok c => pure ⟨res, sym, c⟩
  | .error e => throw { stage := .exe, code := "exe.write", message := e.render }

/-- Build and validate the DR3 `StreamShell` ELF executable bytes for root 0 of `art`. -/
def buildCellsStreamExeBytes (art : CellsArtifact) (rootFn : Fir.FunId)
    (layout : X86.Exe.StreamShell.StreamLayout) : Except Err ByteArray := do
  let ⟨_, _, c⟩ ← buildCellsStreamExe art rootFn layout
  pure c.checked.bytes

/-! ## Untrusted counted-cells DR3 `--stream` producers -/

/-- Produce an unoptimized counted-cells DR3 `--stream` `CellsCert` from an already-produced
`ProducedFir` and re-verify it via `runCellsStream`. -/
def finishCellsStreamWith (cfg : Config) (P : Src.Program) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err (CellsCert × CellsArtifact × Fir.FunId) := do
  let some rootFn := front.firRawOpt.exports[0]? |
    throw { stage := .rt, code := "cells.stream", message := "stream program has no export 0" }
  unless (front.firRawOpt.fun? rootFn).map (·.params.length) == some 1 do
    throw { stage := .rt, code := "cells.stream",
            message := "stream root 0 must have exactly 1 parameter" }
  let seeded := seedStreamFir rootFn front.firRawOpt
  let front' := { front with firRawOpt := seeded, fir := Own.Plain.plainLowerFir seeded }
  let pl ← produceCellsLowered cfg front' natLibEntries nUser diags ll
  let boxed := Cfg.Rc.NatCells.Box.run seeded
  let fir := Own.Plain.plainLowerFir boxed
  let f : CellsFront := {
    src := front.src, checked := front.checked, lam := front.lam, anf := front.anf,
    rawFir := front.rawFir, optFir := seeded, boxedFir := boxed, fir,
    admittedOwn := pl.admittedOwn,
    cfg := pl.cfg, slow := pl.slow, lowered := pl.lowered,
    natLibEntries, nUser }
  let some (prog', entryFn, _) := wrapCellsStreamProgram f rootFn |
    throw { stage := .rt, code := "cells.stream",
            message := "counted-cells stream entry wrapper declined" }
  let reps := f.repsBytes entryFn
  let layout : Cfg.Rc.Native.Layout :=
    ⟨pl.cfg.base.size, pl.cfg.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := layout.arrEnv cfg.env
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
  let (art, rootFn') ← runCellsStream cfg P cert natLibEntries nUser diags ll
  pure (cert, art, rootFn')

/-- Produce an optimized counted-cells DR3 `--stream` `CellsOptCert` (with `Lir.Opt.runTraced` and
`Lir.Gc.compactExports`) from an already-produced `ProducedFir` and re-verify it via
`runOptCellsStream`. -/
def finishOptCellsStreamWith (cfg : Config) (P : Src.Program) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {}) : Except Err (CellsOptCert × CellsArtifact × Fir.FunId) := do
  let some rootFn := front.firRawOpt.exports[0]? |
    throw { stage := .rt, code := "cells.stream", message := "stream program has no export 0" }
  unless (front.firRawOpt.fun? rootFn).map (·.params.length) == some 1 do
    throw { stage := .rt, code := "cells.stream",
            message := "stream root 0 must have exactly 1 parameter" }
  let seeded := seedStreamFir rootFn front.firRawOpt
  let front' := { front with firRawOpt := seeded, fir := Own.Plain.plainLowerFir seeded }
  let pl ← produceCellsLowered cfg front' natLibEntries nUser diags ll
  let boxed := Cfg.Rc.NatCells.Box.run seeded
  let fir := Own.Plain.plainLowerFir boxed
  let f : CellsFront := {
    src := front.src, checked := front.checked, lam := front.lam, anf := front.anf,
    rawFir := front.rawFir, optFir := seeded, boxedFir := boxed, fir,
    admittedOwn := pl.admittedOwn,
    cfg := pl.cfg, slow := pl.slow, lowered := pl.lowered,
    natLibEntries, nUser }
  let some (prog', entryFn, _) := wrapCellsStreamProgram f rootFn |
    throw { stage := .rt, code := "cells.stream",
            message := "counted-cells stream entry wrapper declined" }
  let preLir := stubCellsProgram prog'
  let (optLir, optTrace) := Lir.Opt.runTraced preLir
    (OptReplay.optDeny cfg pl.cfg.base preLir)
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let reps := Lir.Gc.remapReps gcMap (f.repsBytes entryFn)
  let layout : Cfg.Rc.Native.Layout :=
    ⟨pl.cfg.base.size, pl.cfg.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := OptReplay.remapXlEnv gcMap (layout.arrEnv cfg.env)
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
  let (art, rootFn') ← runOptCellsStream cfg P cert natLibEntries nUser diags ll
  pure (cert, art, rootFn')

/-- **Unoptimized counted-cells DR3 `--stream` producer** on a `Src.Program`. -/
def produceCellsStream (cfg : Config) (P : Src.Program)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {})
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none) : Except Err (CellsCert × CellsArtifact × Fir.FunId) := do
  let front ← produceCellsFirFromProgram cfg P tableCert? ann? (splitUserRoots? := some nUser)
  finishCellsStreamWith cfg P front natLibEntries nUser diags ll

/-- **Optimized counted-cells DR3 `--stream` producer** on a `Src.Program`. -/
def produceOptCellsStream (cfg : Config) (P : Src.Program)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : ListLayout := {})
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none) : Except Err (CellsOptCert × CellsArtifact × Fir.FunId) := do
  let front ← produceCellsFirFromProgram cfg P tableCert? ann? (splitUserRoots? := some nUser)
  finishOptCellsStreamWith cfg P front natLibEntries nUser diags ll

/-- **Unoptimized counted-cells DR3 `--stream` producer from `Recheck.Input`** (with
`nativeArrays := true` so `ByteArray` lowers to `.packed .w8` native arrays). -/
def produceCellsStreamPrepared (cfg : Config) (inp : Recheck.Input)
    (ll : ListLayout := {}) :
    Except Err (NatLib.Prepared × CellsCert × CellsArtifact × Fir.FunId) := do
  let (lib, cfg', front) ← Recheck.NatCells.cellsFront cfg inp
  let (cert, art, rootFn) ←
    finishCellsStreamWith cfg' lib.input.program front lib.entries lib.nUser lib.diags ll
  pure (lib, cert, art, rootFn)

/-- **Optimized counted-cells DR3 `--stream` producer from `Recheck.Input`**. -/
def produceOptCellsStreamPrepared (cfg : Config) (inp : Recheck.Input)
    (ll : ListLayout := {}) :
    Except Err (NatLib.Prepared × CellsOptCert × CellsArtifact × Fir.FunId) := do
  let (lib, cfg', front) ← Recheck.NatCells.cellsFront cfg inp
  let (cert, art, rootFn) ←
    finishOptCellsStreamWith cfg' lib.input.program front lib.entries lib.nUser lib.diags ll
  pure (lib, cert, art, rootFn)

/-- Fast uncertified DR3 `--stream` staging route (no certificate, no replay; mirrors
`Recheck.NatCells.produceObject`). -/
def produceCellsStreamUncert (cfg : Config) (inp : Recheck.Input)
    (ll : ListLayout := {}) : Except Err (CellsArtifact × Fir.FunId) := do
  let (lib, cfg', front) ← Recheck.NatCells.cellsFront cfg inp
  let some rootFn := front.firRawOpt.exports[0]? |
    throw { stage := .rt, code := "cells.stream", message := "stream program has no export 0" }
  unless (front.firRawOpt.fun? rootFn).map (·.params.length) == some 1 do
    throw { stage := .rt, code := "cells.stream",
            message := "stream root 0 must have exactly 1 parameter" }
  let seeded := seedStreamFir rootFn front.firRawOpt
  let front' := { front with firRawOpt := seeded, fir := Own.Plain.plainLowerFir seeded }
  let pl ← produceCellsLowered cfg' front' lib.entries lib.nUser lib.diags ll
  let boxed := Cfg.Rc.NatCells.Box.run seeded
  let fir := Own.Plain.plainLowerFir boxed
  let f : CellsFront := {
    src := front.src, checked := front.checked, lam := front.lam, anf := front.anf,
    rawFir := front.rawFir, optFir := seeded, boxedFir := boxed, fir,
    admittedOwn := pl.admittedOwn,
    cfg := pl.cfg, slow := pl.slow, lowered := pl.lowered,
    natLibEntries := lib.entries, nUser := lib.nUser }
  let some (prog', entryFn, _) := wrapCellsStreamProgram f rootFn |
    throw { stage := .rt, code := "cells.stream",
            message := "counted-cells stream entry wrapper declined" }
  let preLir := stubCellsProgram prog'
  let optLir := Lir.Opt.run preLir (OptReplay.optDeny cfg' pl.cfg.base preLir)
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let reps := Lir.Gc.remapReps gcMap (f.repsBytes entryFn)
  let layout : Cfg.Rc.Native.Layout :=
    ⟨pl.cfg.base.size, pl.cfg.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := OptReplay.remapXlEnv gcMap (layout.arrEnv cfg'.env)
  let (xv, _) ← (Xv.Select.runFor cfg'.isa compactLir).mapError Err.ofSelect
  let allocated ← (Xv.Alloc.runProducer rcEnv xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let frames := Xv.Stacking.produce allocated.program
  let stacked ← (Xv.Stacking.run allocated.program frames reps rcEnv).mapError
    (Err.ofBackend ∘ .stacking)
  let order := X86.Layout.Order.produce (X86.Layout.tunnel stacked.program) stacked.shape
  let bcfg : Backend.Config :=
    { pl.lowered.runtime.config (cellsOptProvenance cfg' f) with
      layouts := some frames, order := some order, reps, env := rcEnv }
  let (stacked2, program, exports) ← (Backend.lay allocated.program bcfg).mapError Err.ofBackend
  Recheck.checkSymbols stacked2.exports
  let backend ←
    (Backend.finish allocated.program.main stacked2 program exports (cellsOptProvenance cfg' f)).mapError
      Err.ofBackend
  pure
    ({ src := f.src, checked := f.checked, lam := f.lam, anf := f.anf,
       rawFir := f.rawFir, optFir := f.optFir, boxedFir := f.boxedFir, fir := f.fir,
       admittedOwn := f.admittedOwn, cfg := f.cfg, slow := f.slow, lowered := f.lowered,
       optLir, compactLir, gcMap, xv, xl := allocated.program, backend,
       roots := streamRootsOf cfg' f rootFn,
       natLibEntries := f.natLibEntries, nUser := f.nUser }, rootFn)

end IxCC.Recheck.RcReplay
