import IxCC.Recheck.OptReplayCore
import IxCC.Cfg.Rc.NatCells
import IxCC.Recheck.NatLib
import IxCC.Cfg.Rc.NatCells.Box
import IxCC.Fir.Print
import IxCC.X86.Exe.ValidateK
import IxCC.X86.Exe.CellsCode
import IxCC.CompileClaim
import IxCC.Xv.ExternLower

/-! # The uncertified big-`Nat` route (`IxCC.Recheck.NatCells`)

`ixcc compile --nat-cells` (only with `--replay-only`): the plain-RC `--opt` producer
(`OptReplay.finishPlainRcOptWith`'s steps) with the lowering `Cfg.Rc.ArrayInline.lowerPublic` under
`natCells := true`, the optimized `Fir` first given its explicit word coercions
(`Cfg.Rc.NatCells.Box.run`). It emits an object (`-o`) and, with `--exe FILE --no-embed-cert`, the
executable of the first root (`buildExe`), and no certificate: there is no replay, so nothing
about the object is checked beyond what the producer's own steps check. The `Nat` library is the
closure's own: the entries the program proves (`NatLib`), compiled as internal roots. -/

set_option autoImplicit false

namespace IxCC.Recheck.NatCells

open IxCC.Recheck.OptReplay (remapXlEnv)

/-- What `produceObject` gives: the object and the roots (`Recheck.rootsOf`) of `src`. -/
structure Produced where
  backend : Backend.Artifact
  src : Src.Program
  roots : List Root

/-- The executable writer's input for the first root (`Exe.fragment`'s rules: at most
`maxParams` `Nat` parameters, a `Nat` or a field-less constructor result), calling the root's
export on placed words (`Cfg.Rc.NatCells.placedSymbol`). -/
def exeInput (p : Produced) (layout : X86.Exe.Layout) : Except Err X86.Exe.Input := do
  let err := fun (code message : String) => ({ stage := .exe, code, message } : Err)
  let some root := p.roots.head? | throw (err "exe.root" "the program has no root")
  unless root.params ≤ maxParams && CompileClaim.rootParamsAllNat p.src root do
    throw (err "exe.params" s!"root {root.name}: an executable passes at most {maxParams} Nat parameters")
  let result ← match root.ty with
    | some (_, .nat) => pure X86.Exe.ResultKind.nat
    | some (sig, .ind i) =>
      if CompileClaim.isImmortalViewType sig (.ind i) then
        pure (.enum ((sig.inds[i]?.map List.length).getD 0))
      else throw (err "exe.result" s!"root {root.name} returns constructors with fields")
    | some (_, .arr _) => throw (err "exe.result" s!"root {root.name} returns an array")
    | none => throw (err "exe.result" s!"root {root.name} has no readback type")
  unless layout.check do throw (err "exe.layout" X86.Exe.Error.layout.render)
  pure { object := p.backend.object, root := Cfg.Rc.NatCells.placedSymbol root.symbol,
         arity := root.params, result, layout }

/-- The executable of the first root, without a certificate: the cells shell
(`X86.Exe.Cells.shell`), which passes and prints naturals of any size. -/
def buildExe (p : Produced) (layout : X86.Exe.Layout) : Except Err ByteArray := do
  let i ← exeInput p layout
  match X86.Exe.Cells.writeChecked i with
  | .ok c => pure c.checked.bytes
  | .error e => throw { stage := .exe, code := "exe.write", message := e.render }

/-- Replace functions unreachable from `p.main` and `.sysvExport` entries with one-block `trap`
stubs while preserving every `FunId` and export interface. -/
def stubCellsProgram (p : Lir.Program) : Lir.Program :=
  Lir.Gc.stubUnreachable (Lir.Gc.exportRoots p) p

/-- How each export of `lowered` passes its arguments: the functions `Cfg.Rc.NatCells.wrapRoots`
appends, from the first root's wrapper on, take words passed unchanged (a root's wrapper
(`Rt.NatCells.rootWrapper`) untagged words, a root's `placedExport` placed tagged words); every
other export as `lowered.reps` says. -/
def cellsReps (lowered : Cfg.Rc.Public.Lowered) (f : Lir.FunId) :
    Option (List Xv.Stacking.ArgRep) :=
  if lowered.runtime.roots.any (·.1 ≤ f) then
    lowered.runtime.program.funcs[f]?.map fun fn => fn.params.map fun _ => .word
  else lowered.reps f

/-- The cap on the middle end's back-end work (`Anf.backWork`) for the cells route
(`--nat-cells`). The cells producers (`cellsFront`, `RcReplay.cellsBytesFront`) and the cells
replay (`RcReplay.runCellsFront`) both run the middle end at this cap. The route compiles the
program with the `Nat` library's entries as extra roots, and the producer has to keep the two
apart (`Cfg.Rc.NatCells.librarySharing`); large multi-root closures such as the full 4-root
CachedFinal kernel checker together with all 16 `Nat` library entries start near `4 × 10^8` at P0
and need headroom for specialization, defunctionalization, and post-P8 separation. The cap only
changes which programs the route accepts, because the end-to-end theorems hold at every cap
(`Recheck.anfOf_refines_coveredAt`). -/
def cellsMaxBackWork : Nat := 1 <<< 31

/-- The cells route's configuration for `inp`: `Config.forInput` at `cellsMaxBackWork`. -/
def cellsConfig (cfg : Config) (inp : Recheck.Input) : Config :=
  { cfg.forInput inp with maxBackWork := cellsMaxBackWork }

/-- The front of the cells route: the `Nat` library joined to `inp` (`NatLib.prepare`), the
configuration for that input (`cellsConfig`), and its `Fir` (`RcReplay.produceFir` with native
arrays), refused (`NatLib.repChecked`) when the built table binds a representation primitive
without its equations. -/
def cellsFront (cfg : Config) (inp : Recheck.Input) :
    Except Err (NatLib.Prepared × Config × RcReplay.ProducedFir) := do
  let lib ← NatLib.prepare inp
  let cfg := cellsConfig cfg lib.input
  let front ← RcReplay.produceFir cfg lib.input (nativeArrays := true) (splitUserRoots? := some lib.nUser)
  NatLib.repChecked lib.input lib.entries front.src
  pure (lib, cfg, front)

/-- The cells route's diagnostic dump (`--dump-ir natcells`), print-only. For each function of the
optimized `Fir` after `Box.run` (or `Box.runWith` when `packedExports := true`): the raw registers
and result of `verifiedArrLayoutCells` with their widths and certified shapes, the word-defined
registers `Box.wordDefs` finds on `Fir` (the lowering checks its own set, `WordDefs.checkedWordDefs`,
on the consumed program), and the registers and result `cellsLayout` keeps raw; then that `Fir`. -/
def dumpCells (cfg : Config) (inp : Recheck.Input) (packedExports : Bool := false) :
    Except Err String := do
  let (_, _, front) ← cellsFront cfg inp
  let (rootParams, seedDyns) :=
    if packedExports then
      Fir.ShapeInfer.inferPackedExportParams (Own.Plain.plainLowerFir front.firRawOpt)
    else (.leaf, [])
  let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
  let boxed :=
    if packedExports then Cfg.Rc.NatCells.Box.runWith expParams rootParams seedDyns front.firRawOpt
    else Cfg.Rc.NatCells.Box.run front.firRawOpt
  let F := Own.Plain.plainLowerFir boxed
  let L :=
    if packedExports then Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDyns F
    else Cfg.Rc.ArrayNative.verifiedArrLayoutCells F
  let W := Cfg.Rc.NatCells.Box.wordDefs F L
  let C := Cfg.Rc.NatCells.cellsLayout W L
  let width : Option Src.Width → String := fun
    | some w => s!"w{w.bits}"
    | none => "tagged"
  let funs := F.funs.toList.map fun (f, fd) =>
    let S := Cfg.Rc.NatCells.regShapes L f fd
    let raw := (L.vars.getD f .leaf).toList.map fun (x, w) =>
      s!"x{x}:w{w.bits}:{Fir.ShapeInfer.render (S.getD x .any)}"
    let ws := (W.vars.getD f .leaf).toList.map fun (x, _) => s!"x{x}"
    let kept := (C.vars.getD f .leaf).toList.map fun (x, _) => s!"x{x}"
    s!"{Cfg.Rc.NatCells.funLabel F f}\n  raw [{" ".intercalate raw}] ret \
      {width (L.retWidth f)}:{Fir.ShapeInfer.render (L.cert.fn f).ret}\n  \
      words [{" ".intercalate ws}] ret {W.ret f}\n  \
      cells raw [{" ".intercalate kept}] ret {width (C.retWidth f)}"
  pure ("\n".intercalate (["== natcells =="] ++ funs ++ ["== fir after Box ==", F.render]))

/-- Produce the object of `inp` with naturals' leaf cells (no certificate, no replay). The
`Nat` library's entries are those the program proves (`cellsFront`), compiled as internal roots
after the user's; the slow edges call them (`NatLib.slowChecked`, which refuses a used primitive
with no entry). When `packedExports := true`, infers cross-export packed array/struct parameter
shapes (`Fir.ShapeInfer.inferPackedExportParams`) so multi-root drivers (`envBuild → envProbe`)
share `.packed .w32`/`.w64`/`.w8` arrays directly across export boundaries. -/
def produceObject (cfg : Config) (inp : Recheck.Input) (packedExports : Bool := false)
    (workers : Nat := 1)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err Produced := do
  let (lib, cfg, front) ← cellsFront cfg inp
  let (rootParams, seedDyns, initCert?) :=
    if packedExports then
      Fir.ShapeInfer.inferPackedExportParamsWithCert (Own.Plain.plainLowerFir front.firRawOpt)
    else (.leaf, [], none)
  let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
  let (boxed, boxedArrL?) :=
    if packedExports then
      Cfg.Rc.NatCells.Box.runWithLayout expParams rootParams seedDyns front.firRawOpt initCert?
    else (Cfg.Rc.NatCells.Box.run front.firRawOpt, none)
  let front := { front with firRawOpt := boxed, fir := Own.Plain.plainLowerFir boxed }
  do
    (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    let enriched := front.enrichedFir
    let writtenFir := Own.Plain.enrichWrittenContractsFrom front.src front.anf front.fir
    let slow ← NatLib.slowChecked front.fir lib.entries lib.nUser lib.diags
    let arrL :=
      if packedExports then
        boxedArrL?.getD (Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDyns front.fir)
      else Cfg.Rc.ArrayNative.verifiedArrLayoutCells front.fir
    let noReset : Src.NatMap Own.Plain.Live.VSet :=
      arrL.vars.map fun m => m.map fun _ => ()
    let tryCellsOwn (bodies : Src.NatMap Own.Plain.Code) (borrows : Own.Plain.BorrowSigs)
        (uniqs : Own.Plain.UniqSigs) : Except Err (Cfg.Rc.Program × Cfg.Rc.Public.Lowered) := do
      let ownP := Own.Plain.Certificate.proposalNatCells front.fir bodies borrows uniqs
      RcReplay.checkProposalFits ownP
      let admittedOwn ← (Own.Plain.Certificate.admitNatCells front.fir ownP).mapError fun message =>
        { stage := .cert, code := "own.plain", message }
      (Own.Plain.writtenHonouredE writtenFir admittedOwn.borrows admittedOwn.uniqs).mapError
        fun message => { stage := .cert, code := "assert.contract.written", message }
      let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
        throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
      unless Cfg.Rc.checkScopedProgramN true front.fir admittedOwn.bodies candidate
          admittedOwn.borrows admittedOwn.uniqs do
        throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
      if !(Rt.lowerStrs candidate.base).isEmpty then
        throw { stage := .rt, code := "rt.string",
                message := "surviving string literal on the plain-RC path" }
      let lowered ←
        (if packedExports then
          Cfg.Rc.ArrayInline.lowerPublicWithLayout expParams arrL { names := cfg.names }
            front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs {}
            (slow := slow)
        else
          Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } front.fir admittedOwn.bodies
            candidate admittedOwn.borrows admittedOwn.uniqs {} (natCells := true)
            (slow := slow)).mapError fun message =>
        { stage := .rt, code := "rc.lower", message }
      pure (candidate, lowered)
    let isFallbackRefusal (e : Err) : Bool :=
      e.code == "cert.parse" || e.code == "own.plain" ||
      e.code == "rc.cfg" || e.code == "rc.scope"
    let (candidate, lowered) ← do
      let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapCellsFull enriched noReset
      match tryCellsOwn fbipBodies fbipBorrows fbipUniqs with
      | .ok r => pure r
      | .error e =>
        let tryArr (onWrittenOnly : Bool) : Except Err (Cfg.Rc.Program × Cfg.Rc.Public.Lowered) := do
          let (arrBodies, arrBorrows, arrUniqs) :=
            Own.Plain.Live.liveMapArrCellsWithCert enriched arrL.cert
          if onWrittenOnly && !Own.Plain.writtenHonoured writtenFir arrBorrows arrUniqs then
            throw e
          match tryCellsOwn arrBodies arrBorrows arrUniqs with
          | .ok r => pure r
          | .error e' =>
            if !isFallbackRefusal e' then throw e'
            else
              let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArrCells enriched
              match tryCellsOwn bBodies bBorrows .leaf with
              | .ok r => pure r
              | .error e'' =>
                if !isFallbackRefusal e'' then throw e''
                else
                  let bodies := Own.Plain.Live.liveMap enriched true
                  tryCellsOwn bodies .leaf .leaf
        if isFallbackRefusal e then tryArr false
        else if e.code == "assert.contract.written" then tryArr true
        else throw e
    let (preLir, preMap) := Lir.Gc.compactExports lowered.runtime.program
    let (compactLir, postMap) := Lir.Gc.compactExports (Lir.Opt.runPar workers preLir)
    let gcMap := preMap.map fun m => m.bind fun mid => (postMap[mid]?).join
    let layout : Cfg.Rc.Native.Layout :=
      ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
    let env := remapXlEnv gcMap { layout.arrEnv cfg.env with allowRbp := cfg.env.allowRbp }
    let (xv0, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
    let xv := Xv.ExternLower.run cfg.isa externTable front.src front.fir gcMap addrNames xv0
    let allocated ← (Xv.Alloc.runProducer env xv).mapError fun message =>
      { stage := .alloc, code := "alloc.fallback", message }
    let provenance := cfg.provenance.getD
      (.ixir1Policy ((front.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)
    let bcfg : Backend.Config :=
      { lowered.runtime.config provenance with
        layouts := some (Xv.Stacking.produce allocated.program)
        reps := Lir.Gc.remapReps gcMap (cellsReps lowered), env }
    let (stacked, program, exports) ← (Backend.lay allocated.program bcfg).mapError Err.ofBackend
    let backend ← (Backend.finish allocated.program.main stacked program exports provenance).mapError
      Err.ofBackend
    let rows := (List.range front.src.roots.length).zip
      (front.src.roots.zip (candidate.base.exports.zip lowered.runtime.roots))
    pure { backend, src := front.src, roots := Recheck.rootsOf cfg front.src candidate.base lowered.runtime rows }

/-- Opt-in profiled `produceObject` (used only when `IXCC_PHASE_LOG=1` is set in the CLI). -/
def produceObjectProfiled (cfg : Config) (inp : Recheck.Input) (packedExports : Bool := false)
    (workers : Nat := 1)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    IO (Except Err Produced) := do
  let log := fun (name : String) (t0 : Nat) => do
    let t1 ← IO.monoMsNow
    IO.eprintln s!"[ixcc-phase] prod.{name}: {t1 - t0} ms"
    pure t1
  let t0 ← IO.monoMsNow
  let pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table
  let needed? := NatLib.neededOps? inp.program inp.hints.proposals
  let t0a ← log s!"natLib.neededOps(needed={needed?.map (·.length)},props={inp.hints.proposals.size},progSz={inp.program.size})" t0
  let cands := match needed? with
    | some [] => #[]
    | some ops =>
      let prims := pins.prims.filter fun (po, _) =>
        ops.any fun op => Src.Table.natEntryPrimOp? op == some po
      Src.AutoHints.discoverNatLib inp.env { pins with prims }
    | none => Src.AutoHints.discoverNatLib inp.env pins
  let t0b ← log s!"natLib.discover(cands={cands.size})" t0a
  let pinsR := Src.KernelFront.pinsOfTable inp.kernel.acc.table
  let seedsR := (Src.Ingress.Seeds.of inp.hints pinsR).withNatLib cands
  let recordsR ← match (Src.Ingress.reach inp.env seedsR).mapError (fun m =>
      ({ stage := .ingress, code := "decode", message := m } : Err)) with
    | .error e => return .error e
    | .ok r => pure r
  let t0b1 ← log s!"natLib.reread.reach(recs={recordsR.size})" t0b
  let rootsR := (inp.hints.roots.toList.map (·.1)).toArray
  let pR ← match (Src.Ingress.readConsts inp.env recordsR rootsR).mapError (fun m =>
      ({ stage := .ingress, code := "ingress", message := m } : Err)) with
    | .error e => return .error e
    | .ok r => pure r
  let pR := { pR with known := { pins := pinsR } }
  let pR := { pR with known := Src.Pinned.known pR }
  let t0b2 ← log s!"natLib.reread.readConsts(progSz={pR.size})" t0b1
  let rdR ← match (Src.KernelFront.Reading.build inp.kernel.acc pR).mapError (fun m =>
      ({ stage := .ingress, code := "faithful", message := m } : Err)) with
    | .error e => return .error e
    | .ok r => pure r
  let inp1 : Recheck.Input := { inp with program := pR, kernel := { inp.kernel with rd := rdR } }
  let t0c ← log s!"natLib.reread.readingBuild(progSz={inp1.program.size})" t0b2
  let (entries0, diags) := NatLib.check inp1.program cands.toList
  let entries := match needed? with
    | some ops => entries0.filter fun e => ops.contains e.op
    | none => entries0
  let t0d ← log s!"natLib.check(entries={entries.length})" t0c
  let libSet := NatLib.libraryOf inp1.program entries
  let proposals := NatLib.libraryProposals inp1.program libSet inp1.hints.proposals
  let nUser := inp1.program.roots.length
  let lib : NatLib.Prepared :=
    { input := { inp1 with program := NatLib.attach inp1.program entries
                           hints := { inp1.hints with proposals } }
      entries, nUser, diags }
  let t1 ← log s!"natLib.proposals(libSz={libSet.toList.length},kept={proposals.size})" t0d
  let cfg := cellsConfig cfg lib.input
  let front ← match ← RcReplay.produceFirProfiled cfg lib.input (nativeArrays := true) (splitUserRoots? := some lib.nUser) (addrNames := addrNames) with
    | .error e => return .error e
    | .ok f => pure f
  let t2 ← log s!"produceFir(funs={front.firRawOpt.funs.size})" t1
  match NatLib.repChecked lib.input lib.entries front.src with
  | .error e => return .error e
  | .ok () => pure ()
  let plain0 := Own.Plain.plainLowerFir front.firRawOpt
  let t2a ← log s!"box.plainLower0(funs={plain0.funs.size})" t2
  let (rootParams, seedDyns, initCert?) ←
    if packedExports then
      Fir.ShapeInfer.inferPackedExportParamsProfiledWithCert plain0
    else pure (.leaf, [], none)
  let t2b ← log s!"box.inferPacked(rps={rootParams.toList.length},dyns={seedDyns.length})" t2a
  let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
  let (boxed, boxedArrL?) :=
    if packedExports then
      Cfg.Rc.NatCells.Box.runWithLayout expParams rootParams seedDyns front.firRawOpt initCert?
    else (Cfg.Rc.NatCells.Box.run front.firRawOpt, none)
  let t2c ← log s!"box.run(funs={boxed.funs.size},reused={boxedArrL?.isSome})" t2b
  let front := { front with firRawOpt := boxed, fir := Own.Plain.plainLowerFir boxed }
  let t3 ← log s!"box(funs={front.fir.funs.size})" t2c
  match (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError (fun message =>
      ({ stage := .cert, code := "own.plain", message } : Err)) with
  | .error e => return .error e
  | .ok () => pure ()
  let enriched := front.enrichedFir
  let writtenFir := Own.Plain.enrichWrittenContractsFrom front.src front.anf front.fir
  let slow ← match NatLib.slowChecked front.fir lib.entries lib.nUser lib.diags with
    | .error e => return .error e
    | .ok s => pure s
  let arrL :=
    if packedExports then
      boxedArrL?.getD (Cfg.Rc.ArrayNative.verifiedArrLayoutCellsWith expParams rootParams seedDyns front.fir)
    else Cfg.Rc.ArrayNative.verifiedArrLayoutCells front.fir
  let t4 ← log "arrLayout" t3
  let noReset : Src.NatMap Own.Plain.Live.VSet :=
    arrL.vars.map fun m => m.map fun _ => ()
  let tryCellsOwnIO (tag : String) (bodies : Src.NatMap Own.Plain.Code)
      (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) :
      IO (Except Err (Cfg.Rc.Program × Cfg.Rc.Public.Lowered)) := do
    let ta ← IO.monoMsNow
    let ownP := Own.Plain.Certificate.proposalNatCells front.fir bodies borrows uniqs
    match RcReplay.checkProposalFits ownP with
    | .error e => return .error e
    | .ok () => pure ()
    let admittedOwn ← match (Own.Plain.Certificate.admitNatCells front.fir ownP).mapError (fun message =>
        ({ stage := .cert, code := "own.plain", message } : Err)) with
      | .error e => let _ ← log s!"own.{tag}.admit.ERR({e.code})" ta; return .error e
      | .ok r => pure r
    let tb ← log s!"own.{tag}.admit" ta
    match (Own.Plain.writtenHonouredE writtenFir admittedOwn.borrows admittedOwn.uniqs).mapError (fun message =>
        ({ stage := .cert, code := "assert.contract.written", message } : Err)) with
      | .error e => return .error e
      | .ok () => pure ()
    let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies
      | return .error { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
    let tc ← log s!"own.{tag}.cfgGen" tb
    unless Cfg.Rc.checkScopedProgramN true front.fir admittedOwn.bodies candidate
        admittedOwn.borrows admittedOwn.uniqs do
      let _ ← log s!"own.{tag}.scope.ERR" tc
      return .error { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
    let td ← log s!"own.{tag}.scope" tc
    if !(Rt.lowerStrs candidate.base).isEmpty then
      return .error { stage := .rt, code := "rt.string", message := "surviving string literal on the plain-RC path" }
    let lowered ← match
      (if packedExports then
        Cfg.Rc.ArrayInline.lowerPublicWithLayout expParams arrL { names := cfg.names }
          front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs {}
          (slow := slow)
      else
        Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } front.fir admittedOwn.bodies
          candidate admittedOwn.borrows admittedOwn.uniqs {} (natCells := true)
          (slow := slow)).mapError (fun message => ({ stage := .rt, code := "rc.lower", message } : Err)) with
      | .error e => let _ ← log s!"own.{tag}.lower.ERR({e.message})" td; return .error e
      | .ok r => pure r
    let _ ← log s!"own.{tag}.lower" td
    return .ok (candidate, lowered)
  let isFallbackRefusal (e : Err) : Bool :=
    e.code == "cert.parse" || e.code == "own.plain" ||
    e.code == "rc.cfg" || e.code == "rc.scope"
  let t4a ← IO.monoMsNow
  let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapCellsFull enriched noReset
  let _ ← log "own.t1.liveMapCellsFull" t4a
  let ownRes ← match ← tryCellsOwnIO "t1" fbipBodies fbipBorrows fbipUniqs with
    | .ok r => pure (.ok r)
    | .error e =>
      let tryArr (onWrittenOnly : Bool) : IO (Except Err (Cfg.Rc.Program × Cfg.Rc.Public.Lowered)) := do
        let t4b ← IO.monoMsNow
        let (arrBodies, arrBorrows, arrUniqs) :=
          Own.Plain.Live.liveMapArrCellsWithCert enriched arrL.cert
        let _ ← log "own.t2.liveMapArrCells" t4b
        if onWrittenOnly && !Own.Plain.writtenHonoured writtenFir arrBorrows arrUniqs then
          return .error e
        match ← tryCellsOwnIO "t2" arrBodies arrBorrows arrUniqs with
        | .ok r => return .ok r
        | .error e' =>
          if !isFallbackRefusal e' then return .error e'
          else
            let t4c ← IO.monoMsNow
            let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArrCells enriched
            let _ ← log "own.t3.liveMapWithArrCells" t4c
            match ← tryCellsOwnIO "t3" bBodies bBorrows .leaf with
            | .ok r => return .ok r
            | .error e'' =>
              if !isFallbackRefusal e'' then return .error e''
              else
                let t4d ← IO.monoMsNow
                let bodies := Own.Plain.Live.liveMap enriched true
                let _ ← log "own.t4.liveMap" t4d
                tryCellsOwnIO "t4" bodies .leaf .leaf
      if isFallbackRefusal e then tryArr false
      else if e.code == "assert.contract.written" then tryArr true
      else pure (.error e)
  let (candidate, lowered) ← match ownRes with
    | .error e => return .error e
    | .ok r => pure r
  let t5 ← log s!"own+lower(funcs={lowered.runtime.program.funcs.size})" t4
  let (preLir, preMap) := Lir.Gc.compactExports lowered.runtime.program
  let t6 ← log s!"gcPre(funcs={preLir.funcs.size})" t5
  let optLir ← Lir.Opt.runParProfiled workers preLir
  let (compactLir, postMap) := Lir.Gc.compactExports optLir
  let t7 ← log s!"lirOpt(funcs={compactLir.funcs.size},workers={workers})" t6
  let gcMap := preMap.map fun m => m.bind fun mid => (postMap[mid]?).join
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let env := remapXlEnv gcMap { layout.arrEnv cfg.env with allowRbp := cfg.env.allowRbp }
  let (xv0, _) ← match (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect with
    | .error e => return .error e
    | .ok r => pure r
  let xv := Xv.ExternLower.run cfg.isa externTable front.src front.fir gcMap addrNames xv0
  let t8 ← log "select" t7
  let allocated ← match (Xv.Alloc.runProducer env xv).mapError (fun message =>
      ({ stage := .alloc, code := "alloc.fallback", message } : Err)) with
    | .error e => return .error e
    | .ok r => pure r
  let t9 ← log "alloc" t8
  let provenance := cfg.provenance.getD
    (.ixir1Policy ((front.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)
  let bcfg : Backend.Config :=
    { lowered.runtime.config provenance with
      layouts := some (Xv.Stacking.produce allocated.program)
      reps := Lir.Gc.remapReps gcMap (cellsReps lowered), env }
  let (stacked, program, exports) ← match (Backend.lay allocated.program bcfg).mapError Err.ofBackend with
    | .error e => return .error e
    | .ok r => pure r
  let backend ← match (Backend.finish allocated.program.main stacked program exports provenance).mapError
      Err.ofBackend with
    | .error e => return .error e
    | .ok r => pure r
  let _ ← log s!"backend(obj={backend.object.size}B)" t9
  let rows := (List.range front.src.roots.length).zip
    (front.src.roots.zip (candidate.base.exports.zip lowered.runtime.roots))
  return .ok { backend, src := front.src, roots := Recheck.rootsOf cfg front.src candidate.base lowered.runtime rows }

end IxCC.Recheck.NatCells
