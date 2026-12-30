import IxCC.Recheck.NatCells
import IxCC.Incremental.Driver

/-!
# Producer-Only Cached `NatCells` Compilation (`IxCC.Incremental.NatCellsCached`)

Strictly producer-only wrapper around `IxCC.Recheck.NatCells` + `IxCC.Incremental.Driver`.
Separated from `IxCC.Recheck.NatCells` so `Recheck.NatCells`, `Recheck.Rc.*`,
`Exe.Cert.*`, `Compile.CellsDirect`, and `verify-exe` have **zero transitive import** of
`IxCC.Incremental.*` (or any disk-cache `IO.FS` / `IO.asTask` modules).
-/

set_option autoImplicit false

namespace IxCC.Incremental.NatCellsCached

open IxCC.Recheck
open IxCC.Recheck.NatCells

/-- Incremental producer-cached variant of `Recheck.NatCells.produceObject`: runs the exact same
parallel front end (`cellsFrontPar`), `Box`, parallel plain-RC ownership (`lowerCellsFromFrontPar`),
and lowering as `produceObject`, then accelerates per-function `Lir.Opt` and back-end
(`Select` + `Alloc` + `Stacking` + `Backend.layPar` + `Backend.finishPar`) via the authenticated
content-addressed `B2M16` disk cache (`IxCC.Incremental.Driver.finishLoweredCached`). Produces
100% bit-for-bit identical `.o` bytes to `produceObject` across cold, warm, and incrementally
edited builds for every `workers`.

**Producer-only:** never imported or invoked on any verification or certificate-replay path. -/
def produceObjectCached (cfg : Config) (inp : Recheck.Input)
    (cache? : Option Incremental.Store.CacheConfig)
    (packedExports : Bool := false)
    (workers : Nat := 1)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {})
    (traceStages : Bool := false) :
    ExceptT Err IO (Recheck.NatCells.Produced × Incremental.Store.CacheStats) := do
  let logStage (lbl : String) (ms : Nat) (extra : String := "") : ExceptT Err IO Unit := do
    if traceStages then
      let sfx := if extra.isEmpty then "" else s!" ({extra})"
      IO.eprintln s!"[stage] {lbl}: {ms} ms{sfx}"
      (← IO.getStderr).flush
  let tFront0 ← IO.monoMsNow
  let mut prof : Array (String × Nat) := #[]
  let tLib0 ← IO.monoMsNow
  let lib ← if traceStages then do
      let pins := Src.KernelFront.pinsOfTable inp.kernel.acc.table
      let tNeed0 ← IO.monoMsNow
      let needed? ← ExceptT.mk (IO.lazyPure fun _ => .ok (NatLib.neededOps? inp.program inp.hints.proposals))
      logStage "natLib.needed" ((← IO.monoMsNow) - tNeed0)
      let tDisc0 ← IO.monoMsNow
      let cands ← ExceptT.mk (IO.lazyPure fun _ => .ok <| match needed? with
        | some [] => #[]
        | some ops =>
          let prims := pins.prims.filter fun (po, _) =>
            ops.any fun op => Src.Table.natEntryPrimOp? op == some po
          Src.AutoHints.discoverNatLib inp.env { pins with prims }
        | none => Src.AutoHints.discoverNatLib inp.env pins)
      logStage "natLib.discover" ((← IO.monoMsNow) - tDisc0) s!"cands={cands.size}"
      let tRe0 ← IO.monoMsNow
      let inp1 ← ExceptT.mk (IO.lazyPure fun _ => NatLib.reread inp cands)
      logStage "natLib.reread" ((← IO.monoMsNow) - tRe0) s!"consts={inp1.program.size}"
      let tChk0 ← IO.monoMsNow
      let (entries0, diags) ← ExceptT.mk (IO.lazyPure fun _ => .ok (NatLib.check inp1.program cands.toList))
      let entries := match needed? with
        | some ops => entries0.filter fun e => ops.contains e.op
        | none => entries0
      logStage "natLib.check" ((← IO.monoMsNow) - tChk0) s!"entries={entries.length}"
      let tLo0 ← IO.monoMsNow
      let libSet ← ExceptT.mk (IO.lazyPure fun _ => .ok (NatLib.libraryOf inp1.program entries))
      logStage "natLib.libOf" ((← IO.monoMsNow) - tLo0)
      let tLp0 ← IO.monoMsNow
      let proposals ← ExceptT.mk (IO.lazyPure fun _ =>
        .ok (NatLib.libraryProposals inp1.program libSet inp1.hints.proposals))
      logStage "natLib.libProps" ((← IO.monoMsNow) - tLp0) s!"props={proposals.size}"
      let nUser := inp1.program.roots.length
      pure ({ input := { inp1 with program := NatLib.attach inp1.program entries
                                   hints := { inp1.hints with proposals } }
              entries, nUser, diags } : NatLib.Prepared)
    else
      ExceptT.mk (IO.lazyPure fun _ => NatLib.prepare inp)
  let cfg' := cellsConfig cfg lib.input
  let dtLib := (← IO.monoMsNow) - tLib0
  logStage "natLib" dtLib
  prof := prof.push ("natLib", dtLib)
  let tTab0 ← IO.monoMsNow
  let (p0, table, tableDiags, tableStats) ← ExceptT.mk (IO.lazyPure fun _ => do
    let P := lib.input.program
    let (table, tableDiags, tableStats) :=
      buildTablePar workers { cfg'.table with autoArrays := true, nativeArrays := true } P lib.input.hints.proposals
    let p0 := { P with table }
    (validateTablePar workers cfg'.table p0).mapError fun m =>
      { stage := .table, code := "table.entry", message := m }
    pure (p0, table, tableDiags, tableStats))
  let dtTab := (← IO.monoMsNow) - tTab0
  logStage "table" dtTab s!"consts={p0.size}"
  prof := prof.push ("table", dtTab)
  let tAnn0 ← IO.monoMsNow
  let ann ← ExceptT.mk (IO.lazyPure fun _ =>
    (lib.input.kernel.annotateChecked p0).mapError fun m =>
      { stage := .relevance, code := "relevance-oracle", message := m })
  let dtAnn := (← IO.monoMsNow) - tAnn0
  logStage "rel.ann" dtAnn
  prof := prof.push ("rel.ann", dtAnn)
  let tRelChk0 ← IO.monoMsNow
  let (src, checked) ← ExceptT.mk (IO.lazyPure fun _ =>
    match Src.Recheck.annotation p0 ann with
    | .ok r => pure r
    | .error (.install m) => throw { stage := .relevance, code := "relevance-S1", message := m }
    | .error (.relevance errs) =>
      throw { stage := .relevance, code := s!"relevance-{(errs[0]?.map (·.rule)).getD "S1"}"
              message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p0)) }
    | .error (.table m) => throw { stage := .table, code := "table.entry", message := m })
  let dtRelChk := (← IO.monoMsNow) - tRelChk0
  logStage "rel.check" dtRelChk
  prof := prof.push ("rel.check", dtRelChk)
  let tAdm0 ← IO.monoMsNow
  let (adm, lam) ← ExceptT.mk (IO.lazyPure fun _ => do
    let adm ← match Src.admit src (Recheck.sidecarName lib.input.hints) cfg'.admit with
      | .ok adm => pure adm
      | .error diags =>
        let d := diags[0]?.getD (Src.Diag.of "admit" "rejected")
        throw { Err.ofDiag .admit d with
                message := "; ".intercalate (diags.toList.map fun d => (Recheck.splitCode d.render).2) }
    let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
    pure (adm, lam))
  let dtAdm := (← IO.monoMsNow) - tAdm0
  logStage "admit+erase" dtAdm s!"lamSize={lam.size}"
  prof := prof.push ("admit+erase", dtAdm)
  let tAnf0 ← IO.monoMsNow
  let (trace, anf, stages) ← ExceptT.mk (IO.lazyPure fun _ => do
    let budgets := Recheck.withAssertedNoInline lib.input.kernel.rd src cfg'.budgets
    RcReplay.produceAnfAdaptive src budgets lam cfg'.maxBackWork (some lib.nUser))
  let dtAnf := (← IO.monoMsNow) - tAnf0
  logStage "anf" dtAnf s!"anfSize={anf.size}"
  prof := prof.push ("anf", dtAnf)
  let tFir0 ← IO.monoMsNow
  let rawFir ← ExceptT.mk (IO.lazyPure fun _ => (Fir.lowerArr anf).mapError Err.ofFir)
  let dtFirLow := (← IO.monoMsNow) - tFir0
  logStage "fir.lower" dtFirLow s!"funs={rawFir.size}"
  prof := prof.push ("fir.lower", dtFirLow)
  let tFirOpt0 ← IO.monoMsNow
  let front0 ← ExceptT.mk (IO.lazyPure fun _ => do
    let firRawOpt := Own.Plain.FirOpt.runRawPar workers cfg'.copyGate rawFir
    let fir := Own.Plain.plainLowerFirPar workers firRawOpt
    let hasNoRc := (lib.input.kernel.rd.assertsMap src).toList.any fun (_, a) => a.alloc == .noRc
    let front : RcReplay.ProducedFir :=
      { src, checked, lam, anf, fir, rawFir, firRawOpt, hasNoRc, nativeArrays := true
        tableCert := Src.Table.TableCert.ofTable table
        relevance := ann
        mid := trace.cert
        tableDiags, tableStats, fires := trace.fires, stages
        wordHints := Src.Table.wordHints src adm.reached }
    NatLib.repChecked lib.input lib.entries front.src
    pure front)
  let dtFirOpt := (← IO.monoMsNow) - tFirOpt0
  logStage "firOpt" dtFirOpt s!"funs={front0.fir.size}"
  prof := prof.push ("firOpt", dtFirOpt)
  let tBox0 ← IO.monoMsNow
  let (front, expParams, rootParams, seedDyns, preArrL?) ← ExceptT.mk (IO.lazyPure fun _ => do
    let (rootParams, seedDyns) :=
      if packedExports then
        Fir.ShapeInfer.inferPackedExportParams (Own.Plain.plainLowerFirPar workers front0.firRawOpt)
      else (.leaf, [])
    let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
    let (boxed, cachedFL?) :=
      if packedExports then (Cfg.Rc.NatCells.Box.runWith expParams rootParams seedDyns front0.firRawOpt, none)
      else Cfg.Rc.NatCells.Box.runWithLayout front0.firRawOpt
    let (fir', preArrL?) := match cachedFL? with
      | some (fCached, lCached, okCached) => (fCached, some (lCached, okCached))
      | none => (Own.Plain.plainLowerFirPar workers boxed, none)
    let front := { front0 with firRawOpt := boxed, fir := fir' }
    pure (front, expParams, rootParams, seedDyns, preArrL?))
  let dtBox := (← IO.monoMsNow) - tBox0
  logStage "box" dtBox
  prof := prof.push ("box", dtBox)
  let tOwn0 ← IO.monoMsNow
  let bodies ← ExceptT.mk (IO.lazyPure fun _ => do
    (Own.Plain.Certificate.checkParamTotalPar workers Anf.maxParamTotal front.fir).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    (Own.Plain.writtenHonouredE front.enrichedFir .leaf .leaf).mapError fun message =>
      { stage := .cert, code := "assert.contract.written", message }
    pure (Own.Plain.Live.liveMapPar workers front.enrichedFir true))
  let dtOwnLive := (← IO.monoMsNow) - tOwn0
  logStage "own.live" dtOwnLive
  prof := prof.push ("own.live", dtOwnLive)
  let tOwnAdm0 ← IO.monoMsNow
  let admittedOwn ← ExceptT.mk (IO.lazyPure fun _ => do
    let ownP := Own.Plain.Certificate.proposalNatCellsPar workers front.fir bodies .leaf .leaf
    RcReplay.checkProposalFits ownP
    (Own.Plain.Certificate.admitNatCellsPar workers front.fir ownP).mapError fun message =>
      { stage := .cert, code := "own.plain", message })
  let dtOwnAdm := (← IO.monoMsNow) - tOwnAdm0
  logStage "own.admit" dtOwnAdm
  prof := prof.push ("own.admit", dtOwnAdm)
  let tRcGen0 ← IO.monoMsNow
  let candidate ← ExceptT.mk (IO.lazyPure fun _ => do
    let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
      throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
    unless Cfg.Rc.checkScopedProgramN true front.fir admittedOwn.bodies candidate admittedOwn.borrows
        admittedOwn.uniqs do
      throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
    if !(Rt.lowerStrs candidate.base).isEmpty then
      throw { stage := .rt, code := "rt.string",
              message := "surviving string literal on the plain-RC path" }
    pure candidate)
  let dtRcGen := (← IO.monoMsNow) - tRcGen0
  logStage "rc.gen+scope" dtRcGen
  prof := prof.push ("rc.gen+scope", dtRcGen)
  let tRcLow0 ← IO.monoMsNow
  let lowered ← ExceptT.mk (IO.lazyPure fun _ => do
    let slow ← NatLib.slowChecked front.fir lib.entries lib.nUser lib.diags
    (if packedExports then
      Cfg.Rc.ArrayInline.lowerPublicWith expParams rootParams seedDyns { names := cfg'.names }
        front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs {}
        (slow := slow)
    else match preArrL? with
      | some preL =>
        Cfg.Rc.ArrayInline.lowerPublicPreArrL { names := cfg'.names } front.fir admittedOwn.bodies
          candidate preL admittedOwn.borrows admittedOwn.uniqs {} (slow := slow)
      | none =>
        Cfg.Rc.ArrayInline.lowerPublic { names := cfg'.names } front.fir admittedOwn.bodies
          candidate admittedOwn.borrows admittedOwn.uniqs {} (natCells := true)
          (slow := slow)).mapError fun message =>
      { stage := .rt, code := "rc.lower", message })
  let dtRcLow := (← IO.monoMsNow) - tRcLow0
  logStage "rc.lower" dtRcLow s!"lirFuncs={lowered.runtime.program.funcs.size}"
  prof := prof.push ("rc.lower", dtRcLow)
  let frontMs := (← IO.monoMsNow) - tFront0
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let rawEnv : Xv.Xl.Env := { layout.arrEnv cfg'.env with allowRbp := cfg'.env.allowRbp }
  let provenance := cfg'.provenance.getD
    (.ixir1Policy ((front.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)
  let flags : Incremental.Key.CompileFlags :=
    { isa := cfg'.isa
      opt := true
      allowRbp := cfg'.env.allowRbp
      packedExports
      natCells := true
      relaxShort := true
      alignLoops := true
      externsEnabled := !externTable.isEmpty
      copyGateHash := Incremental.Key.copyGateHash cfg'.copyGate
      denyHash := Incremental.Key.defaultDenyHash
      passParams := {} }
  let (backend, stats) ← ExceptT.mk <|
    Incremental.Driver.finishLoweredCached cache? flags workers cfg'.isa rawEnv lowered
      (cellsReps lowered) provenance externTable front.src front.fir addrNames frontMs
      (frontBreakdown := prof) (traceStages := traceStages)
  let rows := (List.range front.src.roots.length).zip
    (front.src.roots.zip (candidate.base.exports.zip lowered.runtime.roots))
  let prod : Recheck.NatCells.Produced :=
    { backend, src := front.src, roots := Recheck.rootsOf cfg' front.src candidate.base lowered.runtime rows }
  pure (prod, stats)

end IxCC.Incremental.NatCellsCached
