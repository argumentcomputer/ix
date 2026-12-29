import IxCC.Recheck.OptReplayCore
import IxCC.Cfg.Rc.NatCells
import IxCC.Recheck.NatLib
import IxCC.Cfg.Rc.NatCells.Box
import IxCC.Fir.Print
import IxCC.X86.Exe.ValidateK
import IxCC.X86.Exe.CellsCode
import IxCC.CompileClaim
import IxCC.Xv.ExternLower
import IxCC.Incremental.Driver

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

/-- Deterministic `workers`-way parallel map over an array (matching `xs.map f` via
`Xv.Stacking.parMapArrWeighted_eq`). Used to bound table build/validation parallelism to
`--workers N`. -/
private def parMapTableW {α β : Type} (workers : Nat) (xs : Array α) (f : α → β) : Array β :=
  if workers ≤ 1 || xs.size < 4 then xs.map f
  else Xv.Stacking.parMapArrWeighted workers (fun _ => 1) xs f

private theorem parMapTableW_eq {α β : Type} (workers : Nat) (xs : Array α) (f : α → β) :
    parMapTableW workers xs f = xs.map f := by
  unfold parMapTableW
  split
  · rfl
  · exact Xv.Stacking.parMapArrWeighted_eq workers (fun _ => 1) xs f

/-- Deterministic `workers`-way parallel unfolding-table builder matching
`RcReplay.buildTableProducer` (identical fold order, provably independent of `workers`). -/
private def buildTablePar (workers : Nat) (cfg : Src.Table.Config) (p : Src.Program)
    (hints : Array Src.Proposal) : Src.Table × Array Src.Diag × Src.Table.Stats := Id.run do
  let n := p.size
  let index := Src.Table.addrIndex p
  let lookup := fun (a : Ixon.Address) => index.get? a
  let mut resolve : Src.NatMap Src.Resolve := .leaf
  let mut diags : Array Src.Diag := #[]
  let mut stats : Src.Table.Stats := {}
  let hintDiag := fun (prop : Src.Proposal) (msg : String) =>
    ({ code := "hint", addr := some prop.subject, name := prop.name?, message := msg } : Src.Diag)
  for c in [0:n] do
    if let some op := Src.Pinned.primAt? p.known.pins (p.addr c) then
      match Src.Table.checkPrim p c op cfg.prims with
      | .ok () =>
        resolve := resolve.insert c (.prim op)
        stats := { stats with primAccepted := stats.primAccepted.push c }
      | .error msg =>
        if cfg.prims.contains op then
          diags := diags.push { code := "hint", addr := some (p.addr c), message := msg }
  if cfg.words then
    let wordRes := parMapTableW workers (hints.filter (·.kind == .word)) fun prop =>
      (prop, Src.Table.wordProposal cfg p index prop)
    for (prop, res) in wordRes do
      match res with
      | .ok (f, entry) =>
        if (resolve.get? f).isNone then
          resolve := resolve.insert f entry
          stats := { stats with wordAccepted := stats.wordAccepted.push f }
      | .error msg => diags := diags.push (hintDiag prop msg)
  if cfg.autoArrays || cfg.arrayHints then
    let arrRes := parMapTableW workers (hints.filter (·.kind == .array)) fun prop =>
      (prop, Src.Table.arrayProposal p index prop)
    for (prop, res) in arrRes do
      match res with
      | .ok (f, entry) =>
        if (resolve.get? f).isNone then
          resolve := resolve.insert f entry
          stats := { stats with arrayAccepted := stats.arrayAccepted.push f }
      | .error msg => diags := diags.push (hintDiag prop msg)
  if cfg.autoArrays then
    let apins := Src.Table.ArrayPins.forProgram p
    for c in [0:n] do
      if (resolve.get? c).isSome then continue
      let addrN := Src.Pinned.addrNat (p.addr c)
      if let some (op, _) := apins.arrayOps.find? (·.2 == addrN) then
        if op == .mk then continue
        match Src.Table.checkArrayPrim apins p c op with
        | .ok () =>
          resolve := resolve.insert c (.array op c)
          stats := { stats with arrayAccepted := stats.arrayAccepted.push c }
        | .error _ => pure ()
    if cfg.nativeArrays || !stats.arrayAccepted.isEmpty then
      if let some cMk := p.known.arrayMk then
        if (resolve.get? cMk).isNone then
          match Src.Table.checkArrayPrim apins p cMk .mk with
          | .ok () =>
            resolve := resolve.insert cMk (.array .mk cMk)
            stats := { stats with arrayAccepted := stats.arrayAccepted.push cMk }
          | .error _ => pure ()
  if cfg.words then
    let limbRes := parMapTableW workers (hints.filter (·.kind == .limb)) fun prop =>
      (prop, Src.Table.limbProposal cfg p index prop)
    for (prop, res) in limbRes do
      match res with
      | .ok (f, entry) =>
        if (resolve.get? f).isNone then
          resolve := resolve.insert f entry
          stats := { stats with limbAccepted := stats.limbAccepted.push f }
      | .error msg => diags := diags.push (hintDiag prop msg)
  let csimpRes := parMapTableW workers (hints.filter (·.kind == .csimp)) fun prop =>
    (prop, Src.Table.csimpProposal p index prop)
  for (prop, res) in csimpRes do
    match res with
    | .ok (f, entry) =>
      if (resolve.get? f).isNone then
        resolve := resolve.insert f entry
        stats := { stats with csimpAccepted := stats.csimpAccepted.push f }
    | .error msg => diags := diags.push (hintDiag prop msg)
  for f in [0:n] do
    if let some (.csimp g _ _) := resolve.get? f then
      let targetOk := (Src.Table.safeDefn? p g).isSome || (resolve.get? g).isSome
      unless targetOk && Src.Table.csimpAcyclic resolve n f do
        resolve := resolve.erase f
        let d : Src.Diag := { code := "hint", addr := some (p.addr f)
                              message := "csimp: target not admissible or redirect cycle" }
        diags := diags.push d
  let eqnRes := parMapTableW workers (hints.filter (·.kind == .eqn)) fun prop =>
    (prop, Src.Table.eqnProposal p index prop)
  for (prop, res) in eqnRes do
    match res with
    | .ok (f, entry) =>
      stats := { stats with eqnAccepted := stats.eqnAccepted.push f }
      if (resolve.get? f).isNone then resolve := resolve.insert f entry
    | .error msg =>
      if let some f := lookup prop.subject then
        stats := { stats with eqnRefused := stats.eqnRefused.push (f, msg) }
      diags := diags.push (hintDiag prop msg)
  for f in [0:n] do
    if let some (.eqn ..) := resolve.get? f then
      unless Src.Table.eqnAcyclic p resolve f do
        resolve := resolve.erase f
        let d : Src.Diag := { code := "hint", addr := some (p.addr f)
                              message := "eqn: cyclic unconditional unfolding" }
        diags := diags.push d
  let explicitCases := hints.filterMap fun prop =>
    if prop.kind == .case then lookup prop.subject else none
  let candidates := Src.Table.caseCandidates p
  for c in candidates ++ explicitCases do
    if (resolve.get? c).isSome then continue
    match Src.Table.checkCase p c with
    | .ok entry =>
      resolve := resolve.insert c entry
      stats := { stats with caseAccepted := stats.caseAccepted.push c }
    | .error msg =>
      if explicitCases.contains c then
        diags := diags.push { code := "hint", addr := some (p.addr c), message := msg }
  let mut lazy : Src.NatMap Nat := .leaf
  let pinnedLazy := Src.Pinned.allLazyRows.filterMap fun (name, hex, arity) =>
    (lookup (Src.Pinned.addr hex)).map (·, arity, name)
  let hintedLazy := hints.toList.filterMap fun prop =>
    if prop.kind == .lazy then
      match lookup prop.subject, prop.arity? with
      | some c, some a => some (c, a, prop.name?.getD "")
      | _, _ => none
    else none
  for (c, arity, name) in pinnedLazy ++ hintedLazy do
    if (lazy.get? c).isSome then continue
    let paired := !Src.Table.pinnedLazy p c arity && (resolve.get? c).isSome
    match Src.Table.checkLazy p c arity, paired with
    | .ok (), false =>
      lazy := lazy.insert c arity
      stats := { stats with lazyAccepted := stats.lazyAccepted.push c }
    | .ok (), true =>
      let d : Src.Diag := { code := "hint", addr := some (p.addr c), name := some name
                            message := "lazy: a sparse casesOn's row beside a resolve entry" }
      diags := diags.push d
    | .error msg, _ =>
      let d : Src.Diag := { code := "hint", addr := some (p.addr c), name := some name
                            message := msg }
      diags := diags.push d
  for c in candidates do
    if (lazy.get? c).isSome || (resolve.get? c).isSome then continue
    if let .ok arity := Src.Table.checkSparseCases p c then
      if let .ok () := Src.Table.checkLazy p c arity then
        lazy := lazy.insert c arity
        stats := { stats with sparseAccepted := stats.sparseAccepted.push c }
  let mut opaqueByValue : Src.NatSet := .leaf
  for n in p.known.pins.opaqueByValue ++ Src.Pinned.dr4OpaqueByValuePins do
    if let some c := lookup (Src.Pinned.addrOfNat n) then
      if let some (.defn _ .safe _ _ _) := p.decl? c then
        if !opaqueByValue.contains c then
          opaqueByValue := opaqueByValue.insert c
          stats := { stats with opaqueByValue := stats.opaqueByValue.push c }
  let mut inline : Src.NatSet := .leaf
  for prop in hints do
    if prop.kind != .inline then continue
    match lookup prop.subject with
    | some c =>
      match Src.Table.checkInline p c cfg.inlineCap with
      | .ok () => inline := inline.insert c
      | .error msg => diags := diags.push (hintDiag prop msg)
    | none => diags := diags.push (hintDiag prop s!"inline: subject {Src.Table.notRead}")
  let recKind := Src.NatMap.ofOptions ((List.range n).map (Src.Table.deriveRecKind p))
  let mut guess : Src.NatMap Src.GuessEntry := .leaf
  for prop in hints do
    if prop.kind != .guess then continue
    match Src.Table.guessProposal p index prop with
    | .ok (f, entry) =>
      if (guess.get? f).isNone then
        guess := guess.insert f entry
        stats := { stats with guessAccepted := stats.guessAccepted.push f }
    | .error msg =>
      if let some f := lookup prop.subject then
        stats := { stats with guessRefused := stats.guessRefused.push (f, msg) }
      diags := diags.push (hintDiag prop msg)
  return ({ resolve, recKind, lazy, inline, opaqueByValue, guess }, diags, stats)

private theorem buildTablePar_workers_eq (workers : Nat) (cfg : Src.Table.Config)
    (p : Src.Program) (hints : Array Src.Proposal) :
    buildTablePar workers cfg p hints = buildTablePar 1 cfg p hints := by
  unfold buildTablePar
  simp only [parMapTableW_eq]

/-- Deterministic `workers`-way parallel unfolding-table validator matching
`RcReplay.validateTableProducer` (provably independent of `workers`). -/
private def validateTablePar (workers : Nat) (cfg : Src.Table.Config) (p : Src.Program) :
    Except String Unit := do
  unless Src.Pinned.knownOk p do throw "known: a pinned constant is misidentified"
  let resolveRes := parMapTableW workers p.table.resolve.toList.toArray fun (c, r) =>
    (c, Src.Table.validateResolve cfg p c r)
  for (c, r) in resolveRes do
    match r with
    | .ok () => pure ()
    | .error msg => throw s!"table entry of constant {c}: {msg}"
  Src.Table.validateEach (Src.Table.validateRecKind p) p.table.recKind.toList
  Src.Table.validateEach (Src.Table.checkLazy p) p.table.lazy.toList
  Src.Table.lazyResolveOk p p.table.resolve p.table.lazy.toList
  Src.Table.pinnedLazyRequired p p.table.lazy
  Src.Table.validateEach (fun c (_ : Unit) => Src.Table.checkInline p c cfg.inlineCap) p.table.inline.toList
  Src.Table.validateEach (Src.Table.validateOpaque p) p.table.opaqueByValue.toList
  Src.Table.validateEach (Src.Table.Guess.validateGuess p) p.table.guess.toList

private theorem validateTablePar_workers_eq (workers : Nat) (cfg : Src.Table.Config)
    (p : Src.Program) :
    validateTablePar workers cfg p = validateTablePar 1 cfg p := by
  unfold validateTablePar
  simp only [parMapTableW_eq]

/-- Deterministic `workers`-way parallel `RcReplay.produceFir`: parallelizes table
proposal checks, table validation, `Own.Plain.FirOpt.runRawPar`, and
`Own.Plain.plainLowerFirPar` across `workers`. Provably independent of `workers`
(`produceFirPar_workers_eq`). -/
def produceFirPar (workers : Nat) (cfg : Config) (inp : Recheck.Input)
    (nativeArrays : Bool := false) (splitUserRoots? : Option Nat := none) :
    Except Err RcReplay.ProducedFir := do
  let P := inp.program
  let (table, tableDiags, tableStats) :=
    buildTablePar workers { cfg.table with autoArrays := true, nativeArrays } P inp.hints.proposals
  let p0 := { P with table }
  (validateTablePar workers cfg.table p0).mapError fun m =>
    { stage := .table, code := "table.entry", message := m }
  let ann ← (inp.kernel.annotateChecked p0).mapError fun m =>
    { stage := .relevance, code := "relevance-oracle", message := m }
  let (src, checked) ← match Src.Recheck.annotation p0 ann with
    | .ok r => pure r
    | .error (.install m) => throw { stage := .relevance, code := "relevance-S1", message := m }
    | .error (.relevance errs) =>
      throw { stage := .relevance, code := s!"relevance-{(errs[0]?.map (·.rule)).getD "S1"}"
              message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p0)) }
    | .error (.table m) => throw { stage := .table, code := "table.entry", message := m }
  let adm ← match Src.admit src (Recheck.sidecarName inp.hints) cfg.admit with
    | .ok adm => pure adm
    | .error diags =>
      let d := diags[0]?.getD (Src.Diag.of "admit" "rejected")
      throw { Err.ofDiag .admit d with
              message := "; ".intercalate (diags.toList.map fun d => (splitCode d.render).2) }
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let budgets := Recheck.withAssertedNoInline inp.kernel.rd src cfg.budgets
  let (trace, anf, stages) ←
    RcReplay.produceAnfAdaptive src budgets lam cfg.maxBackWork splitUserRoots?
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let firRawOpt := Own.Plain.FirOpt.runRawPar workers cfg.copyGate rawFir
  let fir := Own.Plain.plainLowerFirPar workers firRawOpt
  let hasNoRc := (inp.kernel.rd.assertsMap src).toList.any fun (_, a) => a.alloc == .noRc
  pure { src, checked, lam, anf, fir, rawFir, firRawOpt, hasNoRc, nativeArrays
         tableCert := Src.Table.TableCert.ofTable table
         relevance := ann
         mid := trace.cert
         tableDiags, tableStats, fires := trace.fires, stages
         wordHints := Src.Table.wordHints src adm.reached }

/-- **Kernel-proved worker-count invariance (`produceFirPar_workers_eq`)**:
for every `workers`, `produceFirPar workers` returns the exact same `Except Err ProducedFir`
as `produceFirPar 1` (connecting `Own.Plain.FirOpt.runRaw_par_eq` and
`Own.Plain.plainLowerFir_par_eq`). -/
theorem produceFirPar_workers_eq (workers : Nat) (cfg : Config) (inp : Recheck.Input)
    (nativeArrays : Bool := false) (splitUserRoots? : Option Nat := none) :
    produceFirPar workers cfg inp nativeArrays splitUserRoots? =
      produceFirPar 1 cfg inp nativeArrays splitUserRoots? := by
  unfold produceFirPar
  simp only [buildTablePar_workers_eq, validateTablePar_workers_eq,
    Own.Plain.FirOpt.runRaw_par_eq, Own.Plain.plainLowerFir_par_eq]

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

/-- Parallel variant of `cellsFront`: threads `workers` through table checks,
`Own.Plain.FirOpt.runRawPar`, and `Own.Plain.plainLowerFirPar`. Provably independent
of `workers` (`cellsFrontPar_workers_eq`). -/
def cellsFrontPar (workers : Nat) (cfg : Config) (inp : Recheck.Input) :
    Except Err (NatLib.Prepared × Config × RcReplay.ProducedFir) := do
  let lib ← NatLib.prepare inp
  let cfg := cellsConfig cfg lib.input
  let front ← produceFirPar workers cfg lib.input (nativeArrays := true) (splitUserRoots? := some lib.nUser)
  NatLib.repChecked lib.input lib.entries front.src
  pure (lib, cfg, front)

/-- **Kernel-proved worker-count invariance (`cellsFrontPar_workers_eq`)**. -/
theorem cellsFrontPar_workers_eq (workers : Nat) (cfg : Config) (inp : Recheck.Input) :
    cellsFrontPar workers cfg inp = cellsFrontPar 1 cfg inp := by
  unfold cellsFrontPar
  simp only [produceFirPar_workers_eq]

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

/-- Sequential middle-end ownership + RC lowering from an already-produced `ProducedFir`
(specification twin of `lowerCellsFromFrontPar`). -/
def lowerCellsFromFrontSeq (cfg : Config) (lib : NatLib.Prepared)
    (front : RcReplay.ProducedFir) (packedExports : Bool := false) :
    Except Err (RcReplay.ProducedFir × Cfg.Rc.Program × Cfg.Rc.Public.Lowered) := do
  let (rootParams, seedDyns) :=
    if packedExports then
      Fir.ShapeInfer.inferPackedExportParams (Own.Plain.plainLowerFir front.firRawOpt)
    else (.leaf, [])
  let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
  let boxed :=
    if packedExports then Cfg.Rc.NatCells.Box.runWith expParams rootParams seedDyns front.firRawOpt
    else Cfg.Rc.NatCells.Box.run front.firRawOpt
  let front := { front with firRawOpt := boxed, fir := Own.Plain.plainLowerFir boxed }
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  (Own.Plain.writtenHonouredE front.enrichedFir .leaf .leaf).mapError fun message =>
    { stage := .cert, code := "assert.contract.written", message }
  let bodies := Own.Plain.Live.liveMap front.enrichedFir true
  let ownP := Own.Plain.Certificate.proposalNatCells front.fir bodies .leaf .leaf
  RcReplay.checkProposalFits ownP
  let admittedOwn ← (Own.Plain.Certificate.admitNatCells front.fir ownP).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  unless Cfg.Rc.checkScopedProgramN true front.fir admittedOwn.bodies candidate admittedOwn.borrows
      admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the plain-RC path" }
  let slow ← NatLib.slowChecked front.fir lib.entries lib.nUser lib.diags
  let lowered ←
    (if packedExports then
      Cfg.Rc.ArrayInline.lowerPublicWith expParams rootParams seedDyns { names := cfg.names }
        front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs {}
        (slow := slow)
    else
      Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } front.fir admittedOwn.bodies
        candidate admittedOwn.borrows admittedOwn.uniqs {} (natCells := true)
        (slow := slow)).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  pure (front, candidate, lowered)

/-- Parallel middle-end ownership + RC lowering from an already-produced `ProducedFir`:
threads `workers` through `Own.Plain.plainLowerFirPar`, `Certificate.checkParamTotalPar`,
`Live.liveMapPar`, `Certificate.proposalNatCellsPar`, and `Certificate.admitNatCellsPar`.
Provably equal to `lowerCellsFromFrontSeq` (`lowerCellsFromFrontPar_eq_seq`). -/
def lowerCellsFromFrontPar (workers : Nat) (cfg : Config) (lib : NatLib.Prepared)
    (front : RcReplay.ProducedFir) (packedExports : Bool := false) :
    Except Err (RcReplay.ProducedFir × Cfg.Rc.Program × Cfg.Rc.Public.Lowered) := do
  let (rootParams, seedDyns) :=
    if packedExports then
      Fir.ShapeInfer.inferPackedExportParams (Own.Plain.plainLowerFirPar workers front.firRawOpt)
    else (.leaf, [])
  let expParams := Cfg.Rc.Raw.exportParamsOfMap rootParams
  let boxed :=
    if packedExports then Cfg.Rc.NatCells.Box.runWith expParams rootParams seedDyns front.firRawOpt
    else Cfg.Rc.NatCells.Box.run front.firRawOpt
  let front := { front with firRawOpt := boxed, fir := Own.Plain.plainLowerFirPar workers boxed }
  (Own.Plain.Certificate.checkParamTotalPar workers Anf.maxParamTotal front.fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  (Own.Plain.writtenHonouredE front.enrichedFir .leaf .leaf).mapError fun message =>
    { stage := .cert, code := "assert.contract.written", message }
  let bodies := Own.Plain.Live.liveMapPar workers front.enrichedFir true
  let ownP := Own.Plain.Certificate.proposalNatCellsPar workers front.fir bodies .leaf .leaf
  RcReplay.checkProposalFits ownP
  let admittedOwn ← (Own.Plain.Certificate.admitNatCellsPar workers front.fir ownP).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let some candidate := Cfg.Rc.generate front.fir admittedOwn.bodies |
    throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
  unless Cfg.Rc.checkScopedProgramN true front.fir admittedOwn.bodies candidate admittedOwn.borrows
      admittedOwn.uniqs do
    throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
  if !(Rt.lowerStrs candidate.base).isEmpty then
    throw { stage := .rt, code := "rt.string",
            message := "surviving string literal on the plain-RC path" }
  let slow ← NatLib.slowChecked front.fir lib.entries lib.nUser lib.diags
  let lowered ←
    (if packedExports then
      Cfg.Rc.ArrayInline.lowerPublicWith expParams rootParams seedDyns { names := cfg.names }
        front.fir admittedOwn.bodies candidate admittedOwn.borrows admittedOwn.uniqs {}
        (slow := slow)
    else
      Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } front.fir admittedOwn.bodies
        candidate admittedOwn.borrows admittedOwn.uniqs {} (natCells := true)
        (slow := slow)).mapError fun message =>
    { stage := .rt, code := "rc.lower", message }
  pure (front, candidate, lowered)

/-- **Kernel-proved equality (`lowerCellsFromFrontPar_eq_seq`)**: for every `workers`,
parallel `Own.Plain` ownership + RC lowering returns the exact same result as
sequential `lowerCellsFromFrontSeq`. -/
theorem lowerCellsFromFrontPar_eq_seq (workers : Nat) (cfg : Config) (lib : NatLib.Prepared)
    (front : RcReplay.ProducedFir) (packedExports : Bool := false) :
    lowerCellsFromFrontPar workers cfg lib front packedExports =
      lowerCellsFromFrontSeq cfg lib front packedExports := by
  have hPlain : Own.Plain.plainLowerFirPar workers = Own.Plain.plainLowerFir :=
    funext (Own.Plain.plainLowerFir_par_eq workers)
  unfold lowerCellsFromFrontPar lowerCellsFromFrontSeq
  rw [hPlain]
  simp only [Own.Plain.Certificate.checkParamTotal_par_eq, Own.Plain.Live.liveMap_par_eq,
    Own.Plain.Certificate.proposalNatCells_par_eq, Own.Plain.Certificate.capturedBudget_par_eq,
    Own.Plain.Certificate.admitNatCells_par_eq]

/-- Sequential LIR optimization + back-end emission from a lowered cells program
(specification twin of `finishLoweredPar`). -/
def finishLoweredSeq (cfg : Config) (front : RcReplay.ProducedFir)
    (candidate : Cfg.Rc.Program) (lowered : Cfg.Rc.Public.Lowered)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err Produced := do
  let (preLir, preMap) := Lir.Gc.compactExports lowered.runtime.program
  let (compactLir, postMap) := Lir.Gc.compactExports (Lir.Opt.run preLir)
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

/-- Parallel LIR optimization + back-end emission from a lowered cells program:
threads `workers` through `Lir.Opt.runPar`, `Xv.Select.selectForPar`,
`Xv.Alloc.runProducerPar`, `Xv.Stacking.producePar`, `Backend.layPar`, and
`Backend.finishPar`. Provably bit-exact with `finishLoweredSeq` (`finishLoweredPar_eq_seq`). -/
def finishLoweredPar (workers : Nat) (cfg : Config) (front : RcReplay.ProducedFir)
    (candidate : Cfg.Rc.Program) (lowered : Cfg.Rc.Public.Lowered)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err Produced := do
  let (preLir, preMap) := Lir.Gc.compactExports lowered.runtime.program
  let (compactLir, postMap) := Lir.Gc.compactExports (Lir.Opt.runPar workers preLir)
  let gcMap := preMap.map fun m => m.bind fun mid => (postMap[mid]?).join
  let layout : Cfg.Rc.Native.Layout :=
    ⟨candidate.base.size, candidate.base.ctors.filter (fun c => c.arity > 0)⟩
  let env := remapXlEnv gcMap { layout.arrEnv cfg.env with allowRbp := cfg.env.allowRbp }
  let xv0 ← (Xv.Select.selectForPar workers cfg.isa compactLir).mapError Err.ofSelect
  let xv := Xv.ExternLower.run cfg.isa externTable front.src front.fir gcMap addrNames xv0
  let allocated ← (Xv.Alloc.runProducerPar workers env xv).mapError fun message =>
    { stage := .alloc, code := "alloc.fallback", message }
  let provenance := cfg.provenance.getD
    (.ixir1Policy ((front.src.roots.head?.map (·.1)).getD default) 3 Recheck.optPassPolicy)
  let bcfg : Backend.Config :=
    { lowered.runtime.config provenance with
      layouts := some (Xv.Stacking.producePar workers allocated.program)
      reps := Lir.Gc.remapReps gcMap (cellsReps lowered), env }
  let (stacked, program, exports) ← (Backend.layPar workers allocated.program bcfg).mapError Err.ofBackend
  let backend ← (Backend.finishPar workers allocated.program.main stacked program exports provenance).mapError
    Err.ofBackend
  let rows := (List.range front.src.roots.length).zip
    (front.src.roots.zip (candidate.base.exports.zip lowered.runtime.roots))
  pure { backend, src := front.src, roots := Recheck.rootsOf cfg front.src candidate.base lowered.runtime rows }

/-- **Kernel-proved bit-exact equality (`finishLoweredPar_eq_seq`)**: for every
`workers`, parallel `Lir.Opt` + parallel back-end (`Select` + `Alloc` + `Stacking` +
`lay` + `finish`) returns the exact same `Except Err Produced` (including bit-identical
ELF `.o` bytes) as sequential `finishLoweredSeq`. -/
theorem finishLoweredPar_eq_seq (workers : Nat) (cfg : Config) (front : RcReplay.ProducedFir)
    (candidate : Cfg.Rc.Program) (lowered : Cfg.Rc.Public.Lowered)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    finishLoweredPar workers cfg front candidate lowered externTable addrNames =
      finishLoweredSeq cfg front candidate lowered externTable addrNames := by
  unfold finishLoweredPar finishLoweredSeq
  simp only [Lir.Opt.runPar_eq_run, Xv.Select.selectForPar_eq_selectFor,
    ← Xv.Select.runFor_fst_eq_selectFor, Xv.Alloc.runProducerPar_eq_runProducer,
    Xv.Stacking.producePar_eq_produce, Backend.layPar_eq_lay, Backend.finishPar_eq_finish]
  dsimp only [bind, Except.bind, pure, Except.pure, Except.mapError, Except.map, Functor.map]
  cases Xv.Select.runFor cfg.isa
      (Lir.Gc.compactExports (Lir.Opt.run (Lir.Gc.compactExports lowered.runtime.program).1)).1 with
  | error e => rfl
  | ok res => rfl

/-- Produce the object of `inp` with naturals' leaf cells (no certificate, no replay). The
`Nat` library's entries are those the program proves (`cellsFrontPar`), compiled as internal roots
after the user's; the slow edges call them (`NatLib.slowChecked`, which refuses a used primitive
with no entry). Threads `workers` end-to-end through `Own.Plain` (`FirOpt.runRawPar`,
`plainLowerFirPar`, `checkParamTotalPar`, `Live.liveMapPar`, `proposalNatCellsPar`,
`admitNatCellsPar`), `Lir.Opt.runPar`, `Xv.Select.selectForPar`, `Xv.Alloc.runProducerPar`,
`Xv.Stacking.producePar`, `Backend.layPar`, and `Backend.finishPar`. When `packedExports := true`,
infers cross-export packed array/struct parameter shapes (`Fir.ShapeInfer.inferPackedExportParams`)
so multi-root drivers (`envBuild → envProbe`) share `.packed .w32`/`.w64`/`.w8` arrays directly
across export boundaries. -/
def produceObject (cfg : Config) (inp : Recheck.Input) (packedExports : Bool := false)
    (workers : Nat := 1)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err Produced := do
  let (lib, cfg, front) ← cellsFrontPar workers cfg inp
  let (front, candidate, lowered) ← lowerCellsFromFrontPar workers cfg lib front packedExports
  finishLoweredPar workers cfg front candidate lowered externTable addrNames

/-- **Kernel-proved end-to-end determinism (`produceObject_workers_eq`)**:
for every worker count `workers`, `produceObject` produces the exact same
`Except Err Produced` (including bit-for-bit identical ELF `.o` bytes) as
single-threaded (`workers = 1`) execution across all three parallel pillars. -/
theorem produceObject_workers_eq (cfg : Config) (inp : Recheck.Input)
    (packedExports : Bool := false) (workers : Nat)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    produceObject cfg inp packedExports workers externTable addrNames =
      produceObject cfg inp packedExports 1 externTable addrNames := by
  unfold produceObject
  rw [cellsFrontPar_workers_eq workers]
  simp only [lowerCellsFromFrontPar_eq_seq, finishLoweredPar_eq_seq]

/-- Incremental producer-cached variant of `produceObject`: runs the exact same parallel front end
(`cellsFrontPar`), `Box`, parallel plain-RC ownership (`lowerCellsFromFrontPar`), and lowering as
`produceObject`, then accelerates per-function `Lir.Opt` and back-end (`Select` + `Alloc` +
`Stacking` + `Backend.layPar` + `Backend.finishPar`) via the content-addressed `B2M16` disk cache
(`IxCC.Incremental.Driver.finishLoweredCached`). Produces 100% bit-for-bit identical `.o` bytes
to `produceObject` across cold, warm, and incrementally edited builds for every `workers`.

**Producer-only:** never invoked on any verification or certificate-replay path. -/
def produceObjectCached (cfg : Config) (inp : Recheck.Input)
    (cache? : Option Incremental.Store.CacheConfig)
    (packedExports : Bool := false)
    (workers : Nat := 1)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    ExceptT Err IO (Produced × Incremental.Store.CacheStats) := do
  let tFront0 ← IO.monoMsNow
  let (cfg', front, candidate, lowered) ← ExceptT.mk (IO.lazyPure fun _ => do
    let (lib, cfg', front) ← cellsFrontPar workers cfg inp
    let (front, candidate, lowered) ← lowerCellsFromFrontPar workers cfg' lib front packedExports
    pure (cfg', front, candidate, lowered))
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
      externsEnabled := !externTable.isEmpty }
  let (backend, stats) ← ExceptT.mk <|
    Incremental.Driver.finishLoweredCached cache? flags workers cfg'.isa rawEnv lowered
      (cellsReps lowered) provenance externTable front.src front.fir addrNames frontMs
  let rows := (List.range front.src.roots.length).zip
    (front.src.roots.zip (candidate.base.exports.zip lowered.runtime.roots))
  let prod : Produced :=
    { backend, src := front.src, roots := Recheck.rootsOf cfg' front.src candidate.base lowered.runtime rows }
  pure (prod, stats)

end IxCC.Recheck.NatCells
