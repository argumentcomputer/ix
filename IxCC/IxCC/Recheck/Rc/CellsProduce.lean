import IxCC.Recheck.Rc.CellsReplay
import IxCC.Recheck.Rc.Produce

/-! # Certified Counted-Cells Producer (`IxCC.Recheck.Rc.CellsProduce`)

Untrusted certificate producers (`produceCells`, `produceOptCells`, `produceCellsPrepared`,
`produceOptCellsPrepared`) and certified executable builder (`buildCellsExe`) for the counted-cells
(`natCells := true`) route:

* Synthesizes `CellsCert` (unoptimized) and `CellsOptCert` (with traced `Lir.Opt.runTraced`
  optimization and `Lir.Gc.compactExports` compaction).
* Re-verifies every produced certificate through `runCells` / `runOptCells` before returning
  `(cert, art)`, guaranteeing that the returned artifact matches the certified replay checker.
* `buildCellsExe` builds the `X86.Exe.Cells.Certified` executable for the first root via
  `X86.Exe.Cells.writeChecked`. -/

set_option autoImplicit false

namespace IxCC.Recheck.RcReplay

/-! ## Structural all-relevant annotation helper -/

/-- Canonical all-relevant `Src.Relevance.Ann` synthesized structurally from `p` using
`classifyTelescope`: classifies every constant's parameters and result and every constructor's
fields from its declaration type, and emits `Term.tagOrder` for every definition value, table
equation body, and recursor rule. -/
def defaultCellsAnn (p : Src.Program) : Src.Relevance.Ann :=
  let consts := p.consts.toList.foldl (fun acc (c, e) =>
    let ty := e.decl.type
    let (ps, res) := Src.Relevance.Check.Canonical.classifyTelescope p [] (ty.piCount + 1) ty
    let paramRels := ps.map fun (b, exp?) =>
      if b.isErased then .proof .always else exp?.getD .rel
    acc.insert c { result := res.getD .rel, params := paramRels }) .leaf
  let ctors := p.consts.toList.foldl (fun acc (c, e) =>
    match e.decl with
    | .ctor _ _ _ _ np nf ty =>
      let (ps, _) := Src.Relevance.Check.Canonical.classifyTelescope p [] (ty.piCount + 1) ty
      let fields := (ps.drop np).map fun (b, exp?) =>
        Src.Relevance.FieldClass.ofRel (if b.isErased then .proof .always else exp?.getD .rel)
      let fields := if fields.length == nf then fields else List.replicate nf .keep
      acc.insert c { fields }
    | _ => acc) .leaf
  let defNodes := p.consts.toList.filterMap fun (c, e) =>
    if p.byStatement.contains c then none
    else
      match e.decl with
      | .defn _ _ _ _ v => some (.value c, v.tagOrder)
      | _ => none
  let eqnNodes := p.table.resolve.toList.filterMap fun (c, ent) =>
    match ent with
    | .eqn _ body => some (.eqn c, body.tagOrder)
    | _ => none
  let ruleNodes := p.consts.toList.flatMap fun (c, e) =>
    match e.decl with
    | .recr _ _ _ _ _ _ _ _ rules _ =>
      rules.zipIdx.map fun (r, j) => (.rule c j, r.rhs.tagOrder)
    | _ => []
  { consts, ctors, nodes := defNodes ++ eqnNodes ++ ruleNodes }

/-! ## Certified executable builder -/

/-- Build and validate the counted-cells ELF executable for the first root of `art`, returning the
exact `X86.Exe.Input` paired with its `X86.Exe.Cells.Certified` witness. -/
def buildCellsExe (art : CellsArtifact) (layout : X86.Exe.Layout) :
    Except Err (Σ i : X86.Exe.Input, X86.Exe.Cells.Certified i) := do
  let i ← art.exeInput layout
  match X86.Exe.Cells.writeChecked i with
  | .ok c => pure ⟨i, c⟩
  | .error e => throw { stage := .exe, code := "exe.write", message := e.render }

/-- Build and validate the counted-cells ELF executable for the first root of `art`, returning its
ELF bytes. -/
def buildCellsExeBytes (art : CellsArtifact) (layout : X86.Exe.Layout) : Except Err ByteArray := do
  let ⟨_, c⟩ ← buildCellsExe art layout
  pure c.checked.bytes

/-! ## Front-end production from a raw `Src.Program` -/

def produceCellsFirFromProgram (cfg : Config) (P : Src.Program)
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none)
    (splitUserRoots? : Option Nat := none) : Except Err ProducedFir := do
  let (tableCert, table) ← match tableCert? with
    | some tc =>
      let t ← (Src.Table.ofCert cfg.table P tc).mapError fun m =>
        { stage := .table, code := "table.entry", message := m }
      pure (tc, t)
    | none =>
      let (t, _, _) := Src.Table.build { cfg.table with autoArrays := true, nativeArrays := true }
        P #[]
      let tc := Src.Table.TableCert.ofTable t
      let t' ← (Src.Table.ofCert cfg.table P tc).mapError fun m =>
        { stage := .table, code := "table.entry", message := m }
      pure (tc, t')
  let p0 := { P with table }
  let ann := ann?.getD (defaultCellsAnn p0)
  Recheck.checkRelevanceKeys P ann
  let (src, checked) ← match Src.Recheck.annotation p0 ann with
    | .ok r => pure r
    | .error (.install m) => throw { stage := .relevance, code := "relevance-S1", message := m }
    | .error (.relevance errs) =>
      throw { stage := .relevance, code := s!"relevance-{(errs[0]?.map (·.rule)).getD "S1"}"
              message := "; ".intercalate (errs.toList.take 8 |>.map (·.render p0)) }
    | .error (.table m) => throw { stage := .table, code := "table.entry", message := m }
  let (lam, _) ← (Lam.erase src checked).mapError Err.ofErase
  let (trace, anf, stages) ← produceAnfAdaptive src cfg.budgets lam Recheck.NatCells.cellsMaxBackWork
    splitUserRoots?
  let rawFir ← (Fir.lowerArr anf).mapError Err.ofFir
  let firRawOpt := Own.Plain.FirOpt.runRaw cfg.copyGate rawFir
  let fir := Own.Plain.plainLowerFir firRawOpt
  pure
    { src, checked, lam, anf, fir, rawFir, firRawOpt,
      hasNoRc := false, nativeArrays := true,
      tableCert, relevance := ann, mid := trace.cert,
      tableDiags := #[], tableStats := {}, fires := trace.fires, stages }

/-! ## Shared counted-cells ownership & lowering production -/

structure ProducedCellsLowered where
  fir : Fir.Program
  ownP : Own.Plain.Certificate.Proposal
  admittedOwn : Own.Plain.Program
  cfg : Cfg.Rc.Program
  slow : Rt.NatCells.NatSlow
  lowered : Cfg.Rc.Public.Lowered

def produceCellsLowered (cfg : Config) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String)) (ll : Rt.Rc.Array.ListLayout) :
    Except Err ProducedCellsLowered := do
  let boxed := Cfg.Rc.NatCells.Box.run front.firRawOpt
  let fir := Own.Plain.plainLowerFir boxed
  (Own.Plain.Certificate.checkParamTotal Anf.maxParamTotal fir).mapError fun message =>
    { stage := .cert, code := "own.plain", message }
  let enriched := Own.Plain.enrichFirContracts front.src boxed
  let writtenFir := Own.Plain.enrichWrittenContractsFrom front.src front.anf fir
  let slow ← NatLib.slowChecked fir natLibEntries nUser diags
  let tryCellsOwn (bodies : Src.NatMap Own.Plain.Code) (borrows : Own.Plain.BorrowSigs)
      (uniqs : Own.Plain.UniqSigs) : Except Err ProducedCellsLowered := do
    let ownP := Own.Plain.Certificate.proposalNatCells fir bodies borrows uniqs
    RcReplay.checkProposalFits ownP
    let admittedOwn ← (Own.Plain.Certificate.admitNatCells fir ownP).mapError fun message =>
      { stage := .cert, code := "own.plain", message }
    (Own.Plain.writtenHonouredE writtenFir admittedOwn.borrows admittedOwn.uniqs).mapError
      fun message => { stage := .cert, code := "assert.contract.written", message }
    let some candidate := Cfg.Rc.generate fir admittedOwn.bodies |
      throw { stage := .rt, code := "rc.cfg", message := "ownership candidate lowering declined" }
    unless Cfg.Rc.checkScopedProgramN true fir admittedOwn.bodies candidate
        admittedOwn.borrows admittedOwn.uniqs do
      throw { stage := .rt, code := "rc.scope", message := "scoped dense-source RC gate refused" }
    let lowered ← (Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } fir admittedOwn.bodies
        candidate admittedOwn.borrows admittedOwn.uniqs ll (natCells := true)
        (slow := slow)).mapError fun message =>
      { stage := .rt, code := "rc.lower", message }
    pure { fir, ownP, admittedOwn, cfg := candidate, slow, lowered }
  -- Expected ownership/limit/CFG/scope refusals fall back to simpler ownership candidates.
  -- Structural errors (`rc.lower`, unexpected codes, and unrecoverable `assert.contract.written`)
  -- fail fast without repeating the full lowering cascade.
  let isFallbackRefusal (e : Err) : Bool :=
    e.code == "cert.parse" || e.code == "own.plain" ||
    e.code == "rc.cfg" || e.code == "rc.scope"
  let arrL := Cfg.Rc.ArrayNative.verifiedArrLayoutCells fir
  let noReset : Src.NatMap Own.Plain.Live.VSet :=
    arrL.vars.map fun m => m.map fun _ => ()
  let (fbipBodies, fbipBorrows, fbipUniqs) := Own.Plain.Live.liveMapCellsFull enriched noReset
  match tryCellsOwn fbipBodies fbipBorrows fbipUniqs with
  | .ok pl => pure pl
  | .error e =>
    let tryArr (onWrittenOnly : Bool) : Except Err ProducedCellsLowered := do
      let (arrBodies, arrBorrows, arrUniqs) := Own.Plain.Live.liveMapArrCells enriched
      if onWrittenOnly && !Own.Plain.writtenHonoured writtenFir arrBorrows arrUniqs then
        throw e
      match tryCellsOwn arrBodies arrBorrows arrUniqs with
      | .ok pl => pure pl
      | .error e' =>
        if !isFallbackRefusal e' then throw e'
        else
          let (bBodies, bBorrows) := Own.Plain.Live.liveMapWithArrCells enriched
          match tryCellsOwn bBodies bBorrows .leaf with
          | .ok pl => pure pl
          | .error e'' =>
            if !isFallbackRefusal e'' then throw e''
            else
              let bodies := Own.Plain.Live.liveMap enriched true
              tryCellsOwn bodies .leaf .leaf
    if isFallbackRefusal e then tryArr false
    else if e.code == "assert.contract.written" then tryArr true
    else throw e

/-! ## Finish producers from `ProducedFir` -/

/-- Produce an unoptimized `CellsCert` from an already-produced `ProducedFir` and re-verify it via
`runCells`, returning `(cert, art)`. -/
def finishCellsWith (cfg : Config) (P : Src.Program) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {})
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (CellsCert × CellsArtifact) := do
  let pl ← produceCellsLowered cfg front natLibEntries nUser diags ll
  let reps := NatCells.cellsReps pl.lowered
  let layout : Cfg.Rc.Native.Layout :=
    ⟨pl.cfg.base.size, pl.cfg.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := layout.arrEnv cfg.env
  let gcMap := ((List.range pl.lowered.runtime.program.funcs.size).map some).toArray
  let (xv0, _) ← (Xv.Select.runFor cfg.isa pl.lowered.runtime.program).mapError Err.ofSelect
  let xv := Xv.ExternLower.run cfg.isa externTable front.src pl.fir gcMap addrNames xv0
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
  let art ← runCellsWithExterns externTable addrNames cfg P cert natLibEntries nUser diags ll
  pure (cert, art)

/-- Produce an optimized `CellsOptCert` (with traced `Lir.Opt.runTraced` and
`Lir.Gc.compactExports`) from an already-produced `ProducedFir` and re-verify it via
`runOptCellsWithExterns`, returning `(cert, art)`. -/
def finishOptCellsWith (cfg : Config) (P : Src.Program) (front : ProducedFir)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {})
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (CellsOptCert × CellsArtifact) := do
  let pl ← produceCellsLowered cfg front natLibEntries nUser diags ll
  let preLir := stubCellsProgram pl.lowered.runtime.program
  let (optLir, optTrace) := Lir.Opt.runTraced preLir
    (OptReplay.optDeny cfg pl.cfg.base preLir)
  let (compactLir, gcMap) := Lir.Gc.compactExports optLir
  let reps := Lir.Gc.remapReps gcMap (NatCells.cellsReps pl.lowered)
  let layout : Cfg.Rc.Native.Layout :=
    ⟨pl.cfg.base.size, pl.cfg.base.ctors.filter (fun c => c.arity > 0)⟩
  let rcEnv := OptReplay.remapXlEnv gcMap (layout.arrEnv cfg.env)
  let (xv0, _) ← (Xv.Select.runFor cfg.isa compactLir).mapError Err.ofSelect
  let xv := Xv.ExternLower.run cfg.isa externTable front.src pl.fir gcMap addrNames xv0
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
  let art ← runOptCellsWithExterns externTable addrNames cfg P cert natLibEntries nUser diags ll
  pure (cert, art)

/-! ## Top-level counted-cells producers -/

/-- **Unoptimized counted-cells producer** on a `Src.Program`: produces a `CellsCert`, replays it
through `runCellsWithExterns`, and returns `(cert, art)`. -/
def produceCells (cfg : Config) (P : Src.Program)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {})
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (CellsCert × CellsArtifact) := do
  let front ← produceCellsFirFromProgram cfg P tableCert? ann? (splitUserRoots? := some nUser)
  finishCellsWith cfg P front natLibEntries nUser diags ll externTable addrNames

/-- **Optimized counted-cells producer** on a `Src.Program`: produces a `CellsOptCert` (including
the `Lir.Opt.runTraced` trace), replays it through `runOptCellsWithExterns`, and returns `(cert, art)`. -/
def produceOptCells (cfg : Config) (P : Src.Program)
    (natLibEntries : List NatLib.Entry) (nUser : Nat)
    (diags : List (Option Lam.Prim × String) := [])
    (ll : Rt.Rc.Array.ListLayout := {})
    (tableCert? : Option Src.Table.TableCert := none)
    (ann? : Option Src.Relevance.Ann := none)
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (CellsOptCert × CellsArtifact) := do
  let front ← produceCellsFirFromProgram cfg P tableCert? ann? (splitUserRoots? := some nUser)
  finishOptCellsWith cfg P front natLibEntries nUser diags ll externTable addrNames

/-- **Unoptimized counted-cells producer from `Recheck.Input`**: runs `NatLib.prepare`,
`RcReplay.produceFir … (nativeArrays := true)`, and `NatLib.repChecked` (`NatCells.cellsFront`),
produces `CellsCert`, and replays it through `runCellsWithExterns`. -/
def produceCellsPrepared (cfg : Config) (inp : Recheck.Input)
    (ll : Rt.Rc.Array.ListLayout := {})
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (NatLib.Prepared × CellsCert × CellsArtifact) := do
  let (lib, cfg', front) ← NatCells.cellsFront cfg inp
  let (cert, art) ←
    finishCellsWith cfg' lib.input.program front lib.entries lib.nUser lib.diags ll
      externTable addrNames
  pure (lib, cert, art)

/-- **Optimized counted-cells producer from `Recheck.Input`**: runs `NatCells.cellsFront`, produces
`CellsOptCert` (with `Lir.Opt.runTraced` + `Lir.Gc.compactExports`), and replays it through
`runOptCellsWithExterns`. -/
def produceOptCellsPrepared (cfg : Config) (inp : Recheck.Input)
    (ll : Rt.Rc.Array.ListLayout := {})
    (externTable : X86.ExternTable := .empty)
    (addrNames : Std.HashMap Ixon.Address (List String) := {}) :
    Except Err (NatLib.Prepared × CellsOptCert × CellsArtifact) := do
  let (lib, cfg', front) ← NatCells.cellsFront cfg inp
  let (cert, art) ←
    finishOptCellsWith cfg' lib.input.program front lib.entries lib.nUser lib.diags ll
      externTable addrNames
  pure (lib, cert, art)

end IxCC.Recheck.RcReplay
